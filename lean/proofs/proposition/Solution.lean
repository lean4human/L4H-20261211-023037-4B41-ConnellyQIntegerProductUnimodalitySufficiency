import Target

open Polynomial

noncomputable def QInteger.interval (a : ℕ) : ℕ[X] := ∑ j ∈ Finset.range a, X ^ j

noncomputable def QInteger.stride (r b : ℕ) : ℕ[X] := ∑ j ∈ Finset.range b, X ^ (r * j)

def QInteger.coeff (p : ℕ[X]) (x : ℤ) : ℕ :=
  if 0 ≤ x then p.coeff x.toNat else 0

def QInteger.Centered (d : ℤ) (f : ℤ → ℕ) : Prop :=
  (∀ x, f (d - x) = f x) ∧
  (∀ x, 2 * x + 1 ≤ d → f x ≤ f (x + 1))

theorem QInteger.centered_compare {d : ℤ} {f : ℤ → ℕ}
    (h : Centered d f) {x y : ℤ} (hxy : x ≤ y) (hs : x + y ≤ d) : f x ≤ f y := by
  have lower (z : ℤ) (hxz : x ≤ z) (hz : 2 * z ≤ d + 1) : f x ≤ f z := by
    obtain ⟨n, rfl⟩ := Int.le.dest hxz
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (↑(n + 1) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [hn, ← add_assoc]
      exact (ih (by omega) (by omega)).trans (h.2 _ (by omega))
  by_cases hy : 2 * y ≤ d + 1
  · exact lower y hxy hy
  · rw [← h.1 y]
    exact lower (d - y) (by omega) (by omega)

theorem QInteger.coeff_add (p q : ℕ[X]) (x : ℤ) :
    coeff (p + q) x = coeff p x + coeff q x := by
  by_cases h : 0 ≤ x <;> simp [coeff, h]

theorem QInteger.coeff_shift (p : ℕ[X]) (a : ℕ) (x : ℤ) :
    coeff (X ^ a * p) x = coeff p (x - a) := by
  by_cases h : (a : ℤ) ≤ x
  · have hx : 0 ≤ x := by omega
    have ha : a ≤ x.toNat := by omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le ha
    have hz : (x - a).toNat = n := by omega
    unfold coeff
    rw [ite_eq_left hx, hn, add_comm a n, Polynomial.coeff_X_pow_mul,
      ite_eq_left (show 0 ≤ x - (a : ℤ) by omega), hz]
  · have hx : ¬0 ≤ x - (a : ℤ) := by omega
    unfold coeff
    rw [ite_eq_right hx]
    by_cases hn : 0 ≤ x
    · rw [ite_eq_left hn, Polynomial.coeff_X_pow_mul']
      simp [show ¬a ≤ x.toNat by omega]
    · simp [hn]

theorem QInteger.window_last (f : ℤ → ℕ) (a : ℕ) (x : ℤ) :
    (∑ j ∈ Finset.range (a + 1), f (x - (j : ℤ))) =
      (∑ j ∈ Finset.range a, f (x - (j : ℤ))) + f (x - a) :=
  Finset.sum_range_succ _ _

theorem QInteger.window_first (f : ℤ → ℕ) (a : ℕ) (x : ℤ) :
    (∑ j ∈ Finset.range (a + 1), f (x - (j : ℤ))) =
      f x + ∑ j ∈ Finset.range a, f (x - 1 - (j : ℤ)) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

theorem QInteger.window_reflect (d : ℤ) (f : ℤ → ℕ)
    (h : ∀ x, f (d - x) = f x) (a : ℕ) (x : ℤ) :
    (∑ j ∈ Finset.range a, f (d + a - 1 - x - (j : ℤ))) =
      ∑ j ∈ Finset.range a, f (x - (j : ℤ)) := by
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [← h (x - (j : ℤ))]
  congr 1
  omega

theorem QInteger.window_centered {d : ℤ} {f : ℤ → ℕ} (h : Centered d f) (a : ℕ) :
    Centered (d + a - 1) (fun x => ∑ j ∈ Finset.range a, f (x - (j : ℤ))) := by
  refine ⟨window_reflect d f h.1 a, ?_⟩
  intro x hx
  cases a with
  | zero => simp
  | succ a =>
    dsimp only
    rw [window_last f a x, window_first f a (x + 1)]
    rw [show x + 1 - 1 = x by omega, add_comm (f (x + 1))]
    exact Nat.add_le_add_left (centered_compare h (by omega) (by push_cast at hx; omega)) _

theorem QInteger.coeff_interval_mul (p : ℕ[X]) (a : ℕ) (x : ℤ) :
    coeff (interval a * p) x = ∑ j ∈ Finset.range a, coeff p (x - (j : ℤ)) := by
  unfold interval
  rw [Finset.sum_mul]
  induction a with
  | zero => simp [coeff]
  | succ a ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, coeff_add, coeff_shift, ih]

theorem QInteger.one_centered : Centered 0 (coeff 1) := by
  have δ (x : ℤ) : coeff 1 x = if x = 0 then 1 else 0 := by
    by_cases h : 0 ≤ x
    · by_cases hx : x = 0
      · simp [coeff, hx]
      · simp [coeff, h, hx, Polynomial.coeff_one, show x.toNat ≠ 0 by omega]
    · simp [coeff, h, show x ≠ 0 by omega]
  refine ⟨?_, ?_⟩
  · intro x
    simp [δ]
  · intro x hx
    simp [δ, show x ≠ 0 by omega]

theorem QInteger.interval_mul_centered {d : ℤ} {p : ℕ[X]}
    (h : Centered d (coeff p)) (a : ℕ) :
    Centered (d + a - 1) (coeff (interval a * p)) := by
  have heq : coeff (interval a * p) = fun x => ∑ j ∈ Finset.range a, coeff p (x - (j : ℤ)) :=
    funext (coeff_interval_mul p a)
  rw [heq]
  exact window_centered h a

theorem QInteger.interval_add (a b : ℕ) :
    interval (a + b) = interval a + X ^ a * interval b := by
  unfold interval
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]

theorem QInteger.stride_succ (r n : ℕ) :
    stride r (n + 1) = stride r n + X ^ (r * n) :=
  Finset.sum_range_succ _ _

theorem QInteger.factor_split (r c n : ℕ) :
    interval (c + r) * stride r (n + 1) =
      interval (c + r * n + r) + X ^ r * (interval c * stride r n) := by
  induction n with
  | zero => simp [stride, interval]
  | succ n ih =>
    have he : c + r * (n + 1) + r = (c + r * n + r) + r := by rw [Nat.mul_succ]; omega
    rw [stride_succ r (n + 1), mul_add, ih, stride_succ r n,
      he, interval_add (c + r * n + r) r, interval_add c r, Nat.mul_succ]
    rw [pow_add, pow_add (X : ℕ[X]) (c + r * n) r, pow_add (X : ℕ[X]) c (r * n)]
    ring

theorem QInteger.centered_add {d : ℤ} {p q : ℕ[X]} (hp : Centered d (coeff p))
    (hq : Centered d (coeff q)) : Centered d (coeff (p + q)) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩ <;> simp only [coeff_add]
  · rw [hp.1, hq.1]
  · exact Nat.add_le_add (hp.2 x hx) (hq.2 x hx)

theorem QInteger.centered_shift {d : ℤ} {p : ℕ[X]} (hp : Centered d (coeff p)) (a : ℕ) :
    Centered (d + 2 * a) (coeff (X ^ a * p)) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩ <;> simp only [coeff_shift]
  · rw [show d + 2 * (a : ℤ) - x - a = d - (x - a) by omega, hp.1]
  · rw [show x + 1 - (a : ℤ) = x - a + 1 by omega]
    exact hp.2 _ (by omega)

theorem QInteger.centered_zero (d : ℤ) : Centered d (coeff 0) := by
  unfold Centered
  have hz (x : ℤ) : coeff 0 x = 0 := by
    by_cases hx : 0 ≤ x <;> simp [coeff, hx]
  simp [hz]

theorem QInteger.product_centered {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    {d : ℤ} {p : ℕ[X]} (hp : Centered d (coeff p)) :
    Centered (d + ∑ i ∈ s, ((a i : ℤ) - 1))
      (coeff ((∏ i ∈ s, interval (a i)) * p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his, mul_assoc]
    convert interval_mul_centered ih (a i) using 1
    ring

theorem QInteger.sum_update {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (s : Finset ι) (i : ι) (a : ι → ℕ) (c : ℕ) (f : ℕ → M) (hi : i ∈ s) :
    (∑ j ∈ s, f (Function.update a i c j)) =
      (∑ j ∈ s.erase i, f (a j)) + f c := by
  rw [← Finset.sum_erase_add _ _ hi]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [Function.update_self]

theorem QInteger.prod_update {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (i : ι) (a : ι → ℕ) (c : ℕ) (hi : i ∈ s) :
    (∏ j ∈ s, interval (Function.update a i c j)) =
      (∏ j ∈ s.erase i, interval (a j)) * interval c := by
  rw [← Finset.prod_erase_mul _ _ hi]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [Function.update_self]

theorem QInteger.has_long {ι : Type*} (s : Finset ι) (a : ι → ℕ) {r b : ℕ}
    (hb : 2 ≤ b) (ha : ∀ i ∈ s, 0 < a i)
    (h : (∃ i ∈ s, r ∣ a i) ∨ b ≤ 1 + ∑ i ∈ s, a i / r) :
    ∃ i ∈ s, r ≤ a i ∧ (r ∣ a i ∨ b ≤ 1 + ∑ j ∈ s, a j / r) := by
  rcases h with ⟨i, hi, hd⟩ | h
  · exact ⟨i, hi, Nat.le_of_dvd (ha i hi) hd, Or.inl hd⟩
  · by_contra! hn
    have hz : (∑ i ∈ s, a i / r) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact Nat.div_eq_of_lt (lt_of_not_ge (fun hlong => (not_lt_of_ge h) (hn i hi hlong).2))
    omega

theorem QInteger.centered_product_stride {ι : Type*} (r b : ℕ) (hr : 0 < r)
    (s : Finset ι) (a : ι → ℕ) (hb : 0 < b) (ha : ∀ i ∈ s, 0 < a i)
    (h : (∃ i ∈ s, r ∣ a i) ∨ b ≤ 1 + ∑ i ∈ s, a i / r) :
    Centered ((∑ i ∈ s, ((a i : ℤ) - 1)) + (r : ℤ) * (b - 1))
      (coeff ((∏ i ∈ s, interval (a i)) * stride r b)) := by
  classical
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => simpa [stride] using product_centered s a one_centered
    | succ n =>
      obtain ⟨i, hi, hlong, hchoice⟩ := has_long s a (by omega) ha h
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hlong
      have hci : a i = c + r := hc.trans (Nat.add_comm _ _)
      let p := ∏ j ∈ s.erase i, interval (a j)
      let d : ℤ := ∑ j ∈ s.erase i, ((a j : ℤ) - 1)
      have hp : Centered d (coeff p) := by
        simpa [p, d] using product_centered (s.erase i) a one_centered
      have hprod : (∏ j ∈ s, interval (a j)) = p * interval (c + r) := by
        rw [← Finset.prod_erase_mul s _ hi, hci]
      have hdeg : (∑ j ∈ s, ((a j : ℤ) - 1)) = d + (↑c + ↑r - 1) := by
        rw [← Finset.sum_erase_add s _ hi, hci, Nat.cast_add]
      have hsplit :
          (∏ j ∈ s, interval (a j)) * stride r (n + 1 + 1) =
            interval (c + r * (n + 1) + r) * p +
              X ^ r * (p * interval c * stride r (n + 1)) := by
        rw [hprod, mul_assoc, factor_split, mul_add]
        ring
      rw [hsplit, hdeg]
      apply centered_add
      · convert interval_mul_centered hp (c + r * (n + 1) + r) using 1
        push_cast
        ring
      · by_cases hcz : c = 0
        · simpa [hcz, interval] using
            centered_zero (d + (↑c + ↑r - 1) + (r : ℤ) * (↑(n + 1 + 1 : ℕ) - 1))
        · let a' := Function.update a i c
          have ha' : ∀ j ∈ s, 0 < a' j := by
            intro j hj
            by_cases hij : j = i
            · subst j
              simpa [a'] using Nat.pos_of_ne_zero hcz
            · simpa [a', Function.update_of_ne hij] using ha j hj
          have hchoice' : (∃ j ∈ s, r ∣ a' j) ∨
              n + 1 ≤ 1 + ∑ j ∈ s, a' j / r := by
            rcases hchoice with hd | hbound
            · left
              refine ⟨i, hi, ?_⟩
              rw [show a' i = c by simp [a']]
              rw [hci] at hd
              exact (Nat.dvd_add_iff_left (dvd_refl r) : r ∣ c ↔ r ∣ c + r).mpr hd
            · right
              rw [show (∑ j ∈ s, a' j / r) = (∑ j ∈ s.erase i, a j / r) + c / r
                from sum_update s i a c (fun x => x / r) hi]
              rw [← Finset.sum_erase_add s _ hi, hci, Nat.add_div_right _ hr] at hbound
              omega
          have hrec := ih a' (by omega) ha' hchoice'
          rw [show (∏ j ∈ s, interval (a' j)) = p * interval c from prod_update s i a c hi,
            show (∑ j ∈ s, ((a' j : ℤ) - 1)) = d + ((c : ℤ) - 1)
              from sum_update s i a c (fun x => (x : ℤ) - 1) hi] at hrec
          convert centered_shift hrec r using 1
          push_cast
          ring

theorem QInteger.unimodal_of_centered {d : ℤ} {p : ℕ[X]}
    (hd : 0 ≤ d) (h : Centered d (coeff p)) :
    ∃ m : ℕ, (∀ i : ℕ, i < m → p.coeff i ≤ p.coeff (i + 1)) ∧
      (∀ i : ℕ, m ≤ i → p.coeff (i + 1) ≤ p.coeff i) := by
  let m := ((d + 1) / 2).toNat
  have hm : (m : ℤ) = (d + 1) / 2 := Int.toNat_of_nonneg (by omega)
  have hc (i : ℕ) : coeff p (i : ℤ) = p.coeff i := by simp [coeff]
  refine ⟨m, ?_, ?_⟩
  · intro i hi
    have hs := h.2 (i : ℤ) (by omega)
    have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := Nat.cast_succ i
    rw [← hcast, hc, hc] at hs
    exact hs
  · intro i hi
    have hs := h.2 (d - ((i : ℤ) + 1)) (by omega)
    rw [show d - ((i : ℤ) + 1) + 1 = d - (i : ℤ) by omega, h.1, h.1] at hs
    have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := Nat.cast_succ i
    rw [← hcast, hc, hc] at hs
    exact hs


theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro r k a b hr _ ha hb h
  change ∃ m : ℕ,
    (∀ i : ℕ, i < m → ((∏ j, QInteger.interval (a j)) * QInteger.stride r b).coeff i ≤
      ((∏ j, QInteger.interval (a j)) * QInteger.stride r b).coeff (i + 1)) ∧
    (∀ i : ℕ, m ≤ i → ((∏ j, QInteger.interval (a j)) * QInteger.stride r b).coeff (i + 1) ≤
      ((∏ j, QInteger.interval (a j)) * QInteger.stride r b).coeff i)
  have hc := QInteger.centered_product_stride r b (by omega) Finset.univ a
    (by omega) (fun i _ => ha i) (by simpa using h)
  apply QInteger.unimodal_of_centered _ hc
  exact add_nonneg (Finset.sum_nonneg (fun i _ => by
      have hi := ha i
      omega))
    (mul_nonneg (by positivity) (by omega))
