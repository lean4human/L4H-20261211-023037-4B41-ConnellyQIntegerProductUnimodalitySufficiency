import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (r k : ℕ) (a : Fin k → ℕ) (b : ℕ),
    2 ≤ r → 1 ≤ k → (∀ i : Fin k, 1 ≤ a i) → 1 ≤ b →
    ((∃ i : Fin k, r ∣ a i) ∨
      b ≤ 1 + Finset.sum Finset.univ (fun i : Fin k => a i / r)) →
    let qInteger (length : ℕ) : Polynomial ℕ :=
      Finset.sum (Finset.range length) (fun j => (Polynomial.X : Polynomial ℕ) ^ j)
    let strideFactor : Polynomial ℕ :=
      Finset.sum (Finset.range b) (fun j => (Polynomial.X : Polynomial ℕ) ^ (r * j))
    let p : Polynomial ℕ :=
      Finset.prod Finset.univ (fun i : Fin k => qInteger (a i)) * strideFactor
    ∃ m : ℕ,
      (∀ i : ℕ, i < m → p.coeff i ≤ p.coeff (i + 1)) ∧
      (∀ i : ℕ, m ≤ i → p.coeff (i + 1) ≤ p.coeff i)
