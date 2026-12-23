import Canon.Lemmas.Subfactor.JonesTowerStructure

/-!
# The Markov constant of a Jones tower and the index

In the Jones tower `T`, `e`, `tr` of an inclusion `N ⊆ M` the Markov constant `tr (e 1)` is the
inverse of the index `[M : N]`. This file records the consequences that are used with the real
number `[M : N]`: it is positive, its product with `tr (e k)` is `1` for every `k ≥ 1`, and it
is `1` as soon as one Jones projection is the unit, which happens when the unit is a sum of
products `x * e (k + 1) * y` with `x` in the level `T k`.

It also records that every Jones projection `e i` lies in the level `T (i + 1)`, the projection
`e 0 = 0` included.
-/

namespace Subfactor

open VonNeumannAlgebra

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

namespace IsAlgebraicJonesTower

/-- Every `e i` lies in the level `T (i + 1)`: for `i = 0` it is `0`. -/
theorem e_mem_succ (h : IsAlgebraicJonesTower T e tr) (i : ℕ) : e i ∈ T (i + 1) := by
  cases i with
  | zero =>
    rw [h.e_zero]
    exact zero_mem _
  | succ k => exact h.e_mem k

/-- An idempotent with a right inverse is the unit. -/
theorem e_eq_one_of_mul_eq_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {c : B}
    (hc : e (k + 1) * c = 1) : e (k + 1) = 1 := by
  have h1 : e (k + 1) * (e (k + 1) * c) = e (k + 1) * c := by
    rw [← mul_assoc, h.e_mul_self k]
  rwa [hc, mul_one] at h1

/-- If `1 = ∑ i, x i * e (k + 1) * y i` with every `x i` in `T k`, then `e (k + 1) = 1`: the
elements of `T k` commute with `e (k + 1)`, which then has a right inverse. -/
theorem e_eq_one_of_sum_mul_e_mul_eq_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {ι : Type*}
    (s : Finset ι) (x y : ι → B) (hx : ∀ i ∈ s, x i ∈ T k)
    (hxy : ∑ i ∈ s, x i * e (k + 1) * y i = 1) : e (k + 1) = 1 := by
  refine h.e_eq_one_of_mul_eq_one k (c := ∑ i ∈ s, x i * y i) ?_
  rw [Finset.mul_sum, ← hxy]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, h.e_commute k (hx i hi)]

/-- If a Jones projection is the unit, the Markov constant is `1`. -/
theorem tr_e_one_eq_one_of_e_eq_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ)
    (hk : e (k + 1) = 1) : tr (e 1) = 1 := by
  rw [← h.tr_e k, hk, h.tr_one]

end IsAlgebraicJonesTower

namespace IsJonesTower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The index of an inclusion with a Jones tower is a positive real number. -/
theorem toReal_jonesIndex_pos (h : IsJonesTower N M T e tr) : 0 < (jonesIndex N M).toReal := by
  obtain ⟨r, hr, hr'⟩ := h.isAlgebraic.exists_tau_pos
  rw [h.jonesIndex_eq, hr', Complex.ofReal_re, ENNReal.toReal_ofReal (inv_nonneg.2 hr.le)]
  exact inv_pos.2 hr

/-- Every Jones projection of the tower of `N ⊆ M` has trace `[M : N]⁻¹`. -/
theorem tr_e_eq_inv (h : IsJonesTower N M T e tr) (k : ℕ) :
    tr (e (k + 1)) = (((jonesIndex N M).toReal)⁻¹ : ℝ) := by
  obtain ⟨r, hr, hr'⟩ := h.isAlgebraic.exists_tau_pos
  rw [h.isAlgebraic.tr_e k, h.jonesIndex_eq, hr', Complex.ofReal_re,
    ENNReal.toReal_ofReal (inv_nonneg.2 hr.le), inv_inv]

/-- The index times the Markov constant is `1`. -/
theorem toReal_jonesIndex_mul_tr_e (h : IsJonesTower N M T e tr) :
    ((jonesIndex N M).toReal : ℂ) * tr (e 1) = 1 := by
  rw [h.tr_e_eq_inv 0, ← Complex.ofReal_mul, mul_inv_cancel₀ h.toReal_jonesIndex_pos.ne',
    Complex.ofReal_one]

/-- If a Jones projection of the tower of `N ⊆ M` is the unit, then `[M : N] = 1`. -/
theorem toReal_jonesIndex_eq_one_of_e_eq_one (h : IsJonesTower N M T e tr) (k : ℕ)
    (hk : e (k + 1) = 1) : (jonesIndex N M).toReal = 1 := by
  have h1 := h.toReal_jonesIndex_mul_tr_e
  rw [h.isAlgebraic.tr_e_one_eq_one_of_e_eq_one k hk, mul_one] at h1
  exact_mod_cast h1

end IsJonesTower

end Subfactor
