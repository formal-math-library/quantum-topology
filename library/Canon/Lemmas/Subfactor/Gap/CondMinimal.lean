import Canon.Lemmas.LambdaLattice.PrincipalGraph

/-!
# Expectations of elements below a minimal projection

In a λ-lattice, the conditional expectation onto `A i j` of an element `q` with `F q F = q`,
for a minimal projection `F` of `A i j`, is the multiple `(tr q / tr F) • F` of `F`.

## Main results

* `LambdaLattice.tr_ne_zero_of_isMinimalProjection`: the trace of a minimal projection is not
  zero.
* `LambdaLattice.cond_eq_smul_of_isMinimalProjection`: the expectation of an element below a
  minimal projection.
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The trace of a minimal projection is not zero. -/
theorem tr_ne_zero_of_isMinimalProjection {B : StarSubalgebra ℂ 𝔄} {F : 𝔄}
    (hF : IsMinimalProjection B F) : L.tr F ≠ 0 := by
  obtain ⟨r, hr, hr'⟩ := L.tr_star_mul_self_pos F hF.2.2.1
  rw [hF.2.1.2, hF.2.1.1.eq] at hr'
  rw [hr']
  exact Complex.ofReal_ne_zero.2 hr.ne'

/-- **The expectation of an element below a minimal projection.**  If `F` is a minimal
projection of `A i j` and `F * q = q = q * F`, the expectation of `q` onto `A i j` is
`(tr q / tr F) • F`. -/
theorem cond_eq_smul_of_isMinimalProjection {i j : ℕ} {F q : 𝔄}
    (hF : IsMinimalProjection (L.alg i j) F) (h₁ : F * q = q) (h₂ : q * F = q) :
    L.cond i j q = (L.tr q / L.tr F) • F := by
  have hF0 := L.tr_ne_zero_of_isMinimalProjection hF
  have h : L.cond i j q = F * L.cond i j q * F := by
    rw [← L.cond_mul_of_mem_left hF.1, ← L.cond_mul_of_mem_right _ hF.1, h₁, h₂]
  obtain ⟨c, hc⟩ := hF.2.2.2 _ (L.cond_mem i j q)
  rw [← h] at hc
  have ht : L.tr q = c * L.tr F := by
    rw [← L.tr_cond i j q, hc, map_smul, smul_eq_mul]
  rw [hc, ht, mul_div_assoc, div_self hF0, mul_one]

end LambdaLattice
