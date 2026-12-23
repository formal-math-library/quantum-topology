import Canon.NumberTheory.TotallyPositive
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Totally positive elements and embeddings

An element of a field of characteristic zero is totally positive when it is algebraic and every
embedding of the subfield of algebraic numbers into `ℂ` sends it to a positive real number.

* `isTotallyPositiveB_iff_forall_embedding`: the comparison.
-/

/-- An element is totally positive exactly when it is an algebraic number and every embedding of
the subfield of algebraic numbers into `ℂ` sends it to a positive real number. -/
theorem isTotallyPositiveB_iff_forall_embedding {K : Type*} [Field K] [CharZero K] {x : K} :
    IsTotallyPositiveB x ↔ ∃ h : x ∈ algebraicClosure ℚ K,
      ∀ i : algebraicClosure ℚ K →+* ℂ, ∃ r : ℝ, 0 < r ∧ i ⟨x, h⟩ = r := by
  have hi := (algebraMap (algebraicClosure ℚ K) K).injective
  have ha : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) :=
    ⟨fun a => (isAlgebraic_algebraMap_iff hi).1 (mem_algebraicClosure_iff.1 a.2)⟩
  refine ⟨fun h => ?_, fun ⟨hx, h⟩ z hz => ?_⟩
  · have hx : x ∈ algebraicClosure ℚ K := by
      refine mem_algebraicClosure_iff.2 (not_not.1 fun hx => ?_)
      obtain ⟨r, hr, h0⟩ := h 0 (by rw [minpoly.eq_zero fun hi => hx hi.isAlgebraic, map_zero])
      exact hr.ne (Complex.ofReal_injective h0)
    refine ⟨hx, fun i => h _ ?_⟩
    have e := minpoly.aeval ℚ (⟨x, hx⟩ : algebraicClosure ℚ K)
    rw [← minpoly.algebraMap_eq hi] at e
    exact (Polynomial.aeval_algHom_apply i.toRatAlgHom _ _).trans
      ((congrArg i e).trans (map_zero i))
  · have hz' : z ∈ (minpoly ℚ (⟨x, hx⟩ : algebraicClosure ℚ K)).rootSet ℂ := by
      rw [← minpoly.algebraMap_eq hi]
      exact Polynomial.mem_rootSet.2
        ⟨minpoly.ne_zero (mem_algebraicClosure_iff.1 hx).isIntegral, hz⟩
    rw [← ha.range_eval_eq_rootSet_minpoly ℂ] at hz'
    obtain ⟨i, rfl⟩ := hz'
    exact h i.toRingHom
