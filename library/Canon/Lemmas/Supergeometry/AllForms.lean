/-
Forms of all degrees as finite sums of forms.
-/
import Canon.Supergeometry.PiTangent

/-!
# The differential forms of all degrees

On a manifold of finite dimension a family of smooth forms, one in each degree, has only finitely
many members that are not zero.  So `Supermanifold.allForms` is the direct sum of the spaces of
smooth forms.

## Main results

* `Supermanifold.mem_allForms_iff_exists_directSum`
-/

open scoped Manifold ContDiff DirectSum

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **The forms of all degrees are the direct sum of the forms of each degree**: a family of forms
is one of them if and only if it consists of the parts of a finite sum of smooth forms. -/
theorem mem_allForms_iff_exists_directSum
    {η : ∀ q : ℕ, (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} :
    η ∈ allForms I X ↔ ∃ θ : ⨁ q, Manifold.smoothForms I X q, ∀ q, η q = θ q := by
  refine ⟨fun h => ⟨DFinsupp.mk (Finset.range (Module.finrank ℝ E + 1)) fun q => ⟨η q, h q⟩,
    fun q => ?_⟩, fun ⟨θ, hθ⟩ q => hθ q ▸ (θ q).2⟩
  rw [DFinsupp.mk_apply]
  split_ifs with hq
  · rfl
  · refine funext fun x => ContinuousAlternatingMap.ext fun v => ?_
    refine (η q x).toAlternatingMap.map_linearDependent v fun hv => hq ?_
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    have h := hv.fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    exact Finset.mem_range.2 (Nat.lt_succ_of_le h)

end Supermanifold
