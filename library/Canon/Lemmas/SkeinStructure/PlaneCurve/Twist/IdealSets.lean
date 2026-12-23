/-
The constructible sets of ideals of one colength.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Series
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets

/-!
# The ideals of one colength

The ideals of colength `l` are the subspaces of one dimension invariant under `x` and `y`, so
they form a constructible set.

## Main results

* `SkeinStructure.PlaneCurve.isConstructible_idealSubspaces`.
-/

open Set Module
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The ideals of colength `l` form a constructible set. -/
theorem isConstructible_idealSubspaces (f : Polynomial (PowerSeries ℂ)) (l : ℕ) :
    IsConstructible (subspaceCoord '' idealSubspaces f l) := by
  rcases le_or_gt l ((l + 1) * f.natDegree) with hl | hl
  · convert (isConstructible_setOf_map_le (mulX (l + 1) f.natDegree)
      ((l + 1) * f.natDegree - l)).inter (isConstructible_setOf_map_le
        (mulY f (l + 1) f.natDegree) ((l + 1) * f.natDegree - l)) using 1
    rw [← image_inter subspaceCoord_injective]
    refine congrArg _ (Set.ext fun W => ?_)
    simp only [idealSubspaces, mem_ofPred_eq, mem_inter_iff, Submodule.map_le_iff_le_comap]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, by omega⟩, h₂, by omega⟩,
      fun ⟨⟨h₁, h₃⟩, h₂, _⟩ => ⟨h₁, h₂, by omega⟩⟩
  · convert isConstructible_empty (σ := (Fin (l + 1) × Fin f.natDegree) ×
      (Fin (l + 1) × Fin f.natDegree) × Bool) using 1
    rw [image_eq_empty]
    exact eq_empty_iff_forall_notMem.2 fun W hW => by have := hW.2.2; omega

end SkeinStructure.PlaneCurve

end
