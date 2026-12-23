import Canon.Models.NerveSquare

/-!
# Pushout squares of a nerve, read on their sides

A square of a nerve, given as a map out of `Δ¹ × Δ¹`, is a pushout square exactly when the
morphisms of its four sides form a pushout of `D`.

## Main results

* `SSet.NerveSquare.isPushoutSquare_map_iff`: pushout squares of a nerve, read on their sides.
-/

noncomputable section

namespace SSet.NerveSquare

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  NervePushout

universe u

variable {D : Type u} [SmallCategory D]

/-- A square of a nerve is a pushout square exactly when the morphisms of its sides form a
pushout. -/
theorem isPushoutSquare_map_iff (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve D) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsPushout (nerve.homEquiv ((unitSquareEdge 0 0 1 0).map z))
        (nerve.homEquiv ((unitSquareEdge 0 0 0 1).map z))
        (nerve.homEquiv ((unitSquareEdge 1 0 1 1).map z))
        (nerve.homEquiv ((unitSquareEdge 0 1 1 1).map z)) := by
  have w := (nerve.homEquiv_comp ((unitSquareTriangle 1 0).map z)).trans
    (nerve.homEquiv_comp ((unitSquareTriangle 0 1).map z)).symm
  rw [(isPushoutSquare_congr (σ₁ := sqτ₁ (PushoutCocone.mk _ _ w))
    (σ₂ := sqτ₂ (PushoutCocone.mk _ _ w)) ?_ ?_).2.2, isPushoutSquare_nerve_iff]
  · exact ⟨fun ⟨h⟩ ↦ IsPushout.of_isColimit h, fun h ↦ ⟨h.isColimit⟩⟩
  all_goals
    refine nerve_eq_of_δ ?_ ?_
    · exact (Edge.CompStruct.d₂ _).trans
        ((congrArg Edge.edge (nerve.homEquiv.symm_apply_apply _).symm).trans
          (nerve.δ₂_mk₂_eq _ _).symm)
    · exact (Edge.CompStruct.d₀ _).trans
        ((congrArg Edge.edge (nerve.homEquiv.symm_apply_apply _).symm).trans
          (nerve.δ₀_mk₂_eq _ _).symm)

end SSet.NerveSquare
