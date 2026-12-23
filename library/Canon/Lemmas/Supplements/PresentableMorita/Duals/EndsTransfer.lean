import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.PresentableFibrationCriterion
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily
import Canon.Lemmas.FurtherNotions.ModuleTensor.SectionsAlong

/-!
# Restriction of arrows along their ends

In a simplicial infinity-category the arrows can be restricted along morphisms of their ends if the
map to the ends is a Cartesian fibration. Isomorphic simplicial infinity-categories have this in
common. A map that inverts one restriction of an arrow inverts all restrictions of it along the same
morphisms.

## Main results

* `Supplements.isPullback_ends`: ends are natural.
* `Supplements.isCartesianFibration_ends_of_iso`: invariance under isomorphisms.
* `Supplements.isInvertibleEdge_of_isCartesianEdge`: Cartesian edges with the same target over
  one edge are inverted by the same maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace Supplements

/-- Cartesian edges with the same target over one edge are inverted by the same maps. -/
theorem isInvertibleEdge_of_isCartesianEdge {X S U : SSet.{u}} [Quasicategory S] [Quasicategory U]
    {p : X ⟶ S} [InnerFibration p] (ev : X ⟶ U) {e e' : X _⦋1⦌} (he : SSet.IsCartesianEdge p e)
    (he' : SSet.IsCartesianEdge p e') (h₀ : X.δ 0 e' = X.δ 0 e) (h : p.app _ e' = p.app _ e)
    (hi : U.IsInvertibleEdge (ev.app _ e')) : U.IsInvertibleEdge (ev.app _ e) := by
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex he' e h₀.symm
    (S.σ 0 (p.app _ e)) ((δ_comp_σ_self_apply 0 _).trans h.symm) (δ_comp_σ_succ_apply 0 _)
  have hd := IsCartesianEdge.isInvertibleEdge_of_degenerate ‹_› (Edge.mk' (X.δ 2 σ))
    (IsCartesianEdge.first_of_triangle ‹_› σ (hσ₀.symm ▸ he') (hσ₁.symm ▸ he))
    ((δ_naturality_apply p 2 σ).trans ((congrArg (S.δ 2) hσ).trans
      (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _)))
  have h₂ : U.IsInvertibleEdge (U.δ 2 (ev.app _ σ)) := by
    rw [← δ_naturality_apply]
    exact (isInvertibleEdge_iff_edge _).1 (hd.map (φ := ev))
  rw [← hσ₁, δ_naturality_apply]
  refine (isInvertibleEdge_δ_two_iff _ ?_).1 h₂
  rwa [← δ_naturality_apply, hσ₀]

variable {Φ Ψ : SimplicialObject SSet.{u}} (β : Φ ≅ Ψ)

/-- The ends of arrows are natural. -/
theorem isPullback_ends : IsPullback (β.hom.app (op ⦋1⦌)) (segalFamilyEnds Φ) (segalFamilyEnds Ψ)
    (β.hom.app (op ⦋0⦌) ⊗ₘ β.hom.app (op ⦋0⦌)) :=
  IsPullback.of_horiz_isIso ⟨by
    rw [lift_map, comp_lift]
    exact congrArg₂ lift (β.hom.naturality _).symm (β.hom.naturality _).symm⟩

include β in
/-- Arrows can be restricted along morphisms of their ends if this holds in an isomorphic simplicial
infinity-category. -/
theorem isCartesianFibration_ends_of_iso (h : InfinityCat.IsCartesianFibration
    (segalFamilyEnds Ψ)) :
    InfinityCat.IsCartesianFibration (segalFamilyEnds Φ) := by
  have := Straightening.innerFibration_of_isPullback (isPullback_ends β) h.1
  exact isCartesianFibration_of_isCoCartesianFibration_op
    ((FurtherNotions.SectionsAlong.isCoCartesianFibration_op_of_isCartesianFibration h).of_isPullback
      ((isPullback_ends β).map opFunctor))

end Supplements

end
