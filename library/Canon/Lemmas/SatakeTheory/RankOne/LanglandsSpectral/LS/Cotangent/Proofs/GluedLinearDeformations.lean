import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.DeformationInverts
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Proofs.SuspendedTensors

/-!
# The deformations of a glued point are linear

When the deformations in two charts and their overlap have tensor products as components and
loops on vector spaces, those of the glued point are the maps out of a complex with the duals of
the kernels and cokernels of the restriction maps as its homology.

## Main results

* `LanglandsSpectral.isLocalOverModules_deformationsOver`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry
open SSet (overFibreMap IsLocalAlong)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- **Deformations are local over modules** as soon as they take squares to pullbacks. -/
theorem isLocalOverModules_deformationsOver {Y : Prestack k} {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = pointVertex K)
    (hpullback : ∀ S : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} K),
      IsPullback (S.map (WithInitial.homTo WalkingCospan.left))
        (S.map (WithInitial.homTo WalkingCospan.right))
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inl))
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)) →
      (∀ n, Function.Surjective
        ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).app n)) →
      IsLocalAlong (Over.homMk cospanShape rfl :
        Over.mk (cospanShape ≫ moduleDiagram S) ⟶ Over.mk (moduleDiagram S))
          (deformationsOver K Y σ)) :
    IsLocalOverModules (deformationsOver K Y σ) where
  leftFibration := leftFibrations_deformationsOver hσ
  inverts f hf := isLocalAlong_deformationsOver_of_quasiIso hσ f hf
  pullback := hpullback
  zero {V} hV := by
    have := isIso_simplicialAugmentation_app (K := K)
      (M := (Functor.const SimplexCategoryᵒᵖ).obj V) (Functor.isZero _ fun _ => hV)
    exact isWeakEquivalence_toUnit_moduleFibre_of_isIso hσ _

end SatakeTheory.RankOne.LanglandsSpectral

end
