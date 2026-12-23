import Canon.Lemmas.InfinityCat.LocalOverEquivalent
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ExtensionCospans
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.NormalisedSquares
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionPresentation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Pullback.Proofs.FamilyLocality

/-!
# Deformations of local systems take squares of modules to pullbacks

Over a field of characteristic zero the deformations of a local system take a pullback square of
simplicial modules along a surjection to a pullback, once its square of extensions by normalised
chains is, up to maps bijective on homology, a member of a family along which the classifying
stack is local.

## Main results

* `LanglandsSpectral.isLocalAlong_deformationsOver_localSystems_of_family`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry InfinityCat CommDGAlgCat
open DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k}

/-- **Deformations of a local system take a square to a pullback** when its square of extensions by
normalised chains is a member of a family along which the prestack is local. -/
theorem isLocalAlong_deformationsOver_localSystems_of_family
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    {Z : Prestack k} {σ : (LanglandsStatement.localSystems X Z).points _⦋0⦌}
    (hσ : (LanglandsStatement.localSystems X Z).proj.app _ σ = CotangentSpacePoint.pointVertex K)
    (S : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} K))
    {S₀ : StrictSemifree k} (C : Under S₀ ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k))
    (ε : underInclusion S₀ ⟶ C.flip.obj WithInitial.star)
    (hconn : ∀ l (c : Under S₀), ∀ i < 0, ((C.flip.obj l).obj c).obj.deg i = ⊥)
    (hpush : ∀ l {c c' : Under S₀} (f : c ⟶ c'), IsFlatMap f.right.hom →
      IsPushout (zeroRingMap ((levelUnit ε l).app c)) (zeroRingMap f.right.hom)
        (zeroRingMap ((C.flip.obj l).map f)) (zeroRingMap ((levelUnit ε l).app c')))
    (hflat : ∀ l {c c' : Under S₀} (f : c ⟶ c'),
      IsFlatMap f.right.hom → IsFlatMap ((C.flip.obj l).map f))
    (hloc : ∀ T : Under S₀, SSet.IsLocalAlong
      (Over.homMk (nerveMap (shapeIncl.{u} WalkingCospan)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} WalkingCospan) ≫ resolvedDiagram (C.obj T)) ⟶
          Over.mk (resolvedDiagram (C.obj T))) Z.obj)
    (α : S ⋙ chainsExtensions k K ⟶ C.obj (Under.mk (𝟙 S₀)))
    (hα : ∀ l, IsHomologyBijective (α.app l)) :
    SSet.IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ moduleDiagram S) ⟶ Over.mk (moduleDiagram S))
        (deformationsOver K (LanglandsStatement.localSystems X Z) σ) := by
  have := animatedAlgebras.quasicategory k
  have hW : SSet.leftFibrations (LanglandsStatement.localSystems X Z).obj.hom :=
    (LanglandsStatement.localSystems X Z).property
  refine isLocalAlong_deformationsOver_square hσ S ?_
  refine (SSet.IsLocalOver.iff_of_areNaturallyEquivalent hW cospanShape
    (areNaturallyEquivalent_extensionsDiagram_chainsExtensions S)).2 ?_
  exact (isLocalAlong_resolvedDiagram_iff α
    (fun l => complexExtension_connective k (mooreChains (S.obj l)))
    (fun l => hconn l _) hα hW).2
    (isLocalAlong_localSystems_of_family X C ε hconn hpush hflat hloc)

end SatakeTheory.RankOne.LanglandsSpectral

end
