import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.PartModifications
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ChainGerbe

/-!
# Pairs of bundles that agree off labelled points

Two bundles with square roots and an isomorphism of their restrictions to a part of the curve are a
modification with roots at the points off this part.  If these points are labelled, they are a chain
of one step for the labels.

## Main definitions

* `SatakeTheory.MainEquivalence.rootedPairsOff`: pairs of bundles with roots that agree on a part.
* `SatakeTheory.MainEquivalence.rootedPairsModification`: the modification of a pair.
* `SatakeTheory.MainEquivalence.labelledPairs`: the chain of one step of a pair.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  (p : U ⟶ (algSpec (.of k)).obj (op S)) (v : U ⟶ X)

/-- The line on bundles over an affine scheme. -/
abbrev lineOver (S : CommAlgCat.{u} k) :
    StackLine ((bunStack X (hopfGroup k H)).prod (affineBase S)) :=
  L.pullback (fiberProductFst _ _)

/-- The restriction of bundles with a root. -/
abbrev restrictRoots : (squareRootGerbe (lineOver L S)).toBasedCategory ⥤ᵇ
    (partialBundles p (hopfGroup k H)).toBasedCategory :=
  (squareRootGerbeProj _).comp (restrictBundles p _ v)

/-- Pairs of bundles with roots that agree on a part of the curve. -/
abbrev rootedPairsOff : ClassicalPrestack k :=
  fiberProduct (restrictRoots L p v) (restrictRoots L p v)

/-- The pairs without the roots. -/
def forgetRoots : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ
    (fiberProduct (restrictBundles p (hopfGroup k H) v) (restrictBundles p _ v)).toBasedCategory :=
  pairLift ((fiberProductFst _ _).comp (squareRootGerbeProj _))
    ((fiberProductSnd _ _).comp (squareRootGerbeProj _)) (pairTransformation _ _)

/-- The root of a bundle over an affine scheme. -/
abbrev rootOver : (squareRootGerbe (lineOver L S)).toBasedCategory ⥤ᵇ
    (squareRootGerbe L).toBasedCategory :=
  squareRootGerbeMap (fiberProductFst _ _) (StackLine.Iso.refl _)

variable {p v} {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- A tuple of points over an affine scheme as a map. -/
def pointsOver (x : κ → ((algSpec (.of k)).obj (op S) ⟶ X)) :
    (affineBase S).toBasedCategory ⥤ᵇ (pointsStack X κ).toBasedCategory :=
  ofFunctorMap (F := coyoneda.obj (op S)) (F' := (algSpec (.of k)).rightOp ⋙ markedPoints X κ)
    (coyonedaEquiv.symm (show ((algSpec (.of k)).rightOp ⋙ markedPoints X κ).obj S from
      markedPointsMk X x))

variable {x : ι → ((algSpec (.of k)).obj (op S) ⟶ X)} (c : graphsComplement x ⟶ U)
  (hc : c ≫ lift v p = graphsComplementι x)

/-- **Pairs of bundles with roots that agree on a part are modifications with roots.** -/
def rootedPairsModification : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ
    (rootedModification (ι := ι) L).toBasedCategory :=
  pairLift (p := (fiberProductFst _ _).comp (heckeSource X (hopfGroup k H) ι))
    (q := squareRootGerbeProj L)
    (pairLift (p := heckeModified X (hopfGroup k H) ι) (q := squareRootGerbeProj L)
      ((forgetRoots L p v).comp (partModifications (hopfGroup k H) c hc))
      ((fiberProductSnd _ _).comp (rootOver L))
      (BasedCategory.whiskerLeft (forgetRoots L p v)
        (partModificationsModified (hopfGroup k H) c hc)))
    ((fiberProductFst _ _).comp (rootOver L)) (𝟙 _)

omit [Fintype ι] [IsSmoothProjectiveCurve X.hom] in
variable (x) in
/-- Points over isomorphic algebras. -/
theorem map_points_iso {A B : CommAlgCat.{u} k} (f : S ⟶ B) (e : A ≅ B) (i : ι) :
    (algSpec (.of k)).map e.hom.op ≫ (algSpec (.of k)).map (f ≫ e.inv).op ≫ x i =
      (algSpec (.of k)).map f.op ≫ x i := by
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, Category.assoc, e.inv_hom_id,
    Category.comp_id]

/-- Their points. -/
def rootedPairsPoints : (rootedPairsModification L c hc).comp (rootedModificationPoints L) ⟶
    ((fiberProductFst (restrictRoots L p v) (restrictRoots L p v)).comp
      ((squareRootGerbeProj _).comp (fiberProductSnd _ _))).comp (pointsOver x) where
  app y := ⟨y.fst.point.iso.hom, by
    funext i
    exact map_points_iso x y.fst.point.snd.2 y.fst.point.iso i⟩
  naturality y y' φ := CategoryOfElements.ext _ _ _ φ.fst.point.w
  isHomLift' y := by
    have := y.fst.point.isHomLift
    exact IsHomLift.of_fac' _ _ _ rfl (FiberProductPoint.base_eq y.fst.point)
      (IsHomLift.fac' (base k).p (𝟙 ((bunStack X (hopfGroup k H)).p.obj y.fst.point.fst))
        y.fst.point.iso.hom)

variable {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {z : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op S) ⟶ X)}
  (d : graphsComplement (fun i => z (l i)) ⟶ U)
  (hd : d ≫ lift v p = graphsComplementι fun i => z (l i))

/-- **Pairs of bundles with roots that agree on a part are chains of one step.** -/
def labelledPairs : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ (stepTarget l L).toBasedCategory :=
  pairLift (p := rootedModificationPoints L) (q := stepTuple X l) (rootedPairsModification L d hd)
    ((fiberProductFst _ _).comp ((squareRootGerbeProj _).comp ((fiberProductSnd _ _).comp
      (pointsOver fun i : ULift.{u} (Fin ρ.tgt.size) => z i.down)))) (rootedPairsPoints L d hd)

end SatakeTheory.MainEquivalence

end
