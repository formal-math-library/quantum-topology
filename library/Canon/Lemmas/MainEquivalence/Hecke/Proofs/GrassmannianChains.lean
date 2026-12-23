import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActionPoint
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenTwists

/-!
# Hecke chains as points of the Grassmannian

A Hecke chain for one colour whose first bundle has a section on the disc at the moving point is a
point of the affine Grassmannian on the disc.

## Main definitions

* `SatakeTheory.MainEquivalence.chainsAt`: the chains whose first bundle comes from a given one,
  modified at a given point.
* `SatakeTheory.MainEquivalence.toOpenGrassmannian`: their points of the Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)
open LanglandsStatement.HeckeActionOperad
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow

namespace SatakeTheory.MainEquivalence

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {s : ℕ} {e : Fin 1 → Fin s}
  {b : (squareRootGerbe L).obj} (x : testScheme ((squareRootGerbeProj L).obj b).algebra ⟶ X)

variable (L e b) in
/-- The chains whose first bundle comes from a given one. -/
abbrev chainsUnder : ClassicalPrestack k :=
  sliceTotal (rootFunctor L (GlobalCut.start (mapOperation (colourAction.{u + 1} 0 e)))) b

variable (e) in
/-- The chain is modified at the given point. -/
def actsAt : ObjectProperty (chainsUnder L e b).obj := fun y =>
  actingPoint y.1 = testHom ((squareRootGerbeProj L).map y.2).map ≫ x

variable {x} in
theorem actsAt_of_hom {y z : (chainsUnder L e b).obj} (φ : y ⟶ z) (h : actsAt e x y) :
    actsAt e x z :=
  actingPoint_eq_of_comp h φ.1 φ.2

variable (e) in
/-- The chains whose first bundle comes from a given one, modified at a given point. -/
abbrev chainsAt : ClassicalPrestack k :=
  restrictPoints (chainsUnder L e b) (actsAt e x) actsAt_of_hom

variable (e) in
/-- The chains under the given bundle. -/
abbrev chainsAtProj : (chainsAt e x).toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory :=
  (restrictPointsι (chainsUnder L e b) (actsAt e x) actsAt_of_hom).comp
    (ClassicalPrestack.elementsProj _ _)

end Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {b : (squareRootGerbe L).obj} {x : testScheme ((squareRootGerbeProj L).obj b).algebra ⟶ X}
  (τ : PointSection ((squareRootGerbeProj L).obj b) x) {V : X.left.Opens} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

include hx in
/-- The point of the disc of a chain lies in an open if the moving point does. -/
theorem isLabelIn_actionPoint {c : (actionFibre L e).obj}
    {m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj c}
    (hm : actingPoint c = testHom ((squareRootGerbeProj L).map m).map ≫ x) :
    IsLabelIn V (actionPoint hG τ hm) := fun i => by
  have h : (colourDisc hG c).point.chain.points i = testHom (crossDisc hG c).chain.map ≫
      testHom ((squareRootGerbeProj L).map m).map ≫ x :=
    (colourDisc_points_eq hG c i).trans (congrArg (_ ≫ ·) hm)
  change ⊤ ≤ ((colourDisc hG c).point.chain.points i).left ⁻¹ᵁ V
  rw [h]
  exact fun p _ => hx trivial

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- **The points of the Grassmannian** of the chains. -/
def toOpenGrassmannian :
    (chainsAt e x).toBasedCategory ⥤ᵇ (openGrassmannian H V).toBasedCategory where
  obj y := ⟨⟨actionPoint hG τ y.property, Grassmannian.hasBaseChanges_point hH _⟩,
    isLabelIn_actionPoint hG τ hx y.property⟩
  map {y z} φ := ObjectProperty.homMk (ObjectProperty.homMk
    (actionPointMap hG τ y.property φ.hom.2 z.property))
  map_id y := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (RootedGrassmannianPoint.Hom.ext
    (congrArg RootedColourChain.Hom.point
      (((chainColour hG e).toFunctor ⋙ discPoint hG s).map_id y.obj.1))))
  map_comp φ ψ := ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ (RootedGrassmannianPoint.Hom.ext
    (congrArg RootedColourChain.Hom.point
      (((chainColour hG e).toFunctor ⋙ discPoint hG s).map_comp φ.hom.1 ψ.hom.1))))
  w := congrArg (chainsAtProj e x).toFunctor.comp
      ((chainColour hG e).comp (discChain hL hG s)).w

end SatakeTheory.MainEquivalence

end
