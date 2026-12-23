import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.PointClasses

/-!
# The affine Grassmannian at a rational point of an open

The affine Grassmannian at a rational point of an open of the curve lies in the chains over this
open, and their labelled point is constant there.  So the restriction of a half-twisted sheaf to
this affine Grassmannian is a pullback of its crystal over the open.

## Main definitions and results

* `SatakeTheory.LocalHecke.fibreChainsIn`: the affine Grassmannian in the chains over the open.
* `SatakeTheory.LocalHecke.fibreChainsIn_comp_curveIn`: the labelled point is constant.
* `SatakeTheory.LocalHecke.sheafClass_fibreRestriction`: restriction to the affine Grassmannian.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.CrystalPoint (openDeRham)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {U : X.left.Opens}
  {x : testScheme (CommAlgCat.of k k) ⟶ X} (hx : Set.range x.left ⊆ U)

include hx in
/-- The chains of the affine Grassmannian at a rational point of an open lie over the open. -/
theorem liesIn_inclusion (A : (grassmannianGerbeAt (H := H) x).obj) :
    liesIn hL U (((grassmannianGerbeAt.inclusion x).comp (grassmannianChains hL 0)).obj A) := by
  have key {B : CommAlgCat.{u} k} {f g : testScheme B ⟶ X} (e : f = g) (h : ⊤ ≤ g.left ⁻¹ᵁ U) :
      ⊤ ≤ f.left ⁻¹ᵁ U := e ▸ h
  have h (B : CommAlgCat.{u} k) : ⊤ ≤ (constantValue x B).left ⁻¹ᵁ U := fun _ _ => hx ⟨_, rfl⟩
  exact fun i => key (A.property i) (h _)

/-- The affine Grassmannian at a rational point of an open, in the chains over the open. -/
def fibreChainsIn : (grassmannianGerbeAt (H := H) x).toBasedCategory ⥤ᵇ
    (chainsIn hL U).toBasedCategory :=
  ClassicalPrestack.restrictPointsLift _ (liesIn_inclusion hL hx)

/-- **The labelled point is constant** on the affine Grassmannian at a rational point. -/
theorem fibreChainsIn_comp_curveIn (s : Prestack.point k ⟶ (ClassicalPrestack.base k).deRham)
    {x' : testScheme (CommAlgCat.of k k) ⟶ openOver U} (h : x' ≫ openι U = x) :
    ClassicalPrestack.deRhamMap (fibreChainsIn (H := H) hL hx) ≫ curveIn hL U =
      Prestack.toPoint _ ≫ s ≫ ClassicalPrestack.deRhamMap (constantPoint x') := by
  have := CrystalPoint.mono_schemePoints_openι U
  have : Mono (Hom.points (openDeRham U)) := mono_points_functorDeRham _
  have h₁ : ClassicalPrestack.deRhamMap (constantPoint x') ≫ openDeRham U =
      ClassicalPrestack.deRhamMap (constantPoint x) := by
    rw [← h, ← constantPoint_comp]
    rfl
  have h₂ := congrArg ClassicalPrestack.deRhamMap (inclusion_comp_curvePoint (H := H) hL x)
  have h₃ : (ClassicalPrestack.deRhamMap (fibreChainsIn (H := H) hL hx) ≫ curveIn hL U) ≫
      openDeRham U = (Prestack.toPoint _ ≫ s ≫ ClassicalPrestack.deRhamMap (constantPoint x')) ≫
        openDeRham U := by
    rw [Category.assoc, curveIn_comp, Category.assoc, Category.assoc, h₁,
      ← Category.assoc (Prestack.toPoint _), hom_deRham_base_ext (Prestack.toPoint _ ≫ s)
        (ClassicalPrestack.deRhamMap (grassmannianGerbeAt (H := H) x).toFinal)]
    exact h₂
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((cancel_mono (Hom.points (openDeRham U))).1 (congrArg Hom.points h₃)))

/-- The affine Grassmannian at a rational point maps to the open through the point. -/
theorem exists_fibreChainsIn_comp_curveIn :
    ∃ m : Prestack.point k ⟶ (CrystalPoint.schemePrestack (openOver U)).deRham,
      ClassicalPrestack.deRhamMap (fibreChainsIn (H := H) hL hx) ≫ curveIn hL U =
        Prestack.toPoint _ ≫ m := by
  obtain ⟨s⟩ := nonempty_pointToBase k
  obtain ⟨x', hx', -⟩ := openOver_lift U x hx
  exact ⟨_, fibreChainsIn_comp_curveIn hL hx s hx'⟩

/-- **Restriction to the affine Grassmannian** at a rational point of an open is a pullback of the
crystal over the open. -/
theorem sheafClass_fibreRestriction [CharZero k] [InnerFibration (automorphicFamily.proj k H X)]
    (M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌) (hM hy) :
    sheafClass (fibreRestriction M.1 hM x) = sheafClass ((hoPullback (fibreChainsIn hL hx)).obj
      ((crystalsIn hL U).obj ⟨HomotopyCategory.mk M, hy⟩)).as.as := by
  let c := pullbackClass (chainsIso hL _).hom (crystalClass hL hy (alone (heckeColour.{u} 0)))
  have h : sheafClass (grassmannianRestriction M.1 hM) =
      pullbackClass (ClassicalPrestack.deRhamMap (grassmannianChains hL 0)) c :=
    (sheafClass_grassmannianRestriction hL M hM hy).trans (pullbackClass_pullbackClass _ _ _).symm
  have h' : sheafClass ((crystalsIn hL U).obj ⟨HomotopyCategory.mk M, hy⟩).as.as =
      pullbackClass (ClassicalPrestack.deRhamMap (chainsInι hL U)) c :=
    (pullbackClass_sheafClass _ _).symm.trans (congrArg _ (sheafClass_stepCrystals hL _))
  refine (pullbackClass_sheafClass _ _).symm.trans ((congrArg _ h).trans (Eq.trans ?_
    ((congrArg _ h').symm.trans (pullbackClass_sheafClass _ _))))
  refine (pullbackClass_pullbackClass _ _ c).trans (Eq.trans ?_
    (pullbackClass_pullbackClass _ _ c).symm)
  rfl

end SatakeTheory.LocalHecke

end
