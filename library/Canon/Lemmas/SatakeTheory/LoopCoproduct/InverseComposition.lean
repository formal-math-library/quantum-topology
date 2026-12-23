/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.Fibre.EvalComposition
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseCup

/-!
# Inverse images of classes along composites of smooth maps

Inverse images of classes on closed subsets along smooth maps compose.

## Main results

* `SatakeTheory.IsPullbackClass.comp_modulePullback`, `SatakeTheory.IsPullbackClass.of_modulePullback`
* `SatakeTheory.IsInverseImage.comp_modulePullback`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

/-- The inverse of a triangle of isomorphisms. -/
theorem inv_comp_eq_of_triangle {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {A B : C}
    {X Y : D} {γ : X ⟶ F.obj A} {r : A ≅ B} {f : F.obj B ≅ Y} {q : X ≅ Y}
    (h : γ ≫ F.map r.hom ≫ f.hom = q.hom) : q.inv ≫ γ = f.inv ≫ F.map r.inv := by
  rw [Iso.inv_comp_eq, ← h]
  simp

variable {k : Type u} [Field k] [CharZero k] {Q R T : Over (Spec (CommRingCat.of k))}
  [Smooth R.hom] [Smooth T.hom] {f : Q ⟶ R} {g : R ⟶ T}

variable (f g) in
/-- The evaluations of the functions along the two maps of a composite and along the composite. -/
theorem eval_comp_compareIso :
    (transferPullbackEvalIso f).inv ≫ (modulePullback f).map (transferPullbackEvalIso g).inv ≫
        (transferPullbackCompareIso f g rfl).symm.hom.app (structureModule T) =
      (transferPullbackEvalIso (f ≫ g)).inv := by
  have h := inv_comp_eq_of_triangle (F := modulePullback f) (comp_map_transferPullbackEvalIso rfl
    (isPullbackComposition_compareIso f g rfl (structureModule T)))
  have h' := (transferPullbackCompareIso f g rfl).hom_inv_id_app (structureModule T)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.comp_id _))

variable [Smooth f.left] [Smooth g.left] [Smooth (f ≫ g).left] {a : ℤ}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T))}
  {K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
  {K'' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Q))}
  {t : (singleFunctor _ 0).obj (structureModule T) ⟶ K}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule T)) K a}
  {t' : (singleFunctor _ 0).obj (structureModule R) ⟶ K'}
  {y' : ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K' a}
  {t'' : (singleFunctor _ 0).obj (structureModule Q) ⟶ K''}
  {y'' : ShiftedHom ((singleFunctor _ 0).obj (structureModule Q)) K'' a}

/-- **Inverse images of classes along smooth maps compose.** -/
theorem IsPullbackClass.comp_modulePullback
    (h : IsPullbackClass (modulePullback g) (transferPullbackEvalIso g).inv t y t' y')
    (h' : IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t' y' t'' y'') :
    IsPullbackClass (modulePullback (f ≫ g)) (transferPullbackEvalIso (f ≫ g)).inv t y t'' y'' :=
  h.comp (transferPullbackCompareIso f g rfl).symm (eval_comp_compareIso f g) h'

/-- An inverse image along a composite of smooth maps is one of the inverse image. -/
theorem IsPullbackClass.of_modulePullback
    (h : IsPullbackClass (modulePullback (f ≫ g)) (transferPullbackEvalIso (f ≫ g)).inv t y
      t'' y'') :
    IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv
      (pullbackClass (modulePullback g) (transferPullbackEvalIso g).inv t)
      (pullbackClass (modulePullback g) (transferPullbackEvalIso g).inv y ≫
        ((modulePullback g).mapDerivedCategory.commShiftIso a).hom.app K) t'' y'' :=
  h.of_comp (transferPullbackCompareIso f g rfl).symm (eval_comp_compareIso f g)

/-- **Inverse images of a class on a proper variety compose** with inverse images along smooth
maps. -/
theorem IsInverseImage.comp_modulePullback [IsProper T.hom] {Z : Set T.left} {hZ : IsClosed Z}
    {a : ℕ} {x : closedCohomology T hZ a}
    {y' : ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K' (a : ℤ)}
    {y'' : ShiftedHom ((singleFunctor _ 0).obj (structureModule Q)) K'' (a : ℤ)}
    (h : IsInverseImage g x t' y')
    (h' : IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t' y' t'' y'') :
    IsInverseImage (f ≫ g) x t'' y'' :=
  IsPullbackClass.comp_modulePullback h h'

end SatakeTheory

end
