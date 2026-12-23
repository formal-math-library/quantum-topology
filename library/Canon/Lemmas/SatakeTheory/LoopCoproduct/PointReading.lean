/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BoxKunneth
import Canon.Lemmas.SatakeTheory.LoopCoproduct.BoxCup

/-!
# Classes out of a point, read on the space

The classes of a module on a smooth space out of the functions of a point are those out of the
functions of the space.

## Main definitions

* `SatakeTheory.readPoint`: classes out of the functions of a point, read out of those of the space.
* `SatakeTheory.actPointLinear`: inverse images of such classes, as a linear map.

## Main results

* `SatakeTheory.isFamilyCup_readPoint`
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  DerivedCategory TopologicalSpace LanglandsSatake.SmoothSpace

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

theorem gradedPreEquiv_apply {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [HasExt.{w} C] {A B D : C} (e : A ≅ B) (z : ∀ n, Ext.{w} B D n) :
    gradedPreEquiv k e z = gradedPre e.hom z :=
  rfl

variable {k : Type u} [Field k] [CharZero k] {Q R T : SmoothSpace k}

/-- Classes out of the functions of a base, read out of the functions of the space. -/
def readAlong (r : R ⟶ T) (M : R.Modules) :
    (∀ n, Ext.{u} (((smoothPullbackSystem k).pull r).obj (structureModule T.toOver)) M n) ≃ₗ[k]
      ∀ n, Ext.{u} (structureModule R.toOver) M n :=
  gradedPreEquiv k (transferPullbackEvalIso r.map).symm

theorem readAlong_apply (r : R ⟶ T) (M : R.Modules)
    (z : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull r).obj (structureModule T.toOver)) M n) :
    readAlong r M z = gradedPre (transferPullbackEvalIso r.map).inv z :=
  gradedPreEquiv_apply _ z

theorem isFamilyCup_readAlong {r : R ⟶ T} {M : R.Modules}
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R.toOver))}
    {t : (singleFunctor _ 0).obj (structureModule R.toOver) ⟶ L} {a : ℕ}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule R.toOver)) L (a : ℤ)}
    {z z' : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull r).obj (structureModule T.toOver)) M n} :
    IsFamilyCup t y (readAlong r M z) (readAlong r M z') ↔ IsCupOver r t y z z' := by
  rw [readAlong_apply, readAlong_apply]
  rfl

/-- Classes out of the functions of a point, read out of the functions of the space. -/
def readPoint (R : SmoothSpace k) (M : R.Modules) :
    PointClasses R M ≃ₗ[k] ∀ n, Ext.{u} (structureModule R.toOver) M n :=
  readAlong (T := point k) ((systemPoints k).terminal.from R) M

/-- Reading classes on the space respects cup products. -/
theorem isFamilyCup_readPoint {M : R.Modules}
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R.toOver))}
    {t : (singleFunctor _ 0).obj (structureModule R.toOver) ⟶ L} {a : ℕ}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule R.toOver)) L (a : ℤ)}
    {z z' : PointClasses R M} :
    IsFamilyCup t y (readPoint R M z) (readPoint R M z') ↔ IsPointCup t y z z' :=
  isFamilyCup_readAlong (T := point k)

/-- Inverse images of classes, composed with classes `ψ`, as a linear map. -/
def actPointLinear (μ : Q ⟶ R) {M : R.Modules} {K : Q.Modules}
    (ψ : ∀ n, Ext ((modulePullback μ.map).obj M) K n) : PointClasses R M →ₗ[k] PointClasses Q K :=
  (smoothPullbackSystem k).actClassesLinear k (systemPoints k).O μ
    ((systemPoints k).terminal.from R) ((systemPoints k).terminal.from Q)
    ((systemPoints k).terminal.hom_ext _ _) ψ

theorem actPointLinear_apply (μ : Q ⟶ R) {M : R.Modules} {K : Q.Modules}
    (ψ : ∀ n, Ext ((modulePullback μ.map).obj M) K n) (z : PointClasses R M) :
    actPointLinear μ ψ z = actPoint μ ψ z :=
  rfl

end SatakeTheory

end
