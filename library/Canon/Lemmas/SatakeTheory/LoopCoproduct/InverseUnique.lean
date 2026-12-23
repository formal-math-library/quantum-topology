/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Existence
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseComposition

/-!
# Uniqueness of inverse images of classes

Inverse images of classes on closed subsets along smooth maps are unique, and so an inverse image
along a composite is one of the inverse image along the second map.

## Main results

* `SatakeTheory.IsPullbackClass.of_comp_modulePullback`
* `SatakeTheory.exists_isInverseImage`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake DerivedCategory
  TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] HasDerivedCategory.standard preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {Q R T : Over (Spec (CommRingCat.of k))} [Smooth Q.hom] [Smooth R.hom] [Smooth T.hom] {f : Q ⟶ R}
  {g : R ⟶ T} [Smooth f.left] [Smooth g.left] [Smooth (f ≫ g).left] {a : ℤ}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T))}
  {K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
  {K'' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Q))}
  {t : (singleFunctor _ 0).obj (structureModule T) ⟶ K}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule T)) K a}
  {t' : (singleFunctor _ 0).obj (structureModule R) ⟶ K'}
  {y' : ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K' a}
  {t'' : (singleFunctor _ 0).obj (structureModule Q) ⟶ K''}
  {y'' y₂ : ShiftedHom ((singleFunctor _ 0).obj (structureModule Q)) K'' a}
  {Z : Closeds T.left} {Z' : Closeds R.left} {W : Closeds Q.left}

/-- **Inverse images of classes along a smooth map are unique.** -/
theorem IsPullbackClass.eq_of_isConstantComplex {f : Q ⟶ T} [Smooth f.left]
    (h : IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t y t'' y'')
    (h₂ : IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t y t'' y₂)
    (hQ : smoothSeparated k Q) (hT : smoothSeparated k T) (ht : IsConstantComplex Z t)
    (hK : holonomicOn Q (Z.preimage f.left.continuous) K'') : y'' = y₂ := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨r₂, hr₂, rfl⟩ := h₂
  rw [((ht.inverseImage hQ hT f).2 _ hK _).unique hr hr₂]

/-- An inverse image along a composite of smooth maps is one of the inverse image along the
second. -/
theorem IsPullbackClass.of_comp_modulePullback
    (h : IsPullbackClass (modulePullback (f ≫ g)) (transferPullbackEvalIso (f ≫ g)).inv t y
      t'' y'')
    (h' : IsPullbackClass (modulePullback g) (transferPullbackEvalIso g).inv t y t' y')
    (hQ : smoothSeparated k Q) (hR : smoothSeparated k R) (hT : smoothSeparated k T)
    (ht : IsConstantComplex Z t) (ht' : IsConstantComplex Z' t') (hK : holonomicOn Q W K'')
    (hW : W ≤ Z'.preimage f.left.continuous) (hZ : Z' ≤ Z.preimage g.left.continuous) :
    IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t' y' t'' y'' := by
  obtain ⟨r, hr, -⟩ := (ht'.inverseImage hQ hR f).2 _ (holonomicOn_mono hW _ hK) t''
  have h₁ : IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t' y' t'' _ :=
    ⟨r, hr, rfl⟩
  rwa [h.eq_of_isConstantComplex (h'.comp_modulePullback h₁) hQ hT ht (holonomicOn_mono ?_ _ hK)]
  exact hW.trans fun p hp => hZ hp

/-- A class on a closed subset of a proper variety has an inverse image on the preimage. -/
theorem exists_isInverseImage [IsProper T.hom] {Z : Set T.left} {hZ : IsClosed Z} {a : ℕ}
    (hR : smoothSeparated k R) (hT : smoothSeparated k T) (g : R ⟶ T) [Smooth g.left]
    (x : closedCohomology T hZ a) :
    ∃ (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R)))
      (t : (singleFunctor _ 0).obj (structureModule R) ⟶ K)
      (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K (a : ℤ)),
      IsConstantComplex (Closeds.preimage ⟨Z, hZ⟩ g.left.continuous) t ∧ IsInverseImage g x t y :=
  ⟨_, _, _, (isConstantComplex_toConstantComplex T hZ).inverseImage hR hT g,
    isPullbackClass_self _ _ _⟩

end SatakeTheory

end
