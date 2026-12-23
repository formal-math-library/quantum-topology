/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.ClosedCohomology.AmbientClass
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseConstant
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseImage

/-!
# Cup products with inverse images of classes

Let `f : Y ⟶ X` be smooth and `y` the inverse image of a class `x` on a closed subset of `X`. The
inverse image of a cup product with `x`, followed by classes into a holonomic module on a closed
subset of `Y`, is the cup product of `y` with such an inverse image.

## Main results

* `SatakeTheory.IsPullbackClass.isFamilyCup`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] {f : Y ⟶ X} [Smooth f.left] {a : ℕ}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
  {t : (singleFunctor _ 0).obj (structureModule Y) ⟶ K}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) K (a : ℤ)}

variable {W : Closeds Y.left}

/-- A shift of a holonomic module on a closed subset is a holonomic complex on it. -/
theorem holonomicOn_single {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hN : IsHolonomicDModule N)
    (hW : ∀ V : Y.left.Opens, Disjoint (V : Set Y.left) W → IsZeroOn N V) (n : ℤ) :
    holonomicOn Y W (((singleFunctor _ 0).obj N)⟦n⟧) := by
  obtain ⟨_, _⟩ := isTriangulated_holonomicOn Y W
  refine (holonomicOn Y W).le_shift n _ ⟨holonomicComplexes_of_module (X := Y) hN, ?_⟩
  exact supportOutside_of_isZeroOn W.isClosed hW

variable [IsAlgClosed k] {Z : Closeds X.left}
  {K₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
  {t₁ : (singleFunctor _ 0).obj (structureModule X) ⟶ K₁}
  {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule X)) K₁ (a : ℤ)}

/-- **Inverse images of cup products** are cup products with the inverse image of the class. -/
theorem IsPullbackClass.isFamilyCup
    (hy : IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t₁ y₁ t y)
    (ht₁ : IsConstantComplex Z t₁) (ht : IsConstantComplex W t) (hY : smoothSeparated k Y)
    (hX : smoothSeparated k X) (hWZ : W ≤ Z.preimage f.left.continuous)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {z z' : ∀ n, Ext (structureModule X) M n} (hz : IsFamilyCup t₁ y₁ z z')
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hN : IsHolonomicDModule N)
    (hW : ∀ V : Y.left.Opens, Disjoint (V : Set Y.left) W → IsZeroOn N V)
    (ψ : ∀ n, Ext ((modulePullback f).obj M) N n) :
    IsFamilyCup t y
      (gradedPre (transferPullbackEvalIso f).inv (gradedComp (gradedMap (modulePullback f) z) ψ))
      (gradedPre (transferPullbackEvalIso f).inv
        (gradedComp (gradedMap (modulePullback f) z') ψ)) :=
  hz.inverseImage (modulePullback f) hy ψ
    (fun n g => (ht.2 _ (holonomicOn_single hN hW n) g).exists) fun n _ _ hg =>
      ((ht₁.inverseImage hY hX f).2 _
        (holonomicOn_single hN (fun V hV => hW V (hV.mono_right hWZ)) n) _).unique hg rfl

end SatakeTheory

end
