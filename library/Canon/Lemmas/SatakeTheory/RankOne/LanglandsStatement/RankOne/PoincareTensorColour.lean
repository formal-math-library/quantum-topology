import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PoincareMultiplicative

/-!
# Multiplicativity of a Poincaré bundle in the homotopy category

In the monoidal homotopy category of sheaves the value of a Poincaré bundle at a tensor product
of two families of line bundles is the tensor product of its values at the two, so values known
up to isomorphism multiply.

## Main results

* `LanglandsStatement.HasPoincareLaws.nonempty_iso_underlyingColour_tensor`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
open InfinityCat InfinityCat.Operators

namespace SatakeTheory.RankOne.LanglandsStatement

open SatakeTheory.RankOne _root_.LanglandsStatement
open ClassicalLanglands

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
     (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}
  {W : Prestack k}

/-- **Values of a Poincaré bundle multiply**: if it is `A` at the first and `B` at the second of
two families of line bundles, it is `A ⊗ B` at their tensor product. -/
theorem HasPoincareLaws.nonempty_iso_underlyingColour_tensor (hP : HasPoincareLaws L a m P)
    (hW : IsSymmetricMonoidal (Prestack.qcohProj W)) (h : W ⟶ LanglandsStatement.localSystems X Z)
    (p : W ⟶ (picardSquare X).deRham) {A B : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌}
    (iA : hoObj (familyValue h P (p ≫ ClassicalPrestack.deRhamMap (picardSquareFst X))) ≅ hoObj A)
    (iB : hoObj (familyValue h P (p ≫ ClassicalPrestack.deRhamMap (picardSquareSnd X))) ≅
      hoObj B) :
    Nonempty (underlyingColour (C := ⟨(Prestack.QCohTensor W : SSet.{u + 1}),
        Prestack.qcohProj W, hW⟩) (familyValue h P (p ≫ ClassicalPrestack.deRhamMap m)) ≅
      underlyingColour A ⊗ underlyingColour B) := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Prestack.QCohTensor W : SSet.{u + 1}), Prestack.qcohProj W, hW⟩
  obtain ⟨e⟩ := nonempty_iso_tensor_of_isTensorOf (C := C)
    (hP.isTensorOf_familyValue h p)
    (underlyingColour (C := C) (familyValue h P (p ≫ ClassicalPrestack.deRhamMap m))).2
  exact ⟨e ≪≫ MonoidalCategory.tensorIso ((underlyingToColours C).mapIso iA)
    ((underlyingToColours C).mapIso iB)⟩

end SatakeTheory.RankOne.LanglandsStatement
