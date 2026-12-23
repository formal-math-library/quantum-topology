import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules

/-!
# Additivity of the crystals of Satake modules

## Main results

* `SatakeTheory.OneLabel.additive_levelCrystal`: crystals of Satake modules are additive.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry Limits LanglandsStatement LanglandsTheory DerivedGeometry SSet
  InfinityCat
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.OneLabel

attribute [local instance] additiveCrystals smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- An equivalence of additive categories is additive. -/
theorem additive_of_isEquivalence {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasBinaryProducts C] (F : C ⥤ D) [F.IsEquivalence] : F.Additive :=
  Functor.additive_of_preserves_binary_products F

/-- **Crystals of Satake modules** are additive. -/
theorem additive_levelCrystal {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (hE : ∀ Y, (E Y).IsEquivalence) (N : ℕ) : (levelCrystal ρ P E N).Additive := by
  have := hE (ambientSmooth ρ N)
  let _ : Preadditive (SSet.hoFunctor.obj (Prestack.QCoh
      (schemePrestack (ambientSmooth ρ N).obj).deRham : SSet.{u + 1})) :=
    hoPreadditive (Prestack.isStableCategory_qcoh _)
  have := additive_of_isEquivalence (E (ambientSmooth ρ N))
  have : (ObjectProperty.ιOfLE (isSatakeModule_le ρ P N)).Additive := ⟨rfl⟩
  rw [levelCrystal_eq]
  exact inferInstanceAs (ObjectProperty.ιOfLE (isSatakeModule_le ρ P N) ⋙
    DerivedCategory.singleFunctor (DModule (ambientSmooth ρ N).obj) (levelDegree ρ N) ⋙
      E (ambientSmooth ρ N)).Additive

end SatakeTheory.OneLabel

end
