import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Lemmas.Simple.Bicone
import Canon.Lemmas.TensorCat.IsingFPdim
import Canon.Other.Proofs.Category.RankFour
import Canon.TensorCat.IsingModular

/-!
# Ising categories: the two definitions agree

`CategoryTheory.IsIsingFusion k C` asks for a fusion category of Frobenius–Perron dimension `4`
that is not pointed; `Canon.IsIsingCategory C` asks for a fusion category over the complex numbers
with three simple objects that multiply by the Ising fusion rules.
-/

universe v u

namespace Published3.Links

open CategoryTheory Limits MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]

/-- A rigid linear abelian monoidal category over the complex numbers is a fusion category with the
Ising fusion rules exactly when it is a fusion category of Frobenius–Perron dimension `4` that is
not pointed. -/
theorem isIsingCategory_iff : Canon.IsIsingCategory C ↔ IsIsingFusion ℂ C := by
  constructor
  · rintro ⟨_, δ, X, hδ, hX, hδ1, -, -, hall, hδδ, hδX, hXδ, hXX⟩
    have : IsFusion ℂ C := IsFusion.of_otherFusionCategory ℂ C
    exact ⟨this, (isIsing_iff_FPdimCat_eq_four ℂ).1 ⟨IsFusion.simple_unit ℂ C, δ, X, hδ, hX,
      not_nonempty_iff.1 hδ1, hall, hδδ, hδX, hXδ, BinaryBiproduct.bicone _ _,
      ⟨BinaryBiproduct.isBilimit _ _⟩, hXX⟩⟩
  · rintro ⟨_, h⟩
    obtain ⟨h1, δ, X, hδ, hX, hδ1, hall, ⟨d⟩, hδX, hXδ, b, ⟨hb⟩, ⟨e⟩⟩ :=
      (isIsing_iff_FPdimCat_eq_four ℂ).2 h
    refine ⟨IsFusion.toOtherFusionCategory ℂ C, δ, X, hδ, hX, not_nonempty_iff.2 hδ1, fun ⟨i⟩ => ?_,
      fun ⟨i⟩ => ?_, hall, ⟨d⟩, hδX, hXδ, ⟨e ≪≫ biprod.uniqueUpToIso _ _ hb⟩⟩
    · exact not_simple_binaryBicone_pt b (Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ λ_ (𝟙_ C)))
    · exact not_simple_binaryBicone_pt b (Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ d))

end Published3.Links
