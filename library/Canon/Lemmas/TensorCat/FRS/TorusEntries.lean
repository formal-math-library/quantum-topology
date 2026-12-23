/-
Vanishing and unit entries of the matrix of induction multiplicities.
-/
import Canon.Lemmas.TensorCat.FRS.Bridge
import Canon.Lemmas.TensorCat.FRS.Frobenius
import Canon.TensorCat.SeparableAlgebra
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Entries of the matrix of induction multiplicities

* `TensorCat.inductionMultiplicity_eq_zero_of_twist_ne`: an entry between different twists is zero.
* `TensorCat.inductionMultiplicity_unit_unit`: the entry at the unit object is the dimension of the
  bimodule endomorphisms of the algebra.
* `TensorCat.SymmetricSeparability.isSeparableAlgebra`: the algebra is separable.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]

/-- An algebra with a central copairing that splits the multiplication is separable. -/
theorem SymmetricSeparability.isSeparableAlgebra {θ : 𝟭 C ≅ 𝟭 C}
    (S : SymmetricSeparability θ A) : IsSeparableAlgebra A := by
  refine ⟨copairingComul S.copairing, ?_, ?_, ?_⟩
  · calc copairingComul S.copairing ≫ μ[A]
        = (λ_ A).inv ≫ S.copairing ▷ A ≫ (α_ A A A).hom ≫ (A ◁ μ[A] ≫ μ[A]) := by
          simp [copairingComul]
      _ = (λ_ A).inv ≫ (S.copairing ≫ μ[A]) ▷ A ≫ μ[A] := by
          rw [MonObj.mul_assoc_flip]; simp
      _ = _ := by rw [S.copairing_mul, MonObj.one_mul, Iso.inv_hom_id]
  · rw [S.central]
    calc _ = 𝟙 _ ⊗≫ (A ⊗ A) ◁ S.copairing ⊗≫ (A ◁ μ[A] ≫ μ[A]) ▷ A := by monoidal
      _ = 𝟙 _ ⊗≫ ((A ⊗ A) ◁ S.copairing ≫ μ[A] ▷ (A ⊗ A)) ⊗≫ μ[A] ▷ A := by
          rw [MonObj.mul_assoc_flip]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  · dsimp only [copairingComul]
    calc _ = 𝟙 _ ⊗≫ S.copairing ▷ (A ⊗ A) ⊗≫ A ◁ (μ[A] ▷ A ≫ μ[A]) := by monoidal
      _ = 𝟙 _ ⊗≫ (S.copairing ▷ (A ⊗ A) ≫ (A ⊗ A) ◁ μ[A]) ⊗≫ A ◁ μ[A] := by
          rw [MonObj.mul_assoc]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

variable {k : Type w} [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- The entry at two objects whose twists are different scalars is zero. -/
theorem inductionMultiplicity_eq_zero_of_twist_ne [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) (S : SymmetricSeparability θ A) {U V : C} {a c : k}
    (ha : θ.hom.app U = a • 𝟙 U) (hc : θ.hom.app V = c • 𝟙 V) (hne : a ≠ c) :
    inductionMultiplicity k true false A U V = 0 := by
  rw [inductionMultiplicity_eq_finrank_shift]
  have h : ∀ Φ : Bimod.shift (Center.revObj U) (Center.ofBraidedObj V) (Bimod.regular (Mon.mk A)) ⟶
      Bimod.regular (Mon.mk A), Φ = 0 := fun Φ =>
    Bimod.shift_hom_eq_zero_of_twist_ne hθ S.form S.copairing S.zigzag_left S.symm_form ha hc hne Φ
  have : Subsingleton
      (Bimod.shift (Center.crossingObj true U) (Center.crossingObj false V)
          (Bimod.regular (Mon.mk A)) ⟶ Bimod.regular (Mon.mk A)) :=
    ⟨fun Φ Ψ => (h Φ).trans (h Ψ).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- The entry at the unit object is the dimension of the bimodule endomorphisms of the
algebra. -/
theorem inductionMultiplicity_unit_unit :
    inductionMultiplicity k true false A (𝟙_ C) (𝟙_ C) =
      Module.finrank k ((BimoduleStructure.self A).homSubmodule k (BimoduleStructure.self A)) := by
  rw [inductionMultiplicity_eq_finrank_shift, (BimoduleStructure.homLinearEquiv k _ _).finrank_eq]
  let e : Bimod.shift (Center.crossingObj true (𝟙_ C)) (Center.crossingObj false (𝟙_ C))
      (Bimod.regular (Mon.mk A)) ≅ (BimoduleStructure.self A).toBimodObj := by
    refine Bimod.isoOfIso ((λ_ (A ⊗ 𝟙_ C)) ≪≫ ρ_ A) ?_ ?_
    all_goals
      dsimp [BimoduleStructure.self, BimoduleStructure.toBimodObj, Center.crossingObj, Bimod.shift,
        Bimod.shiftLeft, Bimod.shiftRight, Bimod.regular, Center.revObj, Center.ofBraidedObj, Iso.trans_hom]
      simp only [braiding_tensorUnit_left, braiding_tensorUnit_right]
      monoidal
  exact (Linear.homCongr k e (Iso.refl (BimoduleStructure.self A).toBimodObj)).finrank_eq

end TensorCat
