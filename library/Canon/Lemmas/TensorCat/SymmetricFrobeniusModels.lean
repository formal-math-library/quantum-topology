import Canon.TensorCat.FRS.SpecialFrobenius
import Canon.TensorCat.TwistPivotal
import Canon.Lemmas.Frobenius.Examples
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.Frobenius.TensorSquare
import Canon.Lemmas.ModifiedTrace.TwistedDuality
import Canon.Lemmas.TensorCat.FRS.FGFrobenius
import Canon.Lemmas.TensorCat.FRS.PairingCurry
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# Δ-separable and symmetric Frobenius algebras of vector spaces

The coevaluation that the pivotal structure of a ribbon structure gives, and three algebras of
finite-dimensional rational vector spaces: the pairs, the matrices with the trace and the
matrices with a trace twisted by a diagonal matrix.
-/

universe v u

namespace TensorCat.SymmetricFrobeniusModels

open CategoryTheory MonoidalCategory MonObj ComonObj Frobenius

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The coevaluation of the pivotal structure of a ribbon structure is the twisted one. -/
theorem coevaluation_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (X : C) :
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((twistPivotal θ hθ.1).pivotalIso X).inv =
      coevaluationTwisted θ X :=
  (coevaluation_comp_whiskerLeft_inv_of_hom_eq θ ((twistPivotal θ hθ.1).pivotalIso X) rfl).trans
    (ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ X).symm

/-- An algebra with a form is symmetric exactly when its pairing is unchanged by the braiding
followed by the twist. -/
theorem isSymmetricAlgebra_iff_pairing (θ : 𝟭 C ≅ 𝟭 C) (A : C) [MonObj A] (f : A ⟶ 𝟙_ C) :
    IsSymmetricAlgebra A θ f ↔ (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ f = μ[A] ≫ f := by
  have hl : pairingMapLeft A θ f =
      pairingCurry A ((β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ f) :=
    (pairingCurry_braiding A (θ.hom.app A) (μ[A] ≫ f)).symm
  rw [IsSymmetricAlgebra, hl]
  exact ⟨fun h => (pairingCurry_injective A h).symm, fun h => congrArg (pairingCurry A) h.symm⟩

end General

open scoped TensorProduct

variable (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] [Coalgebra ℚ A]
  [FrobeniusAlgebra ℚ A]

/-- Δ-separability of a Frobenius algebra of vector spaces is `μ (Δ 1) = 1`. -/
theorem comul_mul_iff :
    letI := FGModuleCat.frobeniusObj ℚ A
    Δ[FGModuleCat.of ℚ A] ≫ μ[FGModuleCat.of ℚ A] = 𝟙 _ ↔
      LinearMap.mul' ℚ A (CoalgebraStruct.comul (1 : A)) = 1 := by
  let _ := FGModuleCat.frobeniusObj ℚ A
  refine ⟨fun h => congrArg (fun f => f.hom.hom (1 : A)) h, fun h => ?_⟩
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
  change LinearMap.mul' ℚ A (CoalgebraStruct.comul a) = a
  rw [FrobeniusAlgebra.mul'_comul_eq_mul_left, h, _root_.mul_one]

/-- Symmetry of a Frobenius algebra of vector spaces is `ε (a b) = ε (b a)`. -/
theorem symmetric_iff :
    letI := FGModuleCat.frobeniusObj ℚ A
    IsSymmetricAlgebra (FGModuleCat.of ℚ A) (Iso.refl _) ε[FGModuleCat.of ℚ A] ↔
      ∀ a b : A, (CoalgebraStruct.counit (a * b) : ℚ) = CoalgebraStruct.counit (b * a) := by
  let _ := FGModuleCat.frobeniusObj ℚ A
  rw [isSymmetricAlgebra_iff_pairing]
  simp only [Iso.refl_hom, NatTrans.id_app, id_whiskerRight]
  exact ⟨fun h a b => congrArg (fun f => f.hom.hom (b ⊗ₜ[ℚ] a)) h,
    fun h => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun a b => h b a))⟩

/-- The pairs with the sum of the coordinates as counit. -/
noncomputable abbrev pairs : FrobeniusObj (FGModuleCat.of ℚ (Fin 2 → ℚ)) :=
  FGModuleCat.weightedFrobenius ℚ fun _ => 1

/-- The pairs are Δ-separable and symmetric. -/
theorem pairs_comul_mul_symmetric :
    (@ComonObj.comul _ _ _ _ pairs.toComonObj ≫ @MonObj.mul _ _ _ _ pairs.toMonObj = 𝟙 _) ∧
      @IsSymmetricAlgebra _ _ _ _ (FGModuleCat.of ℚ (Fin 2 → ℚ)) pairs.toMonObj _
        (Iso.refl _) (@ComonObj.counit _ _ _ _ pairs.toComonObj) := by
  let _ := weightedCoalgebra ℚ fun _ : Fin 2 => (1 : ℚˣ)
  have : FrobeniusAlgebra ℚ (Fin 2 → ℚ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine ⟨(comul_mul_iff _).2 ?_, (symmetric_iff _).2 fun a b => by rw [_root_.mul_comm]⟩
  change LinearMap.mul' ℚ (Fin 2 → ℚ) (copairingComul ℚ _ _ _ 1) = _
  rw [mul'_copairingComul_one]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The matrices with the trace are not Δ-separable: `μ (Δ 1) = 2`. -/
theorem matrices_not_comul_mul :
    ¬ @ComonObj.comul _ _ _ _ FGModuleCat.matrixFrobenius.toComonObj ≫
      @MonObj.mul _ _ _ _ FGModuleCat.matrixFrobenius.toMonObj = 𝟙 _ := by
  let _ := matrixCoalgebra ℚ (Fin 2)
  have : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  intro h
  have h1 := (comul_mul_iff _).1 h
  rw [mul'_comul_one_matrix, Fintype.card_fin] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2

/-- The diagonal matrix `(1/2, -1)`, whose inverse has trace one. -/
noncomputable def diagUnit : (Matrix (Fin 2) (Fin 2) ℚ)ˣ where
  val := !![1 / 2, 0; 0, -1]
  inv := !![2, 0; 0, -1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrices with the trace twisted by `diagUnit`. -/
noncomputable abbrev twistedMatrices :
    FrobeniusObj (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  letI := twistedMatrixCoalgebra ℚ (Fin 2) diagUnit
  haveI : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  FGModuleCat.frobeniusObj ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- The twisted matrices are Δ-separable. -/
theorem twistedMatrices_comul_mul :
    @ComonObj.comul _ _ _ _ twistedMatrices.toComonObj ≫
      @MonObj.mul _ _ _ _ twistedMatrices.toMonObj = 𝟙 _ := by
  let _ := twistedMatrixCoalgebra ℚ (Fin 2) diagUnit
  have : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine (comul_mul_iff _).2 ?_
  change LinearMap.mul' ℚ (Matrix (Fin 2) (Fin 2) ℚ) (copairingComul ℚ _ _ _ 1) = _
  rw [mul'_copairingComul_one, Fintype.sum_prod_type]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnit, Fin.sum_univ_two] <;> norm_num

/-- The twisted matrices are not symmetric. -/
theorem twistedMatrices_not_symmetric :
    ¬ @IsSymmetricAlgebra _ _ _ _ (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      twistedMatrices.toMonObj _ (Iso.refl _)
      (@ComonObj.counit _ _ _ _ twistedMatrices.toComonObj) := by
  let _ := twistedMatrixCoalgebra ℚ (Fin 2) diagUnit
  have : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  intro h
  have h1 := (symmetric_iff _).1 h (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  change Matrix.trace ((Matrix.single 0 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) *
      !![1 / 2, 0; 0, -1]) = Matrix.trace ((Matrix.single 1 0 1 * Matrix.single 0 1 1 :
        Matrix (Fin 2) (Fin 2) ℚ) * !![1 / 2, 0; 0, -1]) at h1
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] at h1
  norm_num at h1

end TensorCat.SymmetricFrobeniusModels
