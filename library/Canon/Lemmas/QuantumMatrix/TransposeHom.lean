/-
The transpose automorphism of the quantized coordinate ring of `SL_n` and its skew antipode.
-/
import Canon.QuantumGroup.OqSL
import Canon.Lemmas.QuantumMatrix.Transpose
import Canon.Lemmas.Comodule.Dual

/-!
# The transpose of `O_q(SL_n)` and the skew antipode

* `QuantumGroup.OqSL.transposeHom`: the algebra automorphism `τ` of `O_q(SL_n)` with
  `τ (x i j) = x j i`. It is an involution, it reverses the comultiplication and it preserves
  the counit.
* `QuantumGroup.OqSL.skewAntipode`: the linear map `τ ∘ S ∘ τ`, where `S` is the antipode.
* `QuantumGroup.OqSL.isCoopAntipode_skewAntipode`: it is a skew antipode, that is
  `∑ σ a₂ * a₁ = ε a = ∑ a₂ * σ a₁`; so it is the inverse of the antipode.
-/

open scoped TensorProduct

open CategoryTheory

universe u

namespace QuantumGroup

namespace OqSL

section Ring

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The transposed matrix of generators of `O_q(SL_n)` satisfies the defining relations. -/
theorem rel_x_transpose ⦃a b : (OqSL R q n).1⦄
    (h : Rel q (fun i j : Fin n => (x j i : (OqSL R q n).1)) a b) : a = b :=
  rel_iff.2 ⟨isQMatrix_x.transpose, (qdet_transpose isQMatrix_x).trans qdet_x⟩ h

/-- The transpose of `O_q(SL_n)`: the algebra endomorphism `τ` with `τ (x i j) = x j i`. -/
noncomputable def transposeHom : (OqSL R q n).1 →ₐ[R] (OqSL R q n).1 :=
  lift (fun i j => x j i) rel_x_transpose

/-- The transpose on the generators. -/
@[simp]
theorem transposeHom_x (i j : Fin n) :
    transposeHom (x i j : (OqSL R q n).1) = x j i :=
  lift_x _ _ i j

/-- The transpose is an involution. -/
theorem transposeHom_comp_transposeHom :
    (transposeHom : (OqSL R q n).1 →ₐ[R] (OqSL R q n).1).comp transposeHom =
      AlgHom.id R (OqSL R q n).1 := by
  apply hom_ext
  intro i j
  simp

/-- The transpose is an involution. -/
@[simp]
theorem transposeHom_transposeHom (a : (OqSL R q n).1) :
    transposeHom (transposeHom a) = a :=
  AlgHom.congr_fun transposeHom_comp_transposeHom a

/-- The transpose preserves the counit. -/
theorem counit_transposeHom (a : (OqSL R q n).1) :
    Coalgebra.counit (R := R) (transposeHom a) = Coalgebra.counit (R := R) a := by
  have h : (Bialgebra.counitAlgHom R (OqSL R q n).1).comp transposeHom =
      Bialgebra.counitAlgHom R (OqSL R q n).1 := by
    apply hom_ext
    intro i j
    simp only [AlgHom.comp_apply, transposeHom_x, Bialgebra.counitAlgHom_apply,
      coalgebra_counit_x]
    exact if_congr eq_comm rfl rfl
  exact AlgHom.congr_fun h a

/-- The transpose reverses the comultiplication: `Δ (τ a) = ∑ τ a₂ ⊗ τ a₁`. -/
theorem comul_transposeHom (a : (OqSL R q n).1) :
    Coalgebra.comul (R := R) (transposeHom a) =
      TensorProduct.map transposeHom.toLinearMap transposeHom.toLinearMap
        (TensorProduct.comm R (OqSL R q n).1 (OqSL R q n).1 (Coalgebra.comul (R := R) a)) := by
  have h : (Bialgebra.comulAlgHom R (OqSL R q n).1).comp transposeHom =
      (Algebra.TensorProduct.map transposeHom transposeHom).comp
        ((Algebra.TensorProduct.comm R (OqSL R q n).1 (OqSL R q n).1).toAlgHom.comp
          (Bialgebra.comulAlgHom R (OqSL R q n).1)) := by
    apply hom_ext
    intro i j
    have hc : ∀ a b : (OqSL R q n).1,
        (Algebra.TensorProduct.comm R (OqSL R q n).1 (OqSL R q n).1).toAlgHom (a ⊗ₜ[R] b) =
          b ⊗ₜ[R] a := fun a b => rfl
    simp only [AlgHom.comp_apply, transposeHom_x, Bialgebra.comulAlgHom_apply, coalgebra_comul_x,
      map_sum, hc, Algebra.TensorProduct.map_tmul]
  have h2 := AlgHom.congr_fun h a
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply] at h2
  rw [h2]
  generalize Coalgebra.comul (R := R) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rfl
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add] at h₁ h₂ ⊢
    rw [h₁, h₂]

/-- The skew antipode of `O_q(SL_n)`: the antipode conjugated by the transpose. It is the
inverse of the antipode. -/
noncomputable def skewAntipode : (OqSL R q n).1 →ₗ[R] (OqSL R q n).1 :=
  transposeHom.toLinearMap ∘ₗ HopfAlgebra.antipode R ∘ₗ transposeHom.toLinearMap

/-- The skew antipode is the antipode conjugated by the transpose. -/
theorem skewAntipode_apply (a : (OqSL R q n).1) :
    skewAntipode a = transposeHom (HopfAlgebra.antipode R (transposeHom a)) := rfl

end Ring

section Field

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- The skew antipode of `O_q(SL_n)` reverses the comultiplication, preserves the counit and
satisfies `∑ σ a₂ * a₁ = ε a = ∑ a₂ * σ a₁`. -/
theorem isCoopAntipode_skewAntipode :
    FDComod.IsCoopAntipode (skewAntipode : (OqSL k q n).1 →ₗ[k] (OqSL k q n).1) where
  comul_apply a := by
    rw [skewAntipode_apply, comul_transposeHom, Hopf.comul_antipode, comul_transposeHom]
    generalize Coalgebra.comul (R := k) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [skewAntipode_apply]
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
  counit_apply a := by
    rw [skewAntipode_apply, counit_transposeHom, HopfAlgebra.counit_antipode, counit_transposeHom]
  mul_left a := by
    have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) (transposeHom a)
    rw [comul_transposeHom, counit_transposeHom] at h
    have h2 := congrArg (transposeHom : (OqSL k q n).1 →ₐ[k] (OqSL k q n).1) h
    rw [AlgHom.commutes] at h2
    rw [← h2]
    generalize Coalgebra.comul (R := k) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [skewAntipode_apply]
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
  mul_right a := by
    have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) (transposeHom a)
    rw [comul_transposeHom, counit_transposeHom] at h
    have h2 := congrArg (transposeHom : (OqSL k q n).1 →ₐ[k] (OqSL k q n).1) h
    rw [AlgHom.commutes] at h2
    rw [← h2]
    generalize Coalgebra.comul (R := k) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [skewAntipode_apply]
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]

end Field

end OqSL

end QuantumGroup
