/-
The pairs of factors of a triple tensor product.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModuleTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RepPairMap
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The pairs of factors of a triple tensor product

The pairs of any two of three modules act on `(U ⊗ V) ⊗ W`.  So does the pair of a Drinfeld tensor
product of two neighbours with the remaining module, in which the tensor product acts by
`tensorHom` of the actions of its factors.

## Main results

* `QuantumGroup.GTL.xiSeq_leftPair`
* `QuantumGroup.GTL.rightPair_rep_false`
-/

noncomputable section

open CategoryTheory
open scoped Matrix.Norms.Operator ModuleCat TensorProduct

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} (U V W : ModuleCat.{v} (Yangian C ħ))
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- Three modules have bounds of one order inside the poles of their `ξ_i(u)`. -/
theorem exists_isPoleBound_triple [Fintype I] (hħ : ħ ≠ 0) :
    ∃ (P Q S : I → Finset ℂ) (K : ℕ),
      IsPoleBound (Algebra.lsmul ℂ ℂ U : Yangian C ħ →ₐ[ℂ] _) P K ∧
      IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) Q K ∧
      IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) S K ∧
      (∀ i, (P i : Set ℂ) ⊆ xiPoles C ħ U i) ∧ (∀ i, (Q i : Set ℂ) ⊆ xiPoles C ħ V i) ∧
        ∀ i, (S i : Set ℂ) ⊆ xiPoles C ħ W i := by
  obtain ⟨P, Q, K, hU, hV, hP, hQ⟩ := exists_isPoleBound_pair hħ U V
  obtain ⟨S, L, hW, hS⟩ := exists_isPoleBound_xiPoles (C := C) (ħ := ħ) hħ W
  exact ⟨P, Q, S, max K L, fun s i => (hU s i).mono subset_rfl (le_max_left _ _),
    fun s i => (hV s i).mono subset_rfl (le_max_left _ _),
    fun s i => (hW s i).mono subset_rfl (le_max_right _ _), hP, hQ, hS⟩

/-- The matrices of the operators on `(U ⊗ V) ⊗ W`. -/
abbrev TripleMatrix : Type :=
  Matrix (Fin (Module.finrank ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W)))
    (Fin (Module.finrank ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W))) ℂ

/-- The pair of the first two factors, on the triple product. -/
def pair₁₂ : RepPair C ħ (TripleMatrix U V W) :=
  (RepPair.ofModules C ħ U V).map ((tensorMatrix (U ⊗[ℂ] V) W).toAlgHom.comp
    ((Module.End.rTensorAlgHom ℂ (U ⊗[ℂ] V) W).comp (tensorMatrix U V).symm.toAlgHom))

/-- The pair of the outer factors, on the triple product. -/
def pair₁₃ : RepPair C ħ (TripleMatrix U V W) :=
  (RepPair.ofModules C ħ U W).map ((tensorMatrix (U ⊗[ℂ] V) W).toAlgHom.comp
    ((((TensorProduct.rightComm ℂ U W V)).conjAlgEquiv ℂ).toAlgHom.comp
      ((Module.End.rTensorAlgHom ℂ (U ⊗[ℂ] W) V).comp (tensorMatrix U W).symm.toAlgHom)))

/-- The pair of the last two factors, on the triple product. -/
def pair₂₃ : RepPair C ħ (TripleMatrix U V W) :=
  (RepPair.ofModules C ħ V W).map ((tensorMatrix (U ⊗[ℂ] V) W).toAlgHom.comp
    (((TensorProduct.assoc ℂ U V W).symm.conjAlgEquiv ℂ).toAlgHom.comp
      ((Module.End.lTensorAlgHom ℂ (V ⊗[ℂ] W) U).comp (tensorMatrix V W).symm.toAlgHom)))

/-- The first factor acts alike in both of its pairs. -/
theorem pair₁₂_rep_true : (pair₁₂ U V W).rep true = (pair₁₃ U V W).rep true :=
  AlgHom.ext fun _ => (tensorMatrix (U ⊗[ℂ] V) W).symm.injective
    (TensorProduct.ext_threefold fun _ _ _ => by
      simp [pair₁₂, pair₁₃, RepPair.map, RepPair.ofModules, TensorProduct.liftAux_tmul])

/-- The second factor acts alike in both of its pairs. -/
theorem pair₁₂_rep_false : (pair₁₂ U V W).rep false = (pair₂₃ U V W).rep true :=
  AlgHom.ext fun _ => (tensorMatrix (U ⊗[ℂ] V) W).symm.injective
    (TensorProduct.ext_threefold fun _ _ _ => by
      simp [pair₁₂, pair₂₃, RepPair.map, RepPair.ofModules, TensorProduct.liftAux_tmul])

/-- The third factor acts alike in both of its pairs. -/
theorem pair₁₃_rep_false : (pair₁₃ U V W).rep false = (pair₂₃ U V W).rep false :=
  AlgHom.ext fun _ => (tensorMatrix (U ⊗[ℂ] V) W).symm.injective
    (TensorProduct.ext_threefold fun _ _ _ => by
      simp [pair₁₃, pair₂₃, RepPair.map, RepPair.ofModules, TensorProduct.liftAux_tmul])

variable {U V W} {A B : ModuleCat.{v} (Yangian C ħ)} [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

variable (W) in
/-- The operators of `A ⊗ W` as those of the triple product, for `A ≃ U ⊗ V`. -/
def leftEquiv (t₁ : U ⊗[ℂ] V ≃ₗ[ℂ] A) :
    Matrix (Fin (Module.finrank ℂ (A ⊗[ℂ] W))) (Fin (Module.finrank ℂ (A ⊗[ℂ] W))) ℂ ≃ₐ[ℂ]
      TripleMatrix U V W :=
  (tensorMatrix A W).symm.trans
    (((TensorProduct.congr t₁ (LinearEquiv.refl ℂ W)).symm.conjAlgEquiv ℂ).trans
      (tensorMatrix (U ⊗[ℂ] V) W))

variable (U) in
/-- The operators of `U ⊗ B` as those of the triple product, for `B ≃ V ⊗ W`. -/
def rightEquiv (t₂ : V ⊗[ℂ] W ≃ₗ[ℂ] B) :
    Matrix (Fin (Module.finrank ℂ (U ⊗[ℂ] B))) (Fin (Module.finrank ℂ (U ⊗[ℂ] B))) ℂ ≃ₐ[ℂ]
      TripleMatrix U V W :=
  (tensorMatrix U B).symm.trans
    ((((TensorProduct.assoc ℂ U V W).trans
      (TensorProduct.congr (LinearEquiv.refl ℂ U) t₂)).symm.conjAlgEquiv ℂ).trans
        (tensorMatrix (U ⊗[ℂ] V) W))

variable (W) in
/-- The pair of `A` and `W`, on the triple product. -/
def leftPair (t₁ : U ⊗[ℂ] V ≃ₗ[ℂ] A) : RepPair C ħ (TripleMatrix U V W) :=
  (RepPair.ofModules C ħ A W).map (leftEquiv W t₁).toAlgHom

variable (U) in
/-- The pair of `U` and `B`, on the triple product. -/
def rightPair (t₂ : V ⊗[ℂ] W ≃ₗ[ℂ] B) : RepPair C ħ (TripleMatrix U V W) :=
  (RepPair.ofModules C ħ U B).map (rightEquiv U t₂).toAlgHom

/-- The third factor acts alike next to `A`. -/
theorem leftPair_rep_false (t₁ : U ⊗[ℂ] V ≃ₗ[ℂ] A) :
    (leftPair W t₁).rep false = (pair₁₃ U V W).rep false :=
  AlgHom.ext fun _ => (tensorMatrix (U ⊗[ℂ] V) W).symm.injective
    (TensorProduct.ext_threefold fun _ _ _ => by
      simp [leftPair, leftEquiv, pair₁₃, RepPair.map, RepPair.ofModules, TensorProduct.liftAux_tmul,
        LinearEquiv.conjAlgEquiv_apply])

/-- The first factor acts alike next to `B`. -/
theorem rightPair_rep_true (t₂ : V ⊗[ℂ] W ≃ₗ[ℂ] B) :
    (rightPair U t₂).rep true = (pair₁₂ U V W).rep true :=
  AlgHom.ext fun _ => (tensorMatrix (U ⊗[ℂ] V) W).symm.injective
    (TensorProduct.ext_threefold fun _ _ _ => by
      simp [rightPair, rightEquiv, pair₁₂, RepPair.map, RepPair.ofModules,
        TensorProduct.liftAux_tmul, LinearEquiv.conjAlgEquiv_apply])

/-- The first two factors commute on the triple product. -/
theorem commute_pair₁₃_pair₂₃ (y z : Yangian C ħ) :
    Commute ((pair₁₃ U V W).rep true y) ((pair₂₃ U V W).rep true z) := by
  rw [← pair₁₂_rep_true, ← pair₁₂_rep_false]
  exact (pair₁₂ U V W).commute y z

/-- The last two factors commute on the triple product. -/
theorem commute_pair₁₂_pair₁₃ (y z : Yangian C ħ) :
    Commute ((pair₁₂ U V W).rep false y) ((pair₁₃ U V W).rep false z) := by
  rw [pair₁₂_rep_false, pair₁₃_rep_false]
  exact (pair₂₃ U V W).commute y z

variable {P Q : I → Finset ℂ} {K : ℕ} {s : ℂ}

/-- **The series of `A = U ⊗_s V` on the triple product.** -/
theorem xiSeq_leftPair (hħ : ħ ≠ 0)
    (hU : IsPoleBound (Algebra.lsmul ℂ ℂ U : Yangian C ħ →ₐ[ℂ] _) P K)
    (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) Q K)
    (hs : IsGenericShift P Q s) {t₁ : U ⊗[ℂ] V ≃ₗ[ℂ] A} (ht : IsDrinfeldTensor C ħ s t₁) (i : I) :
    xiSeq ((leftPair W t₁).rep true) i =
      tensorXi ħ (shiftedSeq (xiSeq ((pair₁₃ U V W).rep true) i) s)
        (xiSeq ((pair₂₃ U V W).rep true) i) := by
  set ψ : Module.End ℂ (U ⊗[ℂ] V) →ₐ[ℂ] TripleMatrix U V W :=
    (tensorMatrix (U ⊗[ℂ] V) W).toAlgHom.comp (Module.End.rTensorAlgHom ℂ (U ⊗[ℂ] V) W)
  set φ : Module.End ℂ A →ₐ[ℂ] TripleMatrix U V W :=
    (leftEquiv W t₁).toAlgHom.comp
      ((tensorMatrix A W).toAlgHom.comp (Module.End.rTensorAlgHom ℂ A W))
  have hφ : ∀ x, φ (t₁.conjAlgEquiv ℂ x) = ψ x := fun x =>
    (tensorMatrix (U ⊗[ℂ] V) W).symm.injective (TensorProduct.ext' fun y w => by
      simp [φ, ψ, leftEquiv, LinearEquiv.conjAlgEquiv_apply, TensorProduct.liftAux_tmul])
  have e := comp_lsmul_of_isDrinfeldTensor hħ hU hV hs ht ψ φ hφ
  have e₁ : ψ.comp (leftAction C ħ U V) = (pair₁₂ U V W).rep true :=
    AlgHom.ext fun y => by simp [ψ, pair₁₂, RepPair.map, RepPair.ofModules, leftAction]
  have e₂ : ψ.comp (rightAction C ħ U V) = (pair₁₂ U V W).rep false :=
    AlgHom.ext fun y => by simp [ψ, pair₁₂, RepPair.map, RepPair.ofModules, rightAction]
  rw [show (leftPair W t₁).rep true = φ.comp (Algebra.lsmul ℂ ℂ A) from rfl, e, tensorHom_xi, e₁,
    e₂, pair₁₂_rep_true, pair₁₂_rep_false]

/-- **`B = V ⊗_s W` on the triple product.** -/
theorem rightPair_rep_false (hħ : ħ ≠ 0)
    (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K)
    (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K)
    (hs : IsGenericShift P Q s) {t₂ : V ⊗[ℂ] W ≃ₗ[ℂ] B} (ht : IsDrinfeldTensor C ħ s t₂)
    (h₂ : IsPoleBound ((pair₁₂ U V W).rep false) P K)
    (h₃ : IsPoleBound ((pair₁₃ U V W).rep false) Q K) :
    (rightPair U t₂).rep false = tensorHom hħ h₂ h₃ commute_pair₁₂_pair₁₃ hs := by
  set ψ : Module.End ℂ (V ⊗[ℂ] W) →ₐ[ℂ] TripleMatrix U V W :=
    (tensorMatrix (U ⊗[ℂ] V) W).toAlgHom.comp
      (((TensorProduct.assoc ℂ U V W).symm.conjAlgEquiv ℂ).toAlgHom.comp
        (Module.End.lTensorAlgHom ℂ (V ⊗[ℂ] W) U))
  set φ : Module.End ℂ B →ₐ[ℂ] TripleMatrix U V W :=
    (rightEquiv U t₂).toAlgHom.comp
      ((tensorMatrix U B).toAlgHom.comp (Module.End.lTensorAlgHom ℂ B U))
  have hφ : ∀ x, φ (t₂.conjAlgEquiv ℂ x) = ψ x := fun x =>
    (tensorMatrix (U ⊗[ℂ] V) W).symm.injective (TensorProduct.ext_threefold fun u v w => by
      simp [φ, ψ, rightEquiv, LinearEquiv.conjAlgEquiv_apply, TensorProduct.liftAux_tmul])
  have e := comp_lsmul_of_isDrinfeldTensor hħ hV hW hs ht ψ φ hφ
  have e₁ : ψ.comp (leftAction C ħ V W) = (pair₁₂ U V W).rep false := by
    rw [pair₁₂_rep_false]
    exact AlgHom.ext fun y => by simp [ψ, pair₂₃, RepPair.map, RepPair.ofModules, leftAction]
  have e₂ : ψ.comp (rightAction C ħ V W) = (pair₁₃ U V W).rep false := by
    rw [pair₁₃_rep_false]
    exact AlgHom.ext fun y => by simp [ψ, pair₂₃, RepPair.map, RepPair.ofModules, rightAction]
  exact (show (rightPair U t₂).rep false = φ.comp (Algebra.lsmul ℂ ℂ B) from rfl).trans
    (e.trans (tensorHom_congr hħ e₁ e₂ _ _ _ _ h₂ h₃ commute_pair₁₂_pair₁₃ hs))

end QuantumGroup.GTL

end
