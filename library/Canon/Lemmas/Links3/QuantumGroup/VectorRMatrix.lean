/-
Jimbo's R-matrix and the coaction of `O_q(SL_n)`.
-/
import Canon.Comodule.Monoidal
import Canon.QuantumGroup.JimboRMatrix
import Canon.QuantumGroup.OqSL.VectorComodule
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Jimbo's R-matrix is a map of comodules

On `V ⊗ V`, for the vector comodule `V` of `O_q(SL_n)`, Jimbo's R-matrix commutes with the
coaction, and on `V ⊗ (V ⊗ V)` it satisfies the braid relation.

* `Published3.VectorRMatrix.coact_jimboRMatrix`: the R-matrix commutes with the coaction.
* `Published3.VectorRMatrix.quadratic`: its quadratic relation.
* `Published3.VectorRMatrix.braid`: its braid relation.
-/

namespace Published3.VectorRMatrix

universe u

open scoped TensorProduct

open QuantumGroup

section Ring

variable {k : Type u} [CommRing k] (q : kˣ) {n : ℕ}

/-- The coefficient of `e_a ⊗ e_b` in the value of the R-matrix on `e_a ⊗ e_b`. -/
def diagCoeff (a b : Fin n) : k :=
  if a = b then q else if b < a then q - ((q⁻¹ : kˣ) : k) else 0

/-- The coefficient of `e_b ⊗ e_a` in the value of the R-matrix on `e_a ⊗ e_b`, `a ≠ b`. -/
def flipCoeff (k : Type u) [CommRing k] (a b : Fin n) : k := if a = b then 0 else 1

/-- The R-matrix on two standard basis vectors. -/
theorem jimboRMatrix_single (a b : Fin n) :
    jimboRMatrix q n (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) =
      diagCoeff q a b • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) +
        flipCoeff k a b • (Pi.single b 1 ⊗ₜ[k] Pi.single a 1) := by
  have h := Module.Basis.tensorProduct_apply (Pi.basisFun k (Fin n)) (Pi.basisFun k (Fin n)) a b
  simp only [Pi.basisFun_apply] at h
  rw [← h, jimboRMatrix, Module.Basis.constr_basis]
  rcases lt_trichotomy a b with h' | h' | h'
  · simp [diagCoeff, flipCoeff, h'.ne, not_lt.2 h'.le]
  · simp [diagCoeff, flipCoeff, h']
  · simp [diagCoeff, flipCoeff, h'.ne', h', add_comm]

/-- Two endomorphisms of `k^n ⊗ (k^n ⊗ k^n)` agree if they agree on the standard basis. -/
theorem ext_three {M : Type*} [AddCommGroup M] [Module k M]
    {f g : (Fin n → k) ⊗[k] ((Fin n → k) ⊗[k] (Fin n → k)) →ₗ[k] M}
    (h : ∀ a b c, f (Pi.single a 1 ⊗ₜ[k] (Pi.single b 1 ⊗ₜ[k] Pi.single c 1)) =
      g (Pi.single a 1 ⊗ₜ[k] (Pi.single b 1 ⊗ₜ[k] Pi.single c 1))) : f = g :=
  ((Pi.basisFun k (Fin n)).tensorProduct
    ((Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n)))).ext fun p => by
    rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply']
    simpa using h p.1 p.2.1 p.2.2

/-- Two endomorphisms of `k^n ⊗ k^n` agree if they agree on the standard basis. -/
theorem ext_two {M : Type*} [AddCommGroup M] [Module k M]
    {f g : (Fin n → k) ⊗[k] (Fin n → k) →ₗ[k] M}
    (h : ∀ a b, f (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) = g (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)) :
    f = g :=
  ((Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))).ext fun p => by
    rw [Module.Basis.tensorProduct_apply']
    simpa using h p.1 p.2

/-- The quadratic relation of Jimbo's R-matrix: its eigenvalues are `q` and `-q⁻¹`. -/
theorem quadratic : jimboRMatrix q n * jimboRMatrix q n =
    ((q : k) - ((q⁻¹ : kˣ) : k)) • jimboRMatrix q n + 1 := by
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  refine ext_two fun a b => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    jimboRMatrix_single, map_add, map_smul]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [diagCoeff, flipCoeff, h.ne, h.ne', not_lt.2 h.le, h]
  · simp [diagCoeff, flipCoeff]
    match_scalars
    linear_combination hq
  · simp [diagCoeff, flipCoeff, h.ne, h.ne', not_lt.2 h.le, h]

/-- The R-matrix on the first two of three factors. -/
noncomputable def first (R : Module.End k ((Fin n → k) ⊗[k] (Fin n → k))) :
    Module.End k ((Fin n → k) ⊗[k] ((Fin n → k) ⊗[k] (Fin n → k))) :=
  (TensorProduct.assoc k _ _ _).conj (R.rTensor (Fin n → k))

theorem first_smul (c : k) (R : Module.End k ((Fin n → k) ⊗[k] (Fin n → k))) :
    first (c • R) = c • first R := by
  rw [first, LinearMap.rTensor_smul, map_smul, first]

/-- The braid relation of Jimbo's R-matrix. -/
theorem braid : first (jimboRMatrix q n) * (jimboRMatrix q n).lTensor _ * first (jimboRMatrix q n) =
    (jimboRMatrix q n).lTensor _ * first (jimboRMatrix q n) * (jimboRMatrix q n).lTensor _ := by
  have h₁ : ∀ a b c : Fin n, first (jimboRMatrix q n)
      (Pi.single a 1 ⊗ₜ[k] (Pi.single b 1 ⊗ₜ[k] Pi.single c 1)) =
      diagCoeff q a b • (Pi.single a 1 ⊗ₜ[k] (Pi.single b 1 ⊗ₜ[k] Pi.single c 1)) +
        flipCoeff k a b • (Pi.single b 1 ⊗ₜ[k] (Pi.single a 1 ⊗ₜ[k] Pi.single c 1)) := by
    intro a b c
    simp [first, LinearEquiv.conj_apply, jimboRMatrix_single, TensorProduct.add_tmul,
      ← TensorProduct.smul_tmul']
  have h₂ : ∀ a b c : Fin n, (jimboRMatrix q n).lTensor (Fin n → k)
      (Pi.single a 1 ⊗ₜ[k] (Pi.single b 1 ⊗ₜ[k] Pi.single c 1)) =
      diagCoeff q b c • (Pi.single a 1 ⊗ₜ[k] (Pi.single b 1 ⊗ₜ[k] Pi.single c 1)) +
        flipCoeff k b c • (Pi.single a 1 ⊗ₜ[k] (Pi.single c 1 ⊗ₜ[k] Pi.single b 1)) := by
    intro a b c
    simp [jimboRMatrix_single, TensorProduct.tmul_add]
  have hd : ∀ {a b : Fin n}, a < b → diagCoeff q a b = 0 ∧ diagCoeff q b a = q - ((q⁻¹ : kˣ) : k) ∧
      flipCoeff k a b = 1 ∧ flipCoeff k b a = 1 := fun h => by
    simp [diagCoeff, flipCoeff, h.ne, h.ne', not_lt.2 h.le, h]
  have he : ∀ a : Fin n, diagCoeff q a a = q ∧ flipCoeff k a a = 0 := fun a => by
    simp [diagCoeff, flipCoeff]
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  refine ext_three fun a b c => ?_
  simp only [Module.End.mul_apply, h₁, h₂, map_add, map_smul]
  rcases lt_trichotomy a b with hab | hab | hab <;>
    rcases lt_trichotomy b c with hbc | hbc | hbc <;>
      rcases lt_trichotomy a c with hac | hac | hac
  all_goals first | (exfalso; omega) | skip
  all_goals
    try subst hab
    try subst hbc
  all_goals simp [smul_smul, *]
  all_goals match_scalars
  all_goals first
    | ring1
    | linear_combination ((q : k) - ((q⁻¹ : kˣ) : k)) * hq
    | linear_combination -((q : k) - ((q⁻¹ : kˣ) : k)) * hq

end Ring

section Comodule

variable {k : Type u} [Field k] (q : kˣ) {n : ℕ}

/-- The coefficients of the R-matrix and the generators of `O_q(SL_n)` exchange. -/
theorem coeff_exchange (i j a b : Fin n) :
    diagCoeff q i a • (OqSL.x i j * OqSL.x a b : (OqSL k q n).1) +
        flipCoeff k a i • (OqSL.x a j * OqSL.x i b) =
      diagCoeff q j b • (OqSL.x i j * OqSL.x a b) +
        flipCoeff k j b • (OqSL.x i b * OqSL.x a j) := by
  have hx := OqSL.isQMatrix_x (R := k) (q := q) (n := n)
  rcases lt_trichotomy i a with hia | rfl | hia <;> rcases lt_trichotomy j b with hjb | rfl | hjb
  · simp [diagCoeff, flipCoeff, hia.ne, hia.ne', hjb.ne, hia.not_gt, hjb.not_gt, hx.anti hia hjb]
  · simp [diagCoeff, flipCoeff, hia.ne, hia.ne', hia.not_gt, hx.col hia j]
  · simp [diagCoeff, flipCoeff, hia.ne, hia.ne', hjb.ne', hia.not_gt, hjb, hx.diag hia hjb]
    module
  · simp [diagCoeff, flipCoeff, hjb.ne, hjb.not_gt, hx.row i hjb]
  · simp [diagCoeff, flipCoeff]
  · simp [diagCoeff, flipCoeff, hjb.ne', hjb, hx.row i hjb, smul_smul, sub_mul, sub_smul]
  · simp [diagCoeff, flipCoeff, hia.ne, hia.ne', hjb.ne, hia, hjb.not_gt, hx.diag hia hjb,
      hx.anti hia hjb]
    module
  · simp [diagCoeff, flipCoeff, hia.ne, hia.ne', hia, hx.col hia j, smul_smul, sub_mul, sub_smul]
  · simp [diagCoeff, flipCoeff, hia.ne, hia.ne', hjb.ne', hia, hjb, hx.anti hia hjb]

/-- The coaction on the square of the vector comodule. -/
theorem coact_single (j b : Fin n) :
    (FDComod.tensorObj (OqSL.vectorComodule q n) (OqSL.vectorComodule q n)).coact
        (Pi.single j (1 : k) ⊗ₜ[k] Pi.single b (1 : k)) =
      ∑ i, ∑ a, (Pi.single i (1 : k) ⊗ₜ[k] Pi.single a (1 : k)) ⊗ₜ[k]
        (OqSL.x i j * OqSL.x a b : (OqSL k q n).1) := by
  rw [FDComod.tensorObj_coact, FDComod.tensorCoact_tmul]
  simp only [OqSL.vectorCoact_single, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, map_sum, FDComod.mulTensor_tmul]
  exact Finset.sum_comm

/-- Jimbo's R-matrix commutes with the coaction of `O_q(SL_n)` on `V ⊗ V`. -/
theorem coact_jimboRMatrix :
    (FDComod.tensorObj (OqSL.vectorComodule q n) (OqSL.vectorComodule q n)).coact ∘ₗ
        jimboRMatrix q n =
      (jimboRMatrix q n).rTensor (OqSL k q n).1 ∘ₗ
        (FDComod.tensorObj (OqSL.vectorComodule q n) (OqSL.vectorComodule q n)).coact := by
  refine ((Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))).ext fun p => ?_
  obtain ⟨j, b⟩ := p
  rw [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, Pi.basisFun_apply]
  change (FDComod.tensorObj (OqSL.vectorComodule q n) (OqSL.vectorComodule q n)).coact
      (jimboRMatrix q n (Pi.single j (1 : k) ⊗ₜ[k] Pi.single b (1 : k))) =
    (jimboRMatrix q n).rTensor (OqSL k q n).1
      ((FDComod.tensorObj (OqSL.vectorComodule q n) (OqSL.vectorComodule q n)).coact
        (Pi.single j (1 : k) ⊗ₜ[k] Pi.single b (1 : k)))
  rw [jimboRMatrix_single, map_add, map_smul, map_smul, coact_single, coact_single]
  simp only [map_sum, LinearMap.rTensor_tmul, jimboRMatrix_single, TensorProduct.add_tmul,
    Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm (f := fun i a => (flipCoeff k i a • _) ⊗ₜ[k] _)]
  have hs : ∀ (c : k) (v : (Fin n → k) ⊗[k] (Fin n → k)) (z : (OqSL k q n).1),
      (c • v) ⊗ₜ[k] z = v ⊗ₜ[k] (c • z) := TensorProduct.smul_tmul
  simp only [hs]
  simp only [← Finset.sum_add_distrib, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_add,
    coeff_exchange]

end Comodule

end Published3.VectorRMatrix
