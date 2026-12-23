/-
Contractions of the R-matrix of the h-adic quantum group of rank one in the vector representation.
-/
import Canon.QuantumGroup.UhUniversalRMatrix
import Canon.QuantumGroup.UhHopf
import Canon.Hadic.Core
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues

/-!
# Contractions of `R = D Θ⁻¹` in the vector representation of rank one

Let `ρ` be a representation of `QuantumGroup.UhB k C t` on `k⟦X⟧²` in which `E`, `F`, `H` act by
the standard matrices of `𝔰𝔩₂`.  A contraction of a two-tensor `z = ∑ a ⊗ b` of the completed
tensor square is an element `∑ φ(a, b)` of the algebra, for a bilinear map `φ`: the Drinfeld
element `∑ S(b) a`, the ribbon element `∑ S(a) g b` and its inverse `∑ b g a` are of this form.
This file computes the images under `ρ` of the contractions of the element `R = D Θ⁻¹` of the
one-letter word, in rank one.

## Main results

* `QuantumGroup.UhB.map_completionLinearLift_lift`: the image of a contraction is the
  contraction of the image in the tensor square of the matrix algebra.
* `QuantumGroup.UhB.map_antipode_of_vector`: in the vector representation the antipode is
  `M ↦ J Mᵀ J⁻¹` with `J = !![0, 1; -v, 0]`, the map `QuantumGroup.UhB.vectorAntipode`.
* `QuantumGroup.UhB.symm_tensorRep_rMatrixOp_singleton`: the image of `R` is
  `u • (e₁₁ ⊗ e₁₁ + e₂₂ ⊗ e₂₂) + u⁻¹ • (e₁₁ ⊗ e₂₂ + e₂₂ ⊗ e₁₁) + (v - v⁻¹) u⁻¹ • e₂₁ ⊗ e₁₂`, with
  `u² = v`.
* `QuantumGroup.UhB.map_ribbonElement_rMatrixOp_singleton`,
  `QuantumGroup.UhB.map_ribbonInverse_rMatrixOp_singleton`,
  `QuantumGroup.UhB.map_drinfeldElement_rMatrixOp_singleton`: the images of `∑ S(a) g b`,
  `∑ b g a` and `∑ S(b) a`.
* `QuantumGroup.UhB.q_pow_val_ne_one`: no positive power of `e^{t h}` is `1` when `t` has a
  nonzero constant coefficient.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries TensorProduct Kronecker

section General

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The image of a contraction `∑ φ(a, b)` of a two-tensor `z = ∑ a ⊗ b` under a representation
`ρ` on `k⟦X⟧²`: if `φ` acts on matrices by the bilinear map `L`, it is the contraction by `L` of
the image of `z` in the tensor square of the matrix algebra. -/
theorem map_completionLinearLift_lift (ρ : A →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (φ : A →ₗ[k⟦X⟧] A →ₗ[k⟦X⟧] A)
    (L : Matrix (Fin 2) (Fin 2) k⟦X⟧ →ₗ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧ →ₗ[k⟦X⟧]
      Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (h : ∀ a b, ρ (φ a b) = L (ρ a) (ρ b)) (z : Hadic.completedTensor k A A) :
    ρ (Hadic.completionLinearLift k (TensorProduct.lift φ) z) =
      TensorProduct.lift L ((Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2) k⟦X⟧).symm
        (Hadic.tensorRep k ρ ρ z)) := by
  have e : ρ.toLinearMap ∘ₗ Hadic.completionLinearLift k (TensorProduct.lift φ) =
      TensorProduct.lift L ∘ₗ (Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2) k⟦X⟧).symm.toLinearMap ∘ₗ
        (Hadic.tensorRep k ρ ρ).toLinearMap :=
    Hadic.completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        AlgEquiv.toLinearMap_apply]
      rw [Hadic.completionLinearLift_lift_tmul, Hadic.tensorRep_tmul, h]
      have : (Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2) k⟦X⟧).symm (ρ a ⊗ₖ ρ b) = ρ a ⊗ₜ ρ b := by
        rw [AlgEquiv.symm_apply_eq]
        simp
      rw [this, TensorProduct.lift.tmul]
  exact LinearMap.congr_fun e z

end General

section Antipode

variable {R : Type*} [CommRing R]

/-- The antipode of the vector representation, on matrices: `M ↦ J Mᵀ J⁻¹` for
`J = !![0, 1; -v, 0]` with the inverse `!![0, -v'; 1, 0]`, written out on the entries. -/
def vectorAntipode (v v' : R) : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun M := !![M 1 1, -(v' * M 0 1); -(v * M 1 0), M 0 0]
  map_add' M N := by
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp [mul_add, add_comm]
  map_smul' c M := by
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp [mul_left_comm]

/-- The entries of `vectorAntipode v v' M`. -/
theorem vectorAntipode_apply (v v' : R) (M : Matrix (Fin 2) (Fin 2) R) :
    vectorAntipode v v' M = !![M 1 1, -(v' * M 0 1); -(v * M 1 0), M 0 0] :=
  rfl

end Antipode

section RankOne

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- In a representation on `k⟦X⟧²` in which `E`, `F`, `H` act by the standard matrices and every
`K_i` by `diag (v, v')` with `v v' = 1`, the antipode acts by `vectorAntipode v v'`: the
transpose, conjugated by `!![0, 1; -v, 0]`. -/
theorem map_antipode_of_map_K (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ∀ i, ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ∀ i, ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ∀ i, ρ (H k C t i) = !![1, 0; 0, -1]) {v v' : k⟦X⟧} (hv : v * v' = 1)
    (hK : ∀ i, ρ (K k C t i : UhB k C t) = !![v, 0; 0, v'])
    (hK' : ∀ i, ρ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = !![v', 0; 0, v])
    (x : UhB k C t) :
    ρ (antipode k C t x) = vectorAntipode v v' (ρ x) := by
  have hv' : v' * v = 1 := by rw [mul_comm, hv]
  have hJ : (!![0, 1; -v', 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * !![0, -v; 1, 0] = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv']
  have hJ2 : (!![0, 1; -v, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * !![0, -v'; 1, 0] = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv]
  have htr : ∀ a b c d : k⟦X⟧,
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) k⟦X⟧).transpose = !![a, c; b, d] := fun a b c d => by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> rfl
  have hneg : ∀ a b c d : k⟦X⟧,
      -(!![a, b; c, d] : Matrix (Fin 2) (Fin 2) k⟦X⟧) = !![-a, -b; -c, -d] := fun a b c d => by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> rfl
  let θl : UhB k C t →ₗ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧ :=
    { toFun := fun x => !![0, -v; 1, 0] * (ρ (antipode k C t x)).transpose * !![0, 1; -v', 0]
      map_add' := fun x y => by
        rw [map_add, map_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by
        rw [map_smul, map_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
          RingHom.id_apply] }
  let θ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧ :=
    AlgHom.ofLinearMap θl
      (by
        change !![0, -v; 1, 0] * (ρ (antipode k C t 1)).transpose * !![0, 1; -v', 0] = 1
        rw [antipode_one, map_one, Matrix.transpose_one, Matrix.mul_one]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv])
      (fun x y => by
        change !![0, -v; 1, 0] * (ρ (antipode k C t (x * y))).transpose * !![0, 1; -v', 0] =
          !![0, -v; 1, 0] * (ρ (antipode k C t x)).transpose * !![0, 1; -v', 0] *
            (!![0, -v; 1, 0] * (ρ (antipode k C t y)).transpose * !![0, 1; -v', 0])
        rw [antipode_mul, map_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc !![0, 1; -v', 0] !![0, -v; 1, 0], hJ, Matrix.one_mul])
  have hθ : θ = ρ := by
    refine hom_ext (fun j => ?_) (fun j => ?_) fun j => ?_
    · change !![0, -v; 1, 0] * (ρ (antipode k C t (E k C t j))).transpose *
        !![0, 1; -v', 0] = _
      rw [antipode_E, map_neg, map_mul, hE, hK', Matrix.mul_fin_two, hneg, htr,
        Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext a b : 1
      fin_cases a <;> fin_cases b <;> simp [hv]
    · change !![0, -v; 1, 0] * (ρ (antipode k C t (F k C t j))).transpose *
        !![0, 1; -v', 0] = _
      rw [antipode_F, map_neg, map_mul, hF, hK, Matrix.mul_fin_two, hneg, htr,
        Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext a b : 1
      fin_cases a <;> fin_cases b <;> simp [hv]
    · change !![0, -v; 1, 0] * (ρ (antipode k C t (H k C t j))).transpose *
        !![0, 1; -v', 0] = _
      rw [antipode_H, map_neg, hH, hneg, htr, Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext a b : 1
      fin_cases a <;> fin_cases b <;> simp [hv]
  have h1 : ρ x = !![0, -v; 1, 0] * (ρ (antipode k C t x)).transpose * !![0, 1; -v', 0] :=
    (AlgHom.congr_fun hθ x).symm
  have h2 : (ρ x).transpose =
      !![0, -v'; 1, 0] * ρ (antipode k C t x) * !![0, 1; -v, 0] := by
    rw [h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have e1 : (!![0, 1; -v', 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧).transpose = !![0, -v'; 1, 0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    have e2 : (!![0, -v; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧).transpose = !![0, 1; -v, 0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [e1, e2, Matrix.mul_assoc]
  have h3 : ρ (antipode k C t x) = !![0, 1; -v, 0] * (ρ x).transpose * !![0, -v'; 1, 0] := by
    rw [h2]
    simp only [Matrix.mul_assoc]
    rw [hJ2, Matrix.mul_one, ← Matrix.mul_assoc, hJ2, Matrix.one_mul]
  rw [h3, vectorAntipode_apply, Matrix.eta_fin_two (ρ x).transpose, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp [Matrix.transpose_apply, mul_comm]
  rw [← mul_assoc, hv', one_mul]

/-- In a representation of rank one on `k⟦X⟧²` in which `E`, `F`, `H` act by the standard
matrices, the antipode acts by `vectorAntipode v v⁻¹` at `v = q_i`: it sends `e₁₁` to `e₂₂`,
`E` to `-v⁻¹ E` and `F` to `-v F`. -/
theorem map_antipode_of_vector [Subsingleton I] (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (x : UhB k C t) :
    ρ (antipode k C t x) =
      vectorAntipode ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
        (ρ x) := by
  have hs : ∀ j : I, j = i := fun j => Subsingleton.elim _ _
  refine map_antipode_of_map_K ρ (fun j => by rw [hs j, hE]) (fun j => by rw [hs j, hF])
    (fun j => by rw [hs j, hH]) (Units.mul_inv _)
    (fun j => by rw [hs j, map_K_of_map_H k C t ρ i hH])
    (fun j => by rw [hs j, map_K_inv_of_map_H k C t ρ i hH]) x

/-- No positive power of `q = e^{t h}` is `1`, when the constant coefficient of `t` is not
zero. -/
theorem q_pow_val_ne_one (s : k⟦X⟧) (hs : constantCoeff s ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ((q k s : k⟦X⟧ˣ) : k⟦X⟧) ^ n ≠ 1 := by
  intro h
  have h1 := coeff_one_q_zpow s (n : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, h, coeff_one, if_neg one_ne_zero,
    Int.cast_natCast] at h1
  apply hs
  have h2 : algebraMap ℚ k (1 / n) * ((n : k) * constantCoeff s) = constantCoeff s := by
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ k) n, ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.2 hn), map_one, one_mul]
  rw [← h2, ← h1, mul_zero]

end RankOne

section Value

variable {I : Type*} [Fintype I] [DecidableEq I] [Subsingleton I] {k : Type*} [CommRing k]
  [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- The image of `R = D Θ⁻¹` along the one-letter word in the tensor square of the vector
representation of rank one, as a sum of five tensors of matrices:
`u • (e₁₁ ⊗ e₁₁ + e₂₂ ⊗ e₂₂) + u⁻¹ • (e₁₁ ⊗ e₂₂ + e₂₂ ⊗ e₁₁) + (v - v⁻¹) u⁻¹ • e₂₁ ⊗ e₁₂`, for
`v = q_i` and `u = e^{t h d_i / 2}`, a square root of `v`. -/
theorem symm_tensorRep_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) :
    (Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2) k⟦X⟧).symm
        (Hadic.tensorRep k ρ ρ (rMatrixOp k C t hC [i])) =
      ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) •
          ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₜ[k⟦X⟧]
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₜ[k⟦X⟧]
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₜ[k⟦X⟧]
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) •
          ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₜ[k⟦X⟧]
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
            (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₜ[k⟦X⟧]
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  have hΦ : ∀ a b, Hadic.tensorRep k ρ ρ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b :=
    Hadic.tensorRep_tmul k ρ ρ
  have h : rMatrixOp k C t hC [i] =
      rMatrix.cartan k C t t * Ring.inverse (quasiRMatrixOp k C t [i]) := rfl
  rw [AlgEquiv.symm_apply_eq, h, map_mul, map_cartan_rankOne ρ _ i hH hΦ,
    map_inverse_quasiRMatrixOp_singleton ρ _ i hE hF hΦ]
  simp only [map_add, map_smul, Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]
  have hd : (fun ab : Fin 2 × Fin 2 =>
      ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
        (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧)) =
      fun ab => if ab.1 = ab.2 then
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧)
      else (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
    funext ab
    obtain ⟨a, b⟩ := ab
    fin_cases a <;> fin_cases b <;> simp [← q_neg_eq]
  rw [hd]
  generalize ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) = x
  generalize (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = y
  generalize (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) = c
  ext ⟨a, b⟩ ⟨a', b'⟩ : 1
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.diagonal_mul, Matrix.kroneckerMap_apply, mul_comm]

/-- A contraction `∑ φ(α, β)` of `R = D Θ⁻¹ = ∑ α ⊗ β` along the one-letter word, in the vector
representation of rank one: if `φ` acts on matrices by `L`, the image is a sum of five values of
`L`. -/
theorem map_completionLinearLift_lift_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (φ : UhB k C t →ₗ[k⟦X⟧] UhB k C t →ₗ[k⟦X⟧] UhB k C t)
    (L : Matrix (Fin 2) (Fin 2) k⟦X⟧ →ₗ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧ →ₗ[k⟦X⟧]
      Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (h : ∀ a b, ρ (φ a b) = L (ρ a) (ρ b)) :
    ρ (Hadic.completionLinearLift k (TensorProduct.lift φ) (rMatrixOp k C t hC [i])) =
      ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) •
          L !![1, 0; 0, 0] !![1, 0; 0, 0] +
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          L !![1, 0; 0, 0] !![0, 0; 0, 1] +
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          L !![0, 0; 0, 1] !![1, 0; 0, 0] +
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) •
          L !![0, 0; 0, 1] !![0, 0; 0, 1] +
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
            (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          L !![0, 0; 1, 0] !![0, 1; 0, 0] := by
  rw [map_completionLinearLift_lift ρ φ L h, symm_tensorRep_rMatrixOp_singleton hC i ρ hE hF hH]
  simp only [map_add, map_smul, TensorProduct.lift.tmul]

/-- The image of the sum `∑ S'(α) g β` over `R = D Θ⁻¹ = ∑ α ⊗ β` along the one-letter word, in
the vector representation of rank one, for a linear map `S'` that acts on matrices by `LS` and an
element `g`. -/
theorem map_ribbonElement_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (S' : UhB k C t →ₗ[k⟦X⟧] UhB k C t) (g : UhB k C t)
    (LS : Matrix (Fin 2) (Fin 2) k⟦X⟧ →ₗ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hS : ∀ x, ρ (S' x) = LS (ρ x)) :
    ρ (Hadic.ribbonFormula k S' (rMatrixOp k C t hC [i]) g) =
      ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) •
          (LS !![1, 0; 0, 0] * ρ g * !![1, 0; 0, 0]) +
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          (LS !![1, 0; 0, 0] * ρ g * !![0, 0; 0, 1]) +
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          (LS !![0, 0; 0, 1] * ρ g * !![1, 0; 0, 0]) +
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) •
          (LS !![0, 0; 0, 1] * ρ g * !![0, 0; 0, 1]) +
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
            (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          (LS !![0, 0; 1, 0] * ρ g * !![0, 1; 0, 0]) :=
  map_completionLinearLift_lift_rMatrixOp_singleton hC i ρ hE hF hH _
    ((LinearMap.mul k⟦X⟧ _).compl₁₂ (LinearMap.mulRight k⟦X⟧ (ρ g) ∘ₗ LS) LinearMap.id)
    fun a b => by simp [hS]

/-- The image of the sum `∑ β g α` over `R = D Θ⁻¹ = ∑ α ⊗ β` along the one-letter word, in the
vector representation of rank one, for an element `g`. -/
theorem map_ribbonInverse_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (g : UhB k C t) :
    ρ (Hadic.ribbonInverse k (rMatrixOp k C t hC [i]) g) =
      ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) •
          (!![1, 0; 0, 0] * ρ g * !![1, 0; 0, 0]) +
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          (!![0, 0; 0, 1] * ρ g * !![1, 0; 0, 0]) +
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          (!![1, 0; 0, 0] * ρ g * !![0, 0; 0, 1]) +
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) •
          (!![0, 0; 0, 1] * ρ g * !![0, 0; 0, 1]) +
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
            (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          (!![0, 1; 0, 0] * ρ g * !![0, 0; 1, 0]) :=
  map_completionLinearLift_lift_rMatrixOp_singleton hC i ρ hE hF hH _
    ((LinearMap.mul k⟦X⟧ _).flip.compl₁₂ LinearMap.id (LinearMap.mulRight k⟦X⟧ (ρ g)))
    fun a b => by simp

/-- The image of the sum `∑ S'(β) α` over `R = D Θ⁻¹ = ∑ α ⊗ β` along the one-letter word, in the
vector representation of rank one, for a linear map `S'` that acts on matrices by `LS`: the image
of the Drinfeld element when `S'` is the antipode. -/
theorem map_drinfeldElement_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (S' : UhB k C t →ₗ[k⟦X⟧] UhB k C t)
    (LS : Matrix (Fin 2) (Fin 2) k⟦X⟧ →ₗ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hS : ∀ x, ρ (S' x) = LS (ρ x)) :
    ρ (Hadic.drinfeldElement k S' (rMatrixOp k C t hC [i])) =
      ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) •
          (LS !![1, 0; 0, 0] * !![1, 0; 0, 0]) +
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          (LS !![0, 0; 0, 1] * !![1, 0; 0, 0]) +
        (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          (LS !![1, 0; 0, 0] * !![0, 0; 0, 1]) +
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧ˣ) : k⟦X⟧) •
          (LS !![0, 0; 0, 1] * !![0, 0; 0, 1]) +
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
            (((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          (LS !![0, 1; 0, 0] * !![0, 0; 1, 0]) :=
  map_completionLinearLift_lift_rMatrixOp_singleton hC i ρ hE hF hH _
    ((LinearMap.mul k⟦X⟧ _).flip.compl₁₂ LinearMap.id LS)
    fun a b => by simp [hS]

end Value

section SlTwo

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- For `𝔰𝔩₂` at `v = e^{h/2}` the square root `e^{t h d / 2}` of `v` is `e^{h/4}`. -/
theorem halfParameter_mul_C_typeA_one :
    halfParameter k * PowerSeries.C (algebraMap ℚ k (((CartanDatum.typeA 1).d 0 : ℕ) / 2)) =
      PowerSeries.C (algebraMap ℚ k (1 / 4)) := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, halfParameter, ← map_mul, ← map_mul]
  norm_num

/-- For `𝔰𝔩₂` at `v = e^{h/2}`: `v = q_0` is the square of `e^{h/4}`. -/
theorem q_halfParameter_pow_typeA_one :
    q k (halfParameter k) ^ (CartanDatum.typeA 1).d 0 =
      q k (PowerSeries.C (algebraMap ℚ k (1 / 4))) ^ 2 := by
  rw [← halfParameter_mul_C_typeA_one, q_half_sq]

/-- `e^{3h/4}` is the cube of `e^{h/4}`. -/
theorem q_three_quarters :
    q k (PowerSeries.C (algebraMap ℚ k (3 / 4))) =
      q k (PowerSeries.C (algebraMap ℚ k (1 / 4))) ^ 3 := by
  rw [← q_nsmul_eq, nsmul_eq_mul, ← map_natCast (PowerSeries.C : k →+* k⟦X⟧) 3,
    ← map_natCast (algebraMap ℚ k) 3, ← map_mul, ← map_mul]
  norm_num

/-- Over `ℚ`, no positive power of `e^{h/4}` is `1`. -/
theorem q_quarter_pow_val_ne_one {n : ℕ} (hn : n ≠ 0) :
    ((q ℚ (PowerSeries.C (1 / 4)) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ n ≠ 1 :=
  q_pow_val_ne_one _ (by rw [constantCoeff_C]; norm_num) hn

end SlTwo

end UhB

end QuantumGroup
