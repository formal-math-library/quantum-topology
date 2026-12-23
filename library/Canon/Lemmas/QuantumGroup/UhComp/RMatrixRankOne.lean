/-
The factors of the R-matrix `D Θ⁻¹` of the h-adic quantum group in rank one, in the tensor square
of the vector representation.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The R-matrix `D Θ⁻¹` in rank one, in the vector representation

For a Cartan datum `C` of rank one, with symmetrizer `d`, this file computes the images of the
diagonal part `D` and of the inverse `Θ⁻¹` of the quasi-R-matrix along the one-letter word of
`QuantumGroup.UhB k C t` in the tensor square of the vector representation, and deduces, over
`ℚ` and at `t = 1`, that the R-matrix `D Θ⁻¹` differs from `D`, from `Θ⁻¹`, from its flip and
from the product `R̃ R̊` of the other normalisation.

## Main results

* `Hadic.tensorRep_completedTensorComm`: a tensor product of matrix representations carries the
  flip to the exchange of the indices.
* `QuantumGroup.UhB.tensorRep_rankOneRep_cartan`: the image of the Cartan part is diagonal with
  the entries `e^{± s h d / 2}`.
* `QuantumGroup.UhB.tensorRep_rankOneRep_inverse_quasiRMatrixOp`: the image of `Θ⁻¹` is
  `1 + (v - v⁻¹) • F ⊗ E`.
* `QuantumGroup.UhB.rMatrix_nil_ne_rMatrixOp_nil`, `QuantumGroup.UhB.diagonalPart_ne_rMatrixOp`,
  `QuantumGroup.UhB.inverse_quasiRMatrixOp_nil_ne_rMatrixOp_nil`,
  `QuantumGroup.UhB.completedTensorComm_rMatrixOp_ne`: the four inequalities.
-/

namespace Hadic

open PowerSeries Kronecker

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The tensor product of two matrix representations carries the flip of the completed tensor
product to the exchange of the two indices: the entry of `(g ⊗ f) (x₂₁)` at `(b, a)`, `(b', a')`
is the entry of `(f ⊗ g) x` at `(a, b)`, `(a', b')`. -/
theorem tensorRep_completedTensorComm (f : A →ₐ[k⟦X⟧] Matrix m m k⟦X⟧)
    (g : B →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) (x : completedTensor k A B) (i j : n × m) :
    tensorRep k g f (completedTensorComm k A B x) i j = tensorRep k f g x i.swap j.swap := by
  have e : (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ i j ∘ₗ (tensorRep k g f).toLinearMap) ∘ₗ
        (completedTensorComm k A B).toLinearMap =
      Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ i.swap j.swap ∘ₗ (tensorRep k f g).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, completedTensorComm_tmul,
        tensorRep_tmul, Matrix.entryLinearMap_apply, Matrix.kroneckerMap_apply, Prod.fst_swap,
        Prod.snd_swap]
      exact mul_comm _ _
  exact LinearMap.congr_fun e x

end Hadic

namespace QuantumGroup

namespace UhB

open PowerSeries Kronecker

section Nil

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- Along the empty word the R-matrix `D Θ⁻¹` is the diagonal part `D`. -/
theorem rMatrixOp_nil (hC : C.IsFiniteType) :
    rMatrixOp k C t hC [] = rMatrix.cartan k C t t := by
  rw [rMatrixOp_eq_mul_completedTensorComm_map_quasi]
  exact (congrArg (rMatrix.cartan k C t t * ·)
    ((congrArg _ (map_one _)).trans (map_one _))).trans (mul_one _)

end Nil

section Values

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum Unit) (t : k⟦X⟧)

/-- In rank one the Cartan part `exp (s h (d / 2) • H ⊗̂ H)` is sent by the tensor square of
the vector representation to the diagonal matrix with the entries `e^{± s h d / 2}`. -/
theorem tensorRep_rankOneRep_cartan (s : k⟦X⟧) :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t) (rMatrix.cartan k C t s) =
      Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
        ((q k (s * PowerSeries.C (algebraMap ℚ k (C.d () / 2)) *
          (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧) := by
  have hd : (C.d () : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos ()).ne'
  have h : (C.d () : ℚ) * rMatrix.invPairing C () () * C.d () = C.d () / 2 := by
    rw [rMatrix.invPairing, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      Ring.inverse_eq_inv', Matrix.of_apply, CartanDatum.pairing, C.cartan_diag]
    push_cast
    field_simp
  unfold rMatrix.cartan
  rw [Fintype.sum_subsingleton _ (), Fintype.sum_subsingleton _ (), h,
    map_exp_smul_tmul_H_H _ _ (Hadic.tensorRep_tmul k _ _) () (rankOneRep_H k C t ())]

omit [Algebra ℚ k] in
/-- The Kronecker product of the matrices of `F` and `E` in the vector representation has
square zero. -/
theorem kronecker_F_E_sq :
    ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) ^ 2 = 0 := by
  rw [pow_two, ← Matrix.mul_kronecker_mul]
  have h0 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * !![0, 0; 1, 0] = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [h0, Matrix.zero_kronecker]

/-- In rank one the inverse `Θ⁻¹` of the quasi-R-matrix along the one-letter word is sent by the
tensor square of the vector representation to `1 + (v - v⁻¹) • F ⊗ E`, `v = e^{t h d}`. -/
theorem tensorRep_rankOneRep_inverse_quasiRMatrixOp :
    Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t)
        (Ring.inverse (quasiRMatrixOp k C t [()])) =
      1 + ((((q k t ^ C.d () : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d ())⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) •
        ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  have h : (List.ofFn fun r : Fin [()].length =>
        Hadic.qExp k (((q k t ^ C.d ([()].get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k t ^ C.d ([()].get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k t ^ C.d ([()].get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (negRootVector k C t [()] r) (posRootVector k C t [()] r))).prod =
      Hadic.qExp k (((q k t ^ C.d ()) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k t ^ C.d () : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d ())⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k
            (rootVectorF (q k t) C (E k C t) (F k C t)
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [()] ⟨0, Nat.succ_pos _⟩)
            (rootVectorE (q k t) C (E k C t) (F k C t)
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [()] ⟨0, Nat.succ_pos _⟩)) *
        1 :=
    rfl
  obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq k t (C.d ())
  rw [inverse_quasiRMatrixOp, completedTensorComm_map_quasi, h, mul_one, rootVectorE_cons_zero,
    rootVectorF_cons_zero, hc',
    Hadic.map_qExp_of_sq_eq_zero k _ _
      ⟨c' • Hadic.tmul k (F k C t ()) (E k C t ()), by rw [mul_smul]⟩
      (by rw [map_smul, Hadic.tensorRep_tmul, rankOneRep_E, rankOneRep_F, smul_pow,
        kronecker_F_E_sq, smul_zero]),
    map_smul, Hadic.tensorRep_tmul, rankOneRep_E, rankOneRep_F]

end Values

section Inequalities

variable (C : CartanDatum Unit) (hC : C.IsFiniteType)

/-- Every Cartan datum of rank one is of finite type. -/
theorem isFiniteType_of_unit : C.IsFiniteType :=
  CartanDatum.IsLongestWord.isFiniteType C (C.isLongestWord_singleton ())

/-- A Cartan datum of rank one of finite type exists. -/
theorem exists_cartanDatum_unit : ∃ C : CartanDatum Unit, C.IsFiniteType :=
  ⟨⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => Nat.one_pos, fun _ _ => rfl⟩, isFiniteType_of_unit _⟩

/-- Over `ℚ` and at `t = 1`, in rank one, the first diagonal entry of the Cartan part
`exp (s h (d / 2) • H ⊗̂ H)` in the vector representation is `1 + s (d / 2) h + ⋯` for a constant
`s`. -/
theorem coeff_one_tensorRep_rankOneRep_cartan (s : ℚ) :
    coeff 1 (Hadic.tensorRep ℚ (rankOneRep ℚ C 1) (rankOneRep ℚ C 1)
      (rMatrix.cartan ℚ C 1 (PowerSeries.C s)) (0, 0) (0, 0)) = s * (C.d () / 2) := by
  rw [tensorRep_rankOneRep_cartan, Matrix.diagonal_apply_eq, q_coeff_one]
  simp

/-- Over `ℚ` and at `t = 1`, in rank one, the product `R̃ R̊` of the other normalisation along
the empty word is not the R-matrix `D Θ⁻¹`: the first is `D⁻¹` and the second is `D`. -/
theorem rMatrix_nil_ne_rMatrixOp_nil : rMatrix ℚ C 1 hC [] ≠ rMatrixOp ℚ C 1 hC [] := by
  intro h
  have h1 : rMatrix ℚ C 1 hC [] = rMatrix.cartan ℚ C 1 (PowerSeries.C (-1)) := by
    rw [map_neg, map_one]
    exact one_mul _
  have h2 : rMatrixOp ℚ C 1 hC [] = rMatrix.cartan ℚ C 1 (PowerSeries.C 1) := by
    rw [rMatrixOp_nil, map_one]
  rw [h1, h2] at h
  have h3 := congrArg (fun x => coeff 1 (Hadic.tensorRep ℚ (rankOneRep ℚ C 1)
    (rankOneRep ℚ C 1) x (0, 0) (0, 0))) h
  simp only [coeff_one_tensorRep_rankOneRep_cartan] at h3
  have hd : (C.d () : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos ()).ne'
  apply hd
  linarith

/-- Over `ℚ` and at `t = 1`, in rank one, the diagonal part `D` is not `1`. -/
theorem diagonalPart_ne_one :
    ((diagonalPart ℚ C 1 hC : (Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1))ˣ) :
      Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1)) ≠ 1 := by
  intro h
  have h2 : ((diagonalPart ℚ C 1 hC : (Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1))ˣ) :
      Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1)) =
      rMatrix.cartan ℚ C 1 (PowerSeries.C 1) := by
    rw [map_one]
    rfl
  rw [h2] at h
  have h3 := congrArg (fun x => coeff 1 (Hadic.tensorRep ℚ (rankOneRep ℚ C 1)
    (rankOneRep ℚ C 1) x (0, 0) (0, 0))) h
  simp only [coeff_one_tensorRep_rankOneRep_cartan] at h3
  rw [map_one] at h3
  simp at h3
  exact (C.d_pos ()).ne' h3

/-- Over `ℚ` and at `t = 1`, in rank one, the inverse `Θ⁻¹` of the quasi-R-matrix along the
one-letter word is not `1`: in the vector representation its entry that carries `F ⊗ E` is
`v - v⁻¹ = 2 d h + ⋯`. -/
theorem inverse_quasiRMatrixOp_ne_one : Ring.inverse (quasiRMatrixOp ℚ C 1 [()]) ≠ 1 := by
  intro h
  have h1 := congrArg (fun x => coeff 1 (Hadic.tensorRep ℚ (rankOneRep ℚ C 1)
    (rankOneRep ℚ C 1) x (1, 0) (0, 1))) h
  simp only [tensorRep_rankOneRep_inverse_quasiRMatrixOp, map_one] at h1
  have hA : ∀ c : ℚ⟦X⟧, (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (1, 0) (0, 1) = c := fun c => by
    simp [Matrix.add_apply, Matrix.smul_apply]
  rw [hA, coeff_one_q_pow_sub_inv] at h1
  simp at h1
  exact (C.d_pos ()).ne' h1

/-- Over `ℚ` and at `t = 1`, in rank one, the diagonal part `D` alone is not the R-matrix
`D Θ⁻¹` along the one-letter word. -/
theorem diagonalPart_ne_rMatrixOp :
    ((diagonalPart ℚ C 1 hC : (Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1))ˣ) :
      Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1)) ≠ rMatrixOp ℚ C 1 hC [()] := by
  intro h
  refine inverse_quasiRMatrixOp_ne_one C ?_
  have h1 : ((diagonalPart ℚ C 1 hC : (Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1))ˣ) :
      Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1)) * 1 =
      ↑(diagonalPart ℚ C 1 hC) * Ring.inverse (quasiRMatrixOp ℚ C 1 [()]) := by
    rw [mul_one]
    exact h
  exact ((Units.isUnit _).mul_left_cancel h1).symm

/-- Over `ℚ` and at `t = 1`, in rank one, the inverse `Θ⁻¹` of the quasi-R-matrix alone is not
the R-matrix `D Θ⁻¹`, along the empty word: there `Θ⁻¹ = 1` and `D ≠ 1`. -/
theorem inverse_quasiRMatrixOp_nil_ne_rMatrixOp_nil :
    Ring.inverse (quasiRMatrixOp ℚ C 1 []) ≠ rMatrixOp ℚ C 1 hC [] := by
  intro h
  refine diagonalPart_ne_one C hC ?_
  have h1 : Ring.inverse (quasiRMatrixOp ℚ C 1 []) = 1 := by
    rw [inverse_quasiRMatrixOp]
    exact (congrArg _ (map_one _)).trans (map_one _)
  have h2 : rMatrixOp ℚ C 1 hC [] = ↑(diagonalPart ℚ C 1 hC) * 1 := by
    rw [← h1]
    rfl
  rw [h1, h2, mul_one] at h
  exact h.symm

/-- Over `ℚ` and at `t = 1`, in rank one, the R-matrix `D Θ⁻¹` along the one-letter word is not
fixed by the flip of the two tensor factors: in the vector representation its entry that
carries `F ⊗ E` is `2 d h + ⋯`, and its entry that carries `E ⊗ F` is `0`. -/
theorem completedTensorComm_rMatrixOp_ne :
    Hadic.completedTensorComm ℚ (UhB ℚ C 1) (UhB ℚ C 1) (rMatrixOp ℚ C 1 hC [()]) ≠
      rMatrixOp ℚ C 1 hC [()] := by
  intro h
  have h1 := Hadic.tensorRep_completedTensorComm ℚ (rankOneRep ℚ C 1) (rankOneRep ℚ C 1)
    (rMatrixOp ℚ C 1 hC [()]) (0, 1) (1, 0)
  have h2 : ((diagonalPart ℚ C 1 hC : (Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1))ˣ) :
      Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1)) = rMatrix.cartan ℚ C 1 1 :=
    rfl
  have hA : ∀ c : ℚ⟦X⟧, (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (1, 0) (0, 1) = c := fun c => by
    simp [Matrix.add_apply, Matrix.smul_apply]
  have hB : ∀ c : ℚ⟦X⟧, (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (0, 1) (1, 0) = 0 := fun c => by
    simp [Matrix.add_apply, Matrix.smul_apply]
  have hq : ∀ s : ℚ⟦X⟧, constantCoeff ((q ℚ s : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := fun s => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact q_coeff_zero ℚ s
  rw [h, Prod.swap_prod_mk, Prod.swap_prod_mk, rMatrixOp, h2, map_mul,
    tensorRep_rankOneRep_inverse_quasiRMatrixOp, tensorRep_rankOneRep_cartan,
    Matrix.diagonal_mul, Matrix.diagonal_mul, hA, hB, mul_zero] at h1
  have h3 := congrArg (coeff 1) h1
  rw [coeff_one_mul, coeff_one_q_pow_sub_inv, constantCoeff_q_pow_sub_inv, hq, map_zero] at h3
  simp at h3
  exact (C.d_pos ()).ne' h3

end Inequalities

end UhB

end QuantumGroup
