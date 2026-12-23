/-
The R-matrix `D Θ⁻¹` of the h-adic quantum group of rank one along its longest word against its
variants, and the longest words of type A₁ × A₁.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues
import Canon.Lemmas.QuantumGroup.UhComp.PairMatrices
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.Hadic.Truncation.ModH

/-!
# The R-matrix along a longest word: inequalities in rank one

In rank one the one-letter word is the reduced word of the longest element of the Weyl group.
Along it, over `ℚ` and at `t = 1`, the R-matrix `D Θ⁻¹` of `QuantumGroup.UhB` differs from the
product `R̃ R̊` of the other normalisation and from the factor `Θ⁻¹` alone: in the tensor square
of the vector representation the first diagonal entries are `e^{d h / 2}`, `e^{-d h / 2}` and
`1`.  The file also records the two longest words `[0, 1]` and `[1, 0]` of type `A₁ × A₁`.

## Main results

* `QuantumGroup.CartanDatum.isLongestWord_typeA1A1`,
  `QuantumGroup.CartanDatum.isLongestWord_typeA1A1'`: in type `A₁ × A₁` the words `[0, 1]` and
  `[1, 0]` are longest reduced words.
* `QuantumGroup.UhB.tensorRep_rankOneRep_rMatrixOp_singleton_apply_E_F`,
  `QuantumGroup.UhB.coeff_one_tensorRep_rankOneRep_rMatrixOp_singleton_apply_F_E`: in the tensor
  square of the vector representation the entry of `D Θ⁻¹` along `E ⊗ F` is `0` and its entry
  along `F ⊗ E` is `2 d h + ⋯`.
* `QuantumGroup.UhB.rMatrix_singleton_ne_rMatrixOp_singleton`: `R̃ R̊ ≠ D Θ⁻¹` along the
  one-letter word.
* `QuantumGroup.UhB.inverse_quasiRMatrixOp_singleton_ne_rMatrixOp_singleton`: `Θ⁻¹ ≠ D Θ⁻¹`
  along the one-letter word.
* `Hadic.exists_noncommProd_eq_one_add_X_smul`: a product of commuting elements that are `1`
  modulo `h` is `1` modulo `h`.
* `Hadic.card_eq_one_of_sum_eq_one_add_X_smul`: a sum of elements that are `1` modulo `h`, in an
  algebra with a matrix representation, is `1` modulo `h` only if it has one term: the sum of
  the factors of a product over several components is not the product.
-/

namespace Hadic

open PowerSeries

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {ι : Type*}

/-- A product of pairwise commuting elements that are `1` modulo `h` is `1` modulo `h`. -/
theorem exists_noncommProd_eq_one_add_X_smul (s : Finset ι) (f : ι → A)
    (comm : (s : Set ι).Pairwise (Function.onFun Commute f))
    (hf : ∀ i ∈ s, ∃ y : A, f i = 1 + (X : k⟦X⟧) • y) :
    ∃ Y : A, s.noncommProd f comm = 1 + (X : k⟦X⟧) • Y := by
  apply exists_eq_one_add_X_smul_of_mk_one
  rw [Finset.map_noncommProd]
  refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun i hi => ?_).trans (one_pow _)
  obtain ⟨y, hy⟩ := hf i hi
  rw [hy, mk_one_one_add_X_smul]

/-- If a sum of elements that are `1` modulo `h` is itself `1` modulo `h`, in an algebra with a
representation by matrices over `k⟦X⟧` of positive size, then the number of its terms is `1` in
`k`. -/
theorem card_eq_one_of_sum_eq_one_add_X_smul {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (ψ : A →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, ∃ y : A, f i = 1 + (X : k⟦X⟧) • y) {Y : A}
    (h : ∑ i ∈ s, f i = 1 + (X : k⟦X⟧) • Y) : (s.card : k) = 1 := by
  obtain ⟨a⟩ := ‹Nonempty n›
  have key : ∀ y : A, constantCoeff (ψ (1 + (X : k⟦X⟧) • y) a a) = (1 : k) := fun y => by
    rw [map_add, map_one, map_smul, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero]
  have h1 := congrArg (fun x => constantCoeff (ψ x a a)) h
  beta_reduce at h1
  rw [key, map_sum, Matrix.sum_apply, map_sum] at h1
  rw [← h1, ← nsmul_one, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨y, hy⟩ := hf i hi
  rw [hy, key]

end Hadic

namespace QuantumGroup

namespace CartanDatum

/-- In type `A₁ × A₁` the word `[0, 1]` is a longest reduced word. -/
theorem isLongestWord_typeA1A1 : typeA1A1.IsLongestWord [0, 1] :=
  RankTwo.isLongestWord_of_forall _ _ (RankTwo.isReducedWord_of_forall _ _ (by decide)) (by decide)

/-- In type `A₁ × A₁` the word `[1, 0]` is a longest reduced word. -/
theorem isLongestWord_typeA1A1' : typeA1A1.IsLongestWord [1, 0] :=
  RankTwo.isLongestWord_of_forall _ _ (RankTwo.isReducedWord_of_forall _ _ (by decide)) (by decide)

end CartanDatum

namespace UhB

open PowerSeries Kronecker

variable (C : CartanDatum Unit) (hC : C.IsFiniteType)

/-- Over `ℚ` and at `t = 1`, in rank one, the first diagonal entry of the image of the R-matrix
`D Θ⁻¹` along the one-letter word in the tensor square of the vector representation is that of
the diagonal part `D`, with linear coefficient `d / 2`. -/
theorem coeff_one_tensorRep_rankOneRep_rMatrixOp_singleton :
    coeff 1 (Hadic.tensorRep ℚ (rankOneRep ℚ C 1) (rankOneRep ℚ C 1)
      (rMatrixOp ℚ C 1 hC [()]) (0, 0) (0, 0)) = (C.d () : ℚ) / 2 := by
  have h : rMatrixOp ℚ C 1 hC [()] =
      rMatrix.cartan ℚ C 1 (PowerSeries.C 1) * Ring.inverse (quasiRMatrixOp ℚ C 1 [()]) := by
    rw [map_one]
    rfl
  have hA : ∀ c : ℚ⟦X⟧, (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (0, 0) (0, 0) = 1 := fun c => by
    simp [Matrix.add_apply, Matrix.smul_apply]
  rw [h, map_mul, tensorRep_rankOneRep_inverse_quasiRMatrixOp, Matrix.mul_apply,
    Finset.sum_eq_single (0, 0)]
  · rw [hA, mul_one, coeff_one_tensorRep_rankOneRep_cartan, one_mul]
  · intro b _ hb
    rw [tensorRep_rankOneRep_cartan, Matrix.diagonal_apply_ne _ hb.symm, zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-- Over `ℚ` and at `t = 1`, in rank one, the image of the R-matrix `D Θ⁻¹` along the one-letter
word in the tensor square of the vector representation has no entry along `E ⊗ F`: its entry
from `e₁ ⊗ e₀` to `e₀ ⊗ e₁` is `0`. -/
theorem tensorRep_rankOneRep_rMatrixOp_singleton_apply_E_F :
    Hadic.tensorRep ℚ (rankOneRep ℚ C 1) (rankOneRep ℚ C 1)
      (rMatrixOp ℚ C 1 hC [()]) (0, 1) (1, 0) = 0 := by
  have h : rMatrixOp ℚ C 1 hC [()] =
      rMatrix.cartan ℚ C 1 1 * Ring.inverse (quasiRMatrixOp ℚ C 1 [()]) :=
    rfl
  have hB : ∀ c : ℚ⟦X⟧, (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (0, 1) (1, 0) = 0 := fun c => by
    simp [Matrix.add_apply, Matrix.smul_apply]
  rw [h, map_mul, tensorRep_rankOneRep_inverse_quasiRMatrixOp, tensorRep_rankOneRep_cartan,
    Matrix.diagonal_mul, hB, mul_zero]

/-- Over `ℚ` and at `t = 1`, in rank one, the entry along `F ⊗ E` of the image of the R-matrix
`D Θ⁻¹` along the one-letter word in the tensor square of the vector representation, from
`e₀ ⊗ e₁` to `e₁ ⊗ e₀`, is `2 d h + ⋯`. -/
theorem coeff_one_tensorRep_rankOneRep_rMatrixOp_singleton_apply_F_E :
    coeff 1 (Hadic.tensorRep ℚ (rankOneRep ℚ C 1) (rankOneRep ℚ C 1)
      (rMatrixOp ℚ C 1 hC [()]) (1, 0) (0, 1)) = 2 * (C.d () : ℚ) := by
  have h : rMatrixOp ℚ C 1 hC [()] =
      rMatrix.cartan ℚ C 1 1 * Ring.inverse (quasiRMatrixOp ℚ C 1 [()]) :=
    rfl
  have hA : ∀ c : ℚ⟦X⟧, (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (1, 0) (0, 1) = c := fun c => by
    simp [Matrix.add_apply, Matrix.smul_apply]
  have hq : ∀ s : ℚ⟦X⟧, constantCoeff ((q ℚ s : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := fun s => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact q_coeff_zero ℚ s
  rw [h, map_mul, tensorRep_rankOneRep_inverse_quasiRMatrixOp, tensorRep_rankOneRep_cartan,
    Matrix.diagonal_mul, hA, coeff_one_mul, coeff_one_q_pow_sub_inv, constantCoeff_q_pow_sub_inv,
    hq, mul_zero, zero_add, map_one, mul_one, mul_one]

/-- Over `ℚ` and at `t = 1`, in rank one, the product `R̃ R̊` of the other normalisation along
the one-letter word, the reduced word of the longest element, is not the R-matrix `D Θ⁻¹`: in
the vector representation the first diagonal entries are `e^{-d h / 2}` and `e^{d h / 2}`. -/
theorem rMatrix_singleton_ne_rMatrixOp_singleton :
    rMatrix ℚ C 1 hC [()] ≠ rMatrixOp ℚ C 1 hC [()] := by
  intro h
  have h1 : rMatrix ℚ C 1 hC [()] =
      rMatrix.quasi ℚ C 1 [()] * rMatrix.cartan ℚ C 1 (PowerSeries.C (-1)) := by
    rw [map_neg, map_one]
    rfl
  have hA : ∀ c : ℚ⟦X⟧, (1 + c • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) (0, 0) (0, 0) = 1 := fun c => by
    simp [Matrix.add_apply, Matrix.smul_apply]
  have h3 := congrArg (fun x => coeff 1 (Hadic.tensorRep ℚ (rankOneRep ℚ C 1)
    (rankOneRep ℚ C 1) x (0, 0) (0, 0))) h
  beta_reduce at h3
  rw [coeff_one_tensorRep_rankOneRep_rMatrixOp_singleton, h1, map_mul,
    map_quasi_singleton (rankOneRep ℚ C 1) _ () (rankOneRep_E ℚ C 1 ()) (rankOneRep_F ℚ C 1 ())
      (Hadic.tensorRep_tmul ℚ _ _), Matrix.mul_apply, Finset.sum_eq_single (0, 0)] at h3
  · rw [hA, one_mul, coeff_one_tensorRep_rankOneRep_cartan] at h3
    have hd : (C.d () : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos ()).ne'
    apply hd
    linarith
  · intro b _ hb
    rw [tensorRep_rankOneRep_cartan, Matrix.diagonal_apply_ne _ hb, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-- Over `ℚ` and at `t = 1`, in rank one, the inverse `Θ⁻¹` of the quasi-R-matrix along the
one-letter word, the reduced word of the longest element, is not the R-matrix `D Θ⁻¹` along it:
the diagonal part `D` is not `1`. -/
theorem inverse_quasiRMatrixOp_singleton_ne_rMatrixOp_singleton :
    Ring.inverse (quasiRMatrixOp ℚ C 1 [()]) ≠ rMatrixOp ℚ C 1 hC [()] := by
  intro h
  refine diagonalPart_ne_one C hC ?_
  have h1 : Ring.inverse (quasiRMatrixOp ℚ C 1 [()]) * quasiRMatrixOp ℚ C 1 [()] = 1 := by
    rw [inverse_quasiRMatrixOp]
    exact completedTensorComm_map_quasi_mul_quasiRMatrixOp ℚ C 1 [()]
  have h2 : rMatrixOp ℚ C 1 hC [()] * quasiRMatrixOp ℚ C 1 [()] =
      ((diagonalPart ℚ C 1 hC : (Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1))ˣ) :
        Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1)) := by
    rw [rMatrixOp, mul_assoc, h1, mul_one]
  rw [← h2, ← h, h1]

end UhB

end QuantumGroup
