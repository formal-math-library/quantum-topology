/-
Matrices over a von Neumann algebra with a tracial vector, as operators.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.TraceComparison
import Canon.Lemmas.VonNeumann.Bicommutant
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Matrices over a von Neumann algebra as operators

A matrix over a von Neumann algebra `M` on a Hilbert space `K` acts on a finite sum of copies of
`K`.  These operators are those that commute with the diagonal copies of the commutant of `M`.  If
a vector `δ` of `K` gives a trace on `M`, then the copies of `δ` in the summands give one on the
matrices.

## Main definitions

* `TopologicalFour.LTwo.blockOperator`: the operator of a matrix, as a map of star algebras.

## Main results

* `TopologicalFour.LTwo.sum_inner_inj_mul_comm`: the trace property.
-/

open scoped InnerProductSpace
open Bicommutant

noncomputable section

namespace TopologicalFour.LTwo

variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The operator of a matrix of operators on a finite sum of copies of a Hilbert space. -/
def blockOperator :
    Matrix ι ι (K →L[ℂ] K) →⋆ₐ[ℂ] (PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K)) where
  toFun A := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => K)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => ∑ j, A i j ∘L PiLp.proj 2 (fun _ : ι => K) j)
  map_one' := by
    ext v i
    simp
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne' hj]) (by simp)]
    simp
  map_mul' A B := by
    ext v i
    simp only [Matrix.mul_apply]
    simp
    exact Finset.sum_comm
  map_zero' := by
    ext v i
    simp
  map_add' A B := by
    ext v i
    simp [Finset.sum_add_distrib]
  commutes' c := by
    ext v i
    simp
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.algebraMap_matrix_apply, hj.symm])
      (by simp)]
    simp [Matrix.algebraMap_matrix_apply]
  map_star' A := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    simp only [PiLp.inner_apply]
    simp [inner_sum, sum_inner, Matrix.star_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    exact Finset.sum_comm

variable {K ι}

/-- The coordinates of a value of the operator of a matrix. -/
theorem blockOperator_apply (A : Matrix ι ι (K →L[ℂ] K)) (v : PiLp 2 (fun _ : ι => K)) (i : ι) :
    blockOperator K ι A v i = ∑ j, A i j (v j) := by
  show (∑ j, A i j ∘L PiLp.proj 2 (fun _ : ι => K) j) v = _
  simp

/-- The entries of the operator of a matrix are those of the matrix. -/
theorem entry_blockOperator (A : Matrix ι ι (K →L[ℂ] K)) (i j : ι) :
    entry ι (blockOperator K ι A) i j = A i j := by
  ext v
  show blockOperator K ι A (inj ι j v) i = _
  rw [blockOperator_apply, Finset.sum_eq_single j (fun l _ hl => by simp [inj_apply, hl]) (by simp)]
  simp [inj_apply]

/-- Every operator is that of the matrix of its entries. -/
theorem blockOperator_entry (T : PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K)) :
    blockOperator K ι (Matrix.of (entry ι T)) = T := by
  ext v i
  rw [blockOperator_apply]
  conv_rhs => rw [← sum_inj ι v, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

variable (ι) in
/-- The diagonal copies of the operators that commute with a von Neumann algebra. -/
def diagonalCommutant (M : VonNeumannAlgebra K) :
    Set (PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K)) :=
  amp ι '' (M.commutant : Set (K →L[ℂ] K))

variable {M : VonNeumannAlgebra K}

/-- An operator commutes with the diagonal copies of the commutant exactly if its entries are in
the algebra. -/
theorem mem_centralizer_diagonalCommutant_iff
    {T : PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K)} :
    T ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant ι M) ↔ ∀ i j, entry ι T i j ∈ M := by
  have key : (∀ y ∈ M.commutant, amp ι y * T = T * amp ι y) ↔ ∀ i j, entry ι T i j ∈ M := by
    constructor
    · intro h i j
      rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
      intro y hy
      ext v
      have h1 := congrArg (fun R => R (inj ι j v) i) (h y hy)
      change amp ι y (T (inj ι j v)) i = T (amp ι y (inj ι j v)) i at h1
      rw [amp_apply, amp_inj] at h1
      exact h1
    · intro h y hy
      ext v i
      rw [← blockOperator_entry T]
      simp only [mul_apply_eq_comp, amp_apply, blockOperator_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ =>
        (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.1 hy _ (h i j)) (v j)).symm
  rw [← key, StarSubalgebra.mem_centralizer_iff]
  constructor
  · exact fun h y hy => (h _ ⟨y, hy, rfl⟩).1
  · rintro h _ ⟨y, hy, rfl⟩
    refine ⟨h y hy, ?_⟩
    have e : star (amp ι y) = amp ι (star y) := ((ampHom (H := K) ι).map_star' y).symm
    rw [e]
    exact h _ (star_mem hy)

/-- The trace property of the copies of a tracial vector. -/
theorem sum_inner_inj_mul_comm {δ : K}
    (hδ : ∀ a ∈ M, ∀ b ∈ M, ⟪δ, a (b δ)⟫_ℂ = ⟪δ, b (a δ)⟫_ℂ)
    (A : PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K))
    (hA : A ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant ι M))
    (B : PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K))
    (hB : B ∈ StarSubalgebra.centralizer ℂ (diagonalCommutant ι M)) :
    ∑ i, ⟪inj ι i δ, (A * B) (inj ι i δ)⟫_ℂ = ∑ i, ⟪inj ι i δ, (B * A) (inj ι i δ)⟫_ℂ := by
  have h : ∀ A B : PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K),
      ∑ i, ⟪inj ι i δ, (A * B) (inj ι i δ)⟫_ℂ =
        ∑ i, ∑ j, ⟪δ, entry ι A i j (entry ι B j i δ)⟫_ℂ := fun A B => by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj => by simp [inj_apply, hj]) (by simp),
      mul_apply_eq_comp, ← inner_sum]
    congr 1
    · simp [inj_apply]
    · conv_lhs => rw [← blockOperator_entry A, blockOperator_apply]
      rfl
  rw [h, h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    hδ _ (mem_centralizer_diagonalCommutant_iff.1 hA _ _) _
      (mem_centralizer_diagonalCommutant_iff.1 hB _ _)

end TopologicalFour.LTwo

end
