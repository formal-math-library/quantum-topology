/-
The tensor of an n-valent vertex is q-antisymmetric.
-/
import Canon.Lemmas.Links3.QuantumGroup.AntisymmetricTensors
import Canon.Published3.SLnSkein.VertexTensor
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin

/-!
# The tensor of an `n`-valent vertex is `q`-antisymmetric

* `Published3.SLnVector.invCount_add_inversions`: a permutation read backwards.
* `Published3.SLnVector.vertexTensor_eq`: the tensor of a vertex is a multiple of the
  `q`-antisymmetrised tensor of the word `0, …, n - 1`.
-/

open scoped TensorProduct
open Finset

namespace Published3.SLnVector

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A permutation read backwards has the inversions that the permutation lacks. -/
theorem invCount_add_inversions (σ : Equiv.Perm (Fin n)) :
    Garside.Perm.invCount σ + QuantumGroup.inversions (fun k => σ k.rev) = n.choose 2 := by
  have h1 : QuantumGroup.inversions (fun k => σ k.rev) =
      ((univ.filter fun p : Fin n × Fin n => p.1 < p.2).filter fun p => ¬σ p.2 < σ p.1).card := by
    rw [filter_filter]
    refine card_equiv ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr Fin.revPerm Fin.revPerm)) fun p => ?_
    have hne : p.1 < p.2 → σ p.2.rev ≠ σ p.1.rev := fun h =>
      σ.injective.ne (Fin.rev_injective.ne h.ne')
    simpa using fun h => (Ne.le_iff_lt (hne h)).symm
  have h2 : Garside.Perm.invCount σ =
      ((univ.filter fun p : Fin n × Fin n => p.1 < p.2).filter fun p => σ p.2 < σ p.1).card := by
    rw [filter_filter]
    rfl
  rw [h1, h2, card_filter_add_card_filter_not, card_filter, Fintype.sum_prod_type]
  simp only [← card_filter]
  have h3 : ∀ i : Fin n, (univ.filter fun j => i < j).card = n - 1 - i := fun i => by
    rw [← Fin.card_Ioi]
    congr 1
    ext
    simp
  simp only [h3]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, sum_range_reflect (fun i => i) n,
    sum_range_id, Nat.choose_two_right]

/-- The tensor of a vertex is a multiple of the `q`-antisymmetrised tensor of the word
`0, …, n - 1`. -/
theorem vertexTensor_eq (v : Rˣ) (n : ℕ) :
    vertexTensor v n = (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) •
      (-((v ^ (2 * n) : Rˣ) : R)) ^ n.choose 2 • QAntisymmetric.wedge (v ^ (2 * n)) id := by
  rw [vertexTensor]
  congr 1
  rw [QAntisymmetric.wedge, smul_sum, ← Equiv.sum_comp (Equiv.mulRight Fin.revPerm)]
  refine sum_congr rfl fun σ _ => ?_
  have h := invCount_add_inversions (σ * Fin.revPerm)
  have hσ : (fun k : Fin n => (σ * Fin.revPerm : Equiv.Perm (Fin n)) k.rev) = σ :=
    funext fun k => by simp
  rw [hσ] at h
  have hq : (-((v ^ (2 * n) : Rˣ) : R)) * -(((v ^ (2 * n))⁻¹ : Rˣ) : R) = 1 := by
    rw [neg_mul_neg, Units.mul_inv]
  rw [Equiv.coe_mulRight, smul_smul, ← h, pow_add, mul_assoc, ← mul_pow, hq, one_pow, mul_one]
  congr 1
  simp [WordCoordinates.wordBasis]

end Published3.SLnVector
