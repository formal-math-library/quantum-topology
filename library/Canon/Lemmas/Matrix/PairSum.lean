/-
The signed sum over permutations of products of matrix entries at consecutive pairs.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The pair sum of a square matrix

For a square matrix `A` of size `n` the *pair sum* is
`∑ σ, sign σ * ∏ i < n / 2, A (σ (2 i)) (σ (2 i + 1))`, the sum over all permutations `σ` of
`Fin n`.  When `A i j = ω (u i) (u j)` for a bilinear form `ω` and vectors `u 0, …, u (n - 1)`,
this is the value of the exterior power `ω ∧ ⋯ ∧ ω` with `n / 2` factors on these vectors, up to
the normalisation of the wedge product; for an alternating `A` of even size it is `2^m m!` times
the Pfaffian, `m = n / 2`.

## Main results

* `Matrix.pairSum_map`: the pair sum commutes with ring homomorphisms.
* `Matrix.pairSum_neg`, `Matrix.pairSum_smul`: the pair sums of `-A` and of `c • A` are
  `(-1) ^ (n / 2)` and `c ^ (n / 2)` times the pair sum of `A`.
* `Matrix.pairSum_transpose_mul_mul`: for even `n`, the pair sum of `Pᵀ * A * P` is `det P`
  times the pair sum of `A`.
-/

open Equiv Finset Function

namespace Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The pair sum of a square matrix `A` of size `n`: the sum over all permutations `σ` of the
sign of `σ` times the product of the entries `A (σ (2 i)) (σ (2 i + 1))` for `i < n / 2`. -/
def pairSum (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : R) *
    ∏ i : Fin (n / 2), A (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩)

/-- The pair sum commutes with ring homomorphisms applied to the entries. -/
theorem pairSum_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    pairSum (A.map f) = f (pairSum A) := by
  simp [pairSum, map_sum, map_prod]

/-- The pair sum of `-A` is `(-1) ^ (n / 2)` times the pair sum of `A`. -/
theorem pairSum_neg (A : Matrix (Fin n) (Fin n) R) :
    pairSum (-A) = (-1) ^ (n / 2) * pairSum A := by
  simp only [pairSum, neg_apply, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _

/-- The pair sum of a multiple `c • A` is `c ^ (n / 2)` times the pair sum of `A`. -/
theorem pairSum_smul (c : R) (A : Matrix (Fin n) (Fin n) R) :
    pairSum (c • A) = c ^ (n / 2) * pairSum A := by
  simp only [pairSum, smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _

/-- The product over consecutive pairs of the values of the bilinear form of `A`, as a function
of `n` vectors, when one vector is replaced: the factor of the pair that contains the replaced
index is linear in the new vector, and the other factors do not change. -/
theorem prod_pair_update (hn : Even n) (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n → Fin n → R) (k : Fin n) (z : Fin n → R) :
    ∏ i : Fin (n / 2), (update v k z ⟨2 * i, by omega⟩ ⬝ᵥ
        A *ᵥ update v k z ⟨2 * i + 1, by omega⟩) =
      (if (k : ℕ) % 2 = 0 then z ⬝ᵥ A *ᵥ v ⟨2 * (k / 2) + 1, by obtain ⟨t, rfl⟩ := hn; omega⟩
        else v ⟨2 * (k / 2), by obtain ⟨t, rfl⟩ := hn; omega⟩ ⬝ᵥ A *ᵥ z) *
        ∏ i ∈ (univ.erase (⟨k / 2, by obtain ⟨t, rfl⟩ := hn; omega⟩ : Fin (n / 2))),
          (v ⟨2 * i, by omega⟩ ⬝ᵥ A *ᵥ v ⟨2 * i + 1, by omega⟩) := by
  have hk2 : (k : ℕ) / 2 < n / 2 := by obtain ⟨t, rfl⟩ := hn; omega
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ (⟨k / 2, hk2⟩ : Fin (n / 2)))]
  congr 1
  · split_ifs with h
    · have h0 : (⟨2 * ((k : ℕ) / 2), by omega⟩ : Fin n) = k := Fin.ext (by simp; omega)
      have h1 : (⟨2 * ((k : ℕ) / 2) + 1, by omega⟩ : Fin n) ≠ k :=
        fun h' => by have := congrArg Fin.val h'; simp at this; omega
      simp only [h0, update_self, update_of_ne h1]
    · have h1 : (⟨2 * ((k : ℕ) / 2) + 1, by omega⟩ : Fin n) = k := Fin.ext (by simp; omega)
      have h0 : (⟨2 * ((k : ℕ) / 2), by omega⟩ : Fin n) ≠ k :=
        fun h' => by have := congrArg Fin.val h'; simp at this; omega
      simp only [h1, update_self, update_of_ne h0]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : (i : ℕ) ≠ k / 2 := fun h' => (Finset.ne_of_mem_erase hi) (Fin.ext h')
    have h0 : (⟨2 * (i : ℕ), by omega⟩ : Fin n) ≠ k :=
      fun h' => by have := congrArg Fin.val h'; simp at this; omega
    have h1 : (⟨2 * (i : ℕ) + 1, by omega⟩ : Fin n) ≠ k :=
      fun h' => by have := congrArg Fin.val h'; simp at this; omega
    rw [update_of_ne h0, update_of_ne h1]

/-- For even `n`, the product over consecutive pairs of the values of the bilinear form of `A`
is a multilinear function of `n` vectors. -/
def pairProd (hn : Even n) (A : Matrix (Fin n) (Fin n) R) :
    MultilinearMap R (fun _ : Fin n => Fin n → R) R where
  toFun v := ∏ i : Fin (n / 2), (v ⟨2 * i, by omega⟩ ⬝ᵥ A *ᵥ v ⟨2 * i + 1, by omega⟩)
  map_update_add' := by
    intro _ v k x y
    have e : ‹DecidableEq (Fin n)› = instDecidableEqFin n := Subsingleton.elim _ _
    subst e
    rw [prod_pair_update hn, prod_pair_update hn, prod_pair_update hn]
    split_ifs <;> simp only [add_dotProduct, mulVec_add, dotProduct_add, add_mul]
  map_update_smul' := by
    intro _ v k c x
    have e : ‹DecidableEq (Fin n)› = instDecidableEqFin n := Subsingleton.elim _ _
    subst e
    rw [prod_pair_update hn, prod_pair_update hn]
    split_ifs <;> simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_assoc]

/-- The alternatization of `pairProd` at the vectors `v` is the pair sum of the matrix of the
values `v j ⬝ᵥ A *ᵥ v k`. -/
theorem alternatization_pairProd_apply (hn : Even n) (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n → Fin n → R) :
    MultilinearMap.alternatization (pairProd hn A) v =
      pairSum (Matrix.of fun j k => v j ⬝ᵥ A *ᵥ v k) := by
  rw [MultilinearMap.alternatization_apply, pairSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

/-- For even `n`, the pair sum of `Pᵀ * A * P` is the determinant of `P` times the pair sum of
`A`: the pair sum of the matrix of a bilinear form in a family of vectors is an alternating
function of the family. -/
theorem pairSum_transpose_mul_mul (hn : Even n) (A P : Matrix (Fin n) (Fin n) R) :
    pairSum (Pᵀ * A * P) = P.det * pairSum A := by
  have h := AlternatingMap.eq_smul_basis_det (Pi.basisFun R (Fin n))
    (MultilinearMap.alternatization (pairProd hn A))
  have h1 := congrArg (fun f => f fun j => Pᵀ j) h
  simp only [AlternatingMap.smul_apply, Pi.basisFun_det_apply, smul_eq_mul] at h1
  rw [alternatization_pairProd_apply, alternatization_pairProd_apply] at h1
  have e1 : (Matrix.of fun j k => (Pᵀ j) ⬝ᵥ A *ᵥ (Pᵀ k)) = Pᵀ * A * P := by
    ext j k
    simp only [of_apply, Matrix.mul_apply, dotProduct, mulVec, transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e2 : (Matrix.of fun j k => (Pi.basisFun R (Fin n) j) ⬝ᵥ A *ᵥ (Pi.basisFun R (Fin n) k)) =
      A := by
    ext j k
    simp [Pi.basisFun_apply, single_dotProduct]
  have e3 : (Matrix.of fun j => Pᵀ j).det = P.det := by
    rw [show (Matrix.of fun j => Pᵀ j) = Pᵀ from rfl, det_transpose]
  rw [e1, e2, e3] at h1
  rw [h1, mul_comm]

end Matrix
