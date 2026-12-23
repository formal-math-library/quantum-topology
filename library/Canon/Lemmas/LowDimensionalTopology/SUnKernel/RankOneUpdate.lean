/-
The characteristic polynomial along a rank one change of a matrix.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Rank one changes and characteristic polynomials

The characteristic polynomial of `M + c rᵀ` is affine in `c`.  Its linear part at `c` is zero only
if `r M ^ k c = 0` for every `k`.

## Main results

* `LowDimensionalTopology.SUnKernel.charpoly_add_vecMulVec`: the formula.
* `LowDimensionalTopology.SUnKernel.dotProduct_pow_mulVec_eq_zero`: the kernel of the linear part.
-/

open Matrix Polynomial

namespace LowDimensionalTopology.SUnKernel

variable {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]

/-- The determinant of a rank one change of a matrix with non-zero determinant over a domain. -/
theorem det_add_vecMulVec [IsDomain R] {A : Matrix κ κ R} (hA : A.det ≠ 0) (u v : κ → R) :
    (A + vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  let ι := algebraMap R (FractionRing R)
  refine IsFractionRing.injective R (FractionRing R) ?_
  change ι _ = ι _
  have hu : IsUnit (A.map ι).det := by
    rw [show A.map ι = ι.mapMatrix A from rfl, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 fun h => hA (IsFractionRing.injective R (FractionRing R)
      (h.trans (map_zero ι).symm))
  have hd : ι A.det ≠ 0 := fun h => hA (IsFractionRing.injective R (FractionRing R)
      (h.trans (map_zero ι).symm))
  have hv : ι (v ⬝ᵥ (A.adjugate *ᵥ u)) =
      (fun i => ι (v i)) ⬝ᵥ ((A.map ι).adjugate *ᵥ fun i => ι (u i)) := by
    rw [RingHom.map_dotProduct]
    congr 1
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec]
    congr 2
    exact RingHom.map_adjugate ι A
  rw [map_add, RingHom.map_det, RingHom.map_det, hv]
  simp only [RingHom.mapMatrix_apply]
  rw [Matrix.map_add _ (map_add ι), show (vecMulVec u v).map ι =
    replicateCol Unit (fun i => ι (u i)) * replicateRow Unit (fun i => ι (v i)) from by
      ext i j; simp [vecMulVec, Matrix.mul_apply, map_mul],
    det_add_replicateCol_mul_replicateRow hu, Matrix.det_unique (n := Unit), Matrix.add_apply,
    one_apply_eq,
    mul_add, mul_one]
  congr 1
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by rwa [← RingHom.mapMatrix_apply, ← ι.map_det]),
    one_mul]
  simp [Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The linear part of the characteristic polynomial along the rank one changes by `r`. -/
noncomputable def updateTerm (M : Matrix κ κ R) (r c : κ → R) : R[X] :=
  (fun i => C (r i)) ⬝ᵥ ((charmatrix M).adjugate *ᵥ fun i => C (c i))

/-- The linear part is additive. -/
theorem updateTerm_add (M : Matrix κ κ R) (r c c' : κ → R) :
    updateTerm M r (c + c') = updateTerm M r c + updateTerm M r c' := by
  rw [updateTerm, updateTerm, updateTerm, ← dotProduct_add, ← mulVec_add]
  congr 2
  funext i
  simp

/-- The linear part is homogeneous. -/
theorem updateTerm_smul (M : Matrix κ κ R) (r c : κ → R) (a : R) :
    updateTerm M r (a • c) = C a * updateTerm M r c := by
  rw [updateTerm, updateTerm, ← smul_eq_mul (C a), ← dotProduct_smul, ← mulVec_smul]
  congr 2
  funext i
  simp

/-- The linear part commutes with maps of rings. -/
theorem map_updateTerm {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix κ κ R) (r c : κ → R) :
    (updateTerm M r c).map f = updateTerm (M.map f) (f ∘ r) (f ∘ c) := by
  rw [updateTerm, updateTerm, ← Polynomial.coe_mapRingHom, RingHom.map_dotProduct]
  congr 1
  · funext i; simp
  · funext i
    rw [Function.comp_apply, RingHom.map_mulVec]
    congr 2
    · rw [charmatrix_map]
      exact RingHom.map_adjugate (Polynomial.mapRingHom f) (charmatrix M)
    · funext j; simp

/-- The characteristic polynomial of a rank one change. -/
theorem charpoly_add_vecMulVec [IsDomain R] (M : Matrix κ κ R) (r c : κ → R) :
    (M + vecMulVec c r).charpoly = M.charpoly - updateTerm M r c := by
  have he : charmatrix (M + vecMulVec c r) =
      charmatrix M + vecMulVec (fun i => C (c i)) (fun i => -C (r i)) := by
    ext i j
    simp [charmatrix_apply, vecMulVec]
    ring
  rw [Matrix.charpoly, he, det_add_vecMulVec (M.charpoly_monic.ne_zero), updateTerm, sub_eq_add_neg]
  congr 1
  rw [← neg_dotProduct]
  rfl

/-- If the linear part vanishes at `c`, then `r M ^ k c = 0` for every `k`. -/
theorem dotProduct_pow_mulVec_eq_zero [Nontrivial R] {M : Matrix κ κ R} {r c : κ → R}
    (h : updateTerm M r c = 0) (k : ℕ) : r ⬝ᵥ (M ^ k *ᵥ c) = 0 := by
  set b : (Matrix κ κ R)[X] := matPolyEquiv (charmatrix M).adjugate
  have hb : b * (X - C M) = M.charpoly.map (algebraMap R (Matrix κ κ R)) := by
    rw [← matPolyEquiv_charmatrix, ← map_mul, Matrix.adjugate_mul, matPolyEquiv_smul_one]
    rfl
  have hrec : ∀ j, b.coeff j = b.coeff (j + 1) * M + M.charpoly.coeff (j + 1) • 1 := fun j => by
    have := congrArg (fun q => q.coeff (j + 1)) hb
    simp only [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, coeff_map,
      Algebra.algebraMap_eq_smul_one] at this
    rw [← this]; abel
  have hdeg : M.charpoly.natDegree = Fintype.card κ := M.charpoly_natDegree_eq_dim
  have hlarge : ∀ j, Fintype.card κ ≤ j → b.coeff j = 0 := by
    intro j hj
    suffices ∀ s j, Fintype.card κ ≤ j → b.natDegree < j + s → b.coeff j = 0 from
      this (b.natDegree + 1) j hj (by omega)
    intro s
    induction s with
    | zero => intro j _ hlt; exact coeff_eq_zero_of_natDegree_lt (by simpa using hlt)
    | succ s ih =>
      intro j hj hlt
      rw [hrec, ih (j + 1) (by omega) (by omega), zero_mul, zero_add,
        coeff_eq_zero_of_natDegree_lt (p := M.charpoly) (by omega), zero_smul]
  have hq : ∀ j, r ⬝ᵥ (b.coeff j *ᵥ c) = 0 := fun j => by
    have := congrArg (fun q => Polynomial.coeff q j) h
    simp only [updateTerm, dotProduct, mulVec, Polynomial.finsetSum_coeff, coeff_C_mul,
      coeff_mul_C, coeff_zero] at this
    simpa [dotProduct, mulVec, b, matPolyEquiv_coeff_apply] using this
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [dotProduct]
  have hcard : 0 < Fintype.card κ := Fintype.card_pos
  have htop : b.coeff (Fintype.card κ - 1) = 1 := by
    rw [hrec, Nat.sub_add_cancel hcard, hlarge _ le_rfl, zero_mul, zero_add, ← hdeg,
      M.charpoly_monic.coeff_natDegree, one_smul]
  suffices ∀ k j, r ⬝ᵥ ((b.coeff j * M ^ k) *ᵥ c) = 0 by
    simpa [htop] using this k (Fintype.card κ - 1)
  intro k
  induction k with
  | zero => simpa using hq
  | succ k ih =>
    intro j
    have hk : r ⬝ᵥ (M ^ k *ᵥ c) = 0 := by simpa [htop] using ih (Fintype.card κ - 1)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h0 := congrArg (fun q => q.coeff 0) hb
      simp only [mul_sub, coeff_sub, coeff_map, Algebra.algebraMap_eq_smul_one,
        mul_coeff_zero, coeff_X_zero, coeff_C_zero, mul_zero, zero_sub] at h0
      rw [pow_succ', ← mul_assoc, neg_eq_iff_eq_neg.1 h0]
      simp [Matrix.smul_mulVec, Matrix.neg_mulVec, hk]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      have hi := hrec i
      rw [pow_succ', ← mul_assoc, show b.coeff (i + 1) * M =
        b.coeff i - M.charpoly.coeff (i + 1) • 1 by rw [hi]; abel]
      simp [sub_mul, Matrix.sub_mulVec, Matrix.smul_mulVec, hk, ih i]

end LowDimensionalTopology.SUnKernel
