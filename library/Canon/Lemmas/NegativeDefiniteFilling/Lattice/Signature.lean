/-
The signature of the intersection numbers of spanning classes of a negative definite lattice.
-/
import Canon.Lemmas.GordonLitherland.FormAlgebra
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Order

/-!
# The signature of a negative definite lattice

The signature of a four-manifold may be read from any finite family of classes that spans
rationally: further classes only add zero eigenvalues.  For a negative definite form it is minus
the rank, so that `c² - 2 χ - 3 σ` is `c² + b₂` when `χ = b₂ = -σ`.

## Main results

* `Matrix.signature_eq_neg_rank_of_negSemidef`: the signature of a negative semidefinite matrix.
* `Matrix.signature_transpose_mul_mul_of_negDef`: that of the Gram matrix of spanning vectors.
* `Matrix.signature_of_negDef`: that of a negative definite matrix.
-/

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The signature of a negative semidefinite real matrix is minus its rank. -/
theorem signature_eq_neg_rank_of_negSemidef {M : Matrix n n ℝ} (hM : (-M).PosSemidef) :
    M.signature = -(M.rank : ℤ) := by
  have hH : M.IsHermitian := by simpa using hM.isHermitian.neg
  have h0 : M.posInertia = 0 := by
    rw [posInertia_eq_negInertia_neg, negInertia_eq_card_of_isHermitian hM.isHermitian,
      Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨i, hi⟩ => (hM.eigenvalues_nonneg i).not_gt hi⟩
  rw [signature, ← hH.posInertia_add_negInertia_eq_rank, h0]
  simp

omit [DecidableEq m] [DecidableEq n] in
/-- The kernel of the Gram matrix of vectors for a negative definite form is that of the vectors. -/
theorem ker_transpose_mul_mul_of_negDef {Q : Matrix n n ℝ} (hQ : (-Q).PosDef)
    (P : Matrix n m ℝ) :
    LinearMap.ker (Pᵀ * Q * P).mulVecLin = LinearMap.ker P.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun h => ?_, fun h => by rw [← mulVec_mulVec, h, mulVec_zero]⟩
  by_contra hne
  have := hQ.dotProduct_mulVec_pos hne
  rw [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, dotProduct_comm, mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm, ← Matrix.mul_assoc, h,
    dotProduct_zero] at this
  exact lt_irrefl _ this

omit [DecidableEq n] in
/-- Vectors that span an `n`-dimensional negative definite space have a Gram matrix of
signature `-n`, however many they are. -/
theorem signature_transpose_mul_mul_of_negDef {Q : Matrix n n ℝ} (hQ : (-Q).PosDef)
    {P : Matrix n m ℝ} (hP : P.rank = Fintype.card n) :
    (Pᵀ * Q * P).signature = -(Fintype.card n : ℤ) := by
  have hs : (-(Pᵀ * Q * P)).PosSemidef := by
    have := hQ.posSemidef.conjTranspose_mul_mul_same P
    rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul] at this
  rw [signature_eq_neg_rank_of_negSemidef hs, ← hP]
  congr 2
  have h1 := LinearMap.finrank_range_add_finrank_ker (Pᵀ * Q * P).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [ker_transpose_mul_mul_of_negDef hQ P] at h1
  rw [rank, rank]
  omega

/-- A negative definite matrix has minus its size as signature. -/
theorem signature_of_negDef {Q : Matrix n n ℝ} (hQ : (-Q).PosDef) :
    Q.signature = -(Fintype.card n : ℤ) := by
  simpa using signature_transpose_mul_mul_of_negDef hQ (P := 1) rank_one

omit [DecidableEq n] in
/-- A negative definite rational matrix is negative definite as a real matrix. -/
theorem negDef_map_ratCast {Q : Matrix n n ℚ} (hQ : (-Q).PosDef) :
    (-(Q.map (Rat.cast : ℚ → ℝ))).PosDef := by
  classical
  have hH : (-(Q.map (Rat.cast : ℚ → ℝ))).IsHermitian := by
    ext i j
    have e : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
    simp [e]
  have hs : (-(Q.map (Rat.cast : ℚ → ℝ))).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
    rw [star_trivial]
    refine closure_minimal (t := {y : n → ℝ | 0 ≤ y ⬝ᵥ (-(Q.map (Rat.cast : ℚ → ℝ))) *ᵥ y}) ?_
      (isClosed_le continuous_const (by fun_prop))
      (DenseRange.piMap (fun _ : n => Rat.denseRange_cast (𝕜 := ℝ)) v)
    rintro _ ⟨r, rfl⟩
    have h := hQ.posSemidef.dotProduct_mulVec_nonneg r
    rw [star_trivial] at h
    simp only [Set.mem_ofPred_eq, dotProduct, mulVec, Pi.map, Matrix.neg_apply,
      Matrix.map_apply] at h ⊢
    exact_mod_cast h
  refine (Matrix.PosSemidef.posDef_iff_det_ne_zero hs).2 ?_
  rw [← show ((-Q).map (Rat.cast : ℚ → ℝ)) = -(Q.map Rat.cast) by ext; simp,
    show (-Q).map (Rat.cast : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix (-Q) from rfl,
    ← RingHom.map_det]
  simpa using ((isUnit_iff_isUnit_det _).1 hQ.isUnit).ne_zero

end Matrix
