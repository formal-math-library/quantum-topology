/-
The spin structures of the Lie framings of flat tori.
-/
import Canon.Manifold.RigidSpinStructure
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Matrix.DetPosBlock
import Canon.Lemmas.Matrix.DetPosRotation
import Canon.Lemmas.SpinTQFT.Rigid.MatrixSign
import Canon.Lemmas.SpinTQFT.Rigid.Transport

/-!
# The Lie spin structures of tori

The tangent spaces of the torus `ℝᵈ / ℤᵈ` are `ℝᵈ`, so a frame is a matrix of positive
determinant; for `d = 2`, with a first coordinate put before it, of size three.  The
sign of the paths of these matrices is a spin structure in rigid form on the torus, the one of
the translation invariant framing.

## Main definitions

* `Manifold.FlatTorus.frameMatrix`: the matrix of a frame in the standard basis.

## Main results

* `Manifold.FlatTorus.nonempty_rigidSpinStructure`, `nonempty_rigidSpinStructure_three`
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- The standard basis of `ℝᵈ`, indexed as the vectors of a frame of the torus. -/
def frameBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm)

/-- The matrix of the vectors of a frame of the torus in the standard basis. -/
def vectorsMatrix (p : OrientedFrameBundle (FlatTorus.orientation d)) :
    Matrix (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ :=
  frameBasis.toMatrix fun k => ((p.1.2 k).2 : EuclideanSpace ℝ (Fin d))

/-- The vectors of a frame of the torus have a positive determinant. -/
theorem det_vectorsMatrix_pos (p : OrientedFrameBundle (FlatTorus.orientation d)) :
    0 < (vectorsMatrix p).det := by
  obtain ⟨b, hb, hv⟩ := p.2
  have hvec : (fun k => ((p.1.2 k).2 : EuclideanSpace ℝ (Fin d))) =
      fun k => (b k : EuclideanSpace ℝ (Fin d)) := funext fun k => by rw [hv k]
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ (EuclideanSpace ℝ (Fin d)) := b
  have hvec' : (fun k => ((p.1.2 k).2 : EuclideanSpace ℝ (Fin d))) = b' := hvec
  have ho : frameBasis.orientation = b'.orientation := by
    rw [frameBasis, Basis.orientation_reindex]
    exact hb.symm
  show 0 < (frameBasis.toMatrix _).det
  rw [hvec', ← Basis.det_apply]
  exact (Basis.orientation_eq_iff_det_pos frameBasis b').1 ho

/-- The matrix of a frame depends continuously on the frame. -/
theorem continuous_vectorsMatrix : Continuous (vectorsMatrix (d := d)) := by
  refine continuous_pi fun a => continuous_pi fun k => ?_
  exact (LinearMap.continuous_of_finiteDimensional (frameBasis.coord a)).comp
    (continuous_tangentBundle_snd.comp
      ((continuous_apply k).comp (continuous_snd.comp continuous_subtype_val)))

/-- The frame changed by a matrix has the product of the matrices. -/
theorem vectorsMatrix_frameOfMatrix (p : OrientedFrameBundle (FlatTorus.orientation d))
    (A : ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))))) :
    vectorsMatrix (OrientedFrameBundle.frameOfMatrix p A) = vectorsMatrix p * A.1 := by
  ext a k
  rw [Matrix.mul_apply]
  have key : ∀ (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
      (c : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ),
      frameBasis.repr (∑ l, c l • v l) a = ∑ l, frameBasis.repr (v l) a * c l := fun v c => by
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  exact key (fun l => (p.1.2 l).2) fun l => (A.1 : Matrix _ _ ℝ) l k

/-- The index of the block of the vectors of a frame. -/
def blockIndex : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 :=
  finCongr finrank_euclideanSpace_fin

/-- The matrix of size three of a frame: the matrix of its vectors as the lower right block. -/
def frameMatrix : C(OrientedFrameBundle (FlatTorus.orientation 2), ↥(Matrix.DetPos (Fin 3))) where
  toFun p := ⟨Matrix.succBlock ((vectorsMatrix p).submatrix blockIndex.symm blockIndex.symm), by
    refine Set.mem_ofPred_eq ▸ ?_
    rw [Matrix.det_succBlock, Matrix.det_submatrix_equiv_self]
    exact det_vectorsMatrix_pos p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Matrix.continuous_succBlock.comp ?_) _
    exact continuous_vectorsMatrix.matrix_submatrix _ _

/-- A turn of a frame is a turn of the matrix. -/
theorem frameMatrix_rotationLoop (p : OrientedFrameBundle (FlatTorus.orientation 2))
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (h : i ≠ j) (z : Circle) :
    frameMatrix (OrientedFrameBundle.rotationLoop p i j h z) =
      frameMatrix p * Matrix.rotationLoop (blockIndex i).succ (blockIndex j).succ
        (fun e => h (blockIndex.injective (Fin.succ_injective _ e))) z := by
  rw [← OrientedFrameBundle.frameOfMatrix_rotationLoop]
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  rw [Matrix.DetPos.coe_mul]
  show Matrix.succBlock ((vectorsMatrix (OrientedFrameBundle.frameOfMatrix p _)).submatrix
      blockIndex.symm blockIndex.symm) a b =
    (Matrix.succBlock ((vectorsMatrix p).submatrix blockIndex.symm blockIndex.symm) *
      Matrix.planeRotation (blockIndex i).succ (blockIndex j).succ (z : ℂ)) a b
  rw [vectorsMatrix_frameOfMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  have hj : ∀ l, (blockIndex i).succ = Fin.succ l ↔ i = blockIndex.symm l := fun l => by
    rw [Fin.succ_inj]
    exact Equiv.eq_symm_apply _ |>.symm
  have hk : ∀ l, (blockIndex j).succ = Fin.succ l ↔ j = blockIndex.symm l := fun l => by
    rw [Fin.succ_inj]
    exact Equiv.eq_symm_apply _ |>.symm
  refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
  · simp [Matrix.planeRotation_apply, (Fin.succ_ne_zero _).symm]
  · simp [Matrix.planeRotation_apply, (Fin.succ_ne_zero _).symm]
  · simp [Matrix.planeRotation_apply, Fin.succ_ne_zero]
  · simp only [Matrix.succBlock_succ_succ, Matrix.succBlock_succ_zero, zero_mul, zero_add,
      Matrix.submatrix_apply, Matrix.mul_apply]
    refine (Equiv.sum_comp blockIndex.symm _).symm.trans (Finset.sum_congr rfl fun l _ => ?_)
    refine congrArg _ ?_
    show Matrix.planeRotation i j (z : ℂ) (blockIndex.symm l) (blockIndex.symm b') = _
    simp only [Matrix.planeRotation_apply, eq_comm (a := Fin.succ l), hj, hk, Fin.succ_inj,
      eq_comm (a := blockIndex.symm l), Equiv.apply_eq_iff_eq]

/-- **The torus has a spin structure in rigid form**, that of its translation invariant
framing. -/
theorem nonempty_rigidSpinStructure :
    Nonempty (RigidSpinStructure (FlatTorus.orientation 2)) := by
  obtain ⟨τ, hτ, -⟩ := Matrix.exists_transport_detPos (n := 3) rfl
  refine ⟨.ofTransport (τ.comap frameMatrix) fun p i j h =>
    (τ.toFun_congr _ _ fun t => ?_).trans
      (hτ (frameMatrix p) (blockIndex i).succ (blockIndex j).succ
        fun e => h (blockIndex.injective (Fin.succ_injective _ e)))⟩
  exact frameMatrix_rotationLoop p i j h _

/-- The matrix of the vectors of a frame, in the matrices of positive determinant. -/
def positiveMatrix : C(OrientedFrameBundle (FlatTorus.orientation d),
    ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))))) where
  toFun p := ⟨vectorsMatrix p, det_vectorsMatrix_pos p⟩
  continuous_toFun := continuous_vectorsMatrix.subtype_mk _

/-- **The three-torus has a spin structure in rigid form**, that of its translation invariant
framing. -/
theorem nonempty_rigidSpinStructure_three :
    Nonempty (RigidSpinStructure (FlatTorus.orientation 3)) := by
  obtain ⟨τ, hτ, -⟩ := Matrix.exists_transport_detPos
    (n := finrank ℝ (EuclideanSpace ℝ (Fin 3))) finrank_euclideanSpace_fin
  refine ⟨.ofTransport (τ.comap positiveMatrix) fun p i j h =>
    (τ.toFun_congr _ _ fun t => ?_).trans (hτ (positiveMatrix p) i j h)⟩
  show positiveMatrix (OrientedFrameBundle.rotationLoop p i j h _) = _
  rw [← OrientedFrameBundle.frameOfMatrix_rotationLoop]
  refine Subtype.ext ?_
  show vectorsMatrix (OrientedFrameBundle.frameOfMatrix p _) = vectorsMatrix p * _
  exact vectorsMatrix_frameOfMatrix p _

end Manifold.FlatTorus

end
