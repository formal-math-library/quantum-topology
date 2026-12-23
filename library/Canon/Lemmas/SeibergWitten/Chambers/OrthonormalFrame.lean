/-
Frames orthonormal for a given metric with the orientation of a given global frame.
-/
import Canon.Lemmas.Matrix.SmoothSqrt
import Canon.Lemmas.SeibergWitten.Reduction.Main
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Orthonormal frames of a metric

On a manifold with a global frame every smooth metric has a global orthonormal frame with the
same orientation: the given frame moved by the inverse square root of its Gram matrix.

## Main results

* `SeibergWitten.exists_orthonormal_frame_orientation`: the orthonormal frame.
-/

open Set Manifold Module Bundle
open scoped Manifold ContDiff Matrix

noncomputable section

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [IsManifold I ∞ M] in
/-- The inverse of a smooth field of matrices with non-zero determinant is smooth. -/
theorem contMDiff_inv_apply {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => A x i j) (hdet : ∀ x, (A x).det ≠ 0) (i j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => (A x)⁻¹ i j := by
  let ι : (Fin 3 → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun a => Matrix.of a
  have hd : ContDiff ℝ ∞ fun a => (ι a).det := by
    simp only [ι, Matrix.det_fin_three, Matrix.of_apply]
    fun_prop
  have hadj : ContDiff ℝ ∞ fun a => (ι a).adjugate i j := by
    fin_cases i <;> fin_cases j <;>
      simp [ι, Matrix.adjugate_fin_three] <;> fun_prop
  have hs : ContMDiff I 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ fun x a b => A x a b :=
    contMDiff_pi_space.2 fun a => contMDiff_pi_space.2 fun b => hA a b
  have h : (fun x => (A x)⁻¹ i j) =
      fun x => ((fun a => (ι a).det⁻¹ * (ι a).adjugate i j) fun a b => A x a b) := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    rfl
  rw [h]
  intro x
  exact ContDiffAt.comp_contMDiffAt (f := fun y a b => A y a b)
    ((hd.contDiffAt.inv (hdet x)).mul hadj.contDiffAt) (hs x)

/-- **An orthonormal frame of the same orientation.** -/
theorem exists_orthonormal_frame_orientation
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    ∃ (e' : Fin 3 → (x : M) → TangentSpace I x)
      (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ),
      (∀ x i j, g.inner x (e' i x) (e' j x) = if i = j then 1 else 0) ∧
      ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
          (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
  set G : M → Matrix (Fin 3) (Fin 3) ℝ := fun x => Matrix.of fun i j => g.inner x (e i x) (e j x)
  have hGs : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => G x i j) univ := fun i j => by
    let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    exact (contMDiff_totalSpace_of_isLocalFrameOn he i).contMDiffOn.inner_bundle
      (contMDiff_totalSpace_of_isLocalFrameOn he j).contMDiffOn
  have hGv : ∀ x (v : Fin 3 → ℝ), v ⬝ᵥ G x *ᵥ v =
      g.inner x (∑ i, v i • e i x) (∑ j, v j • e j x) := fun x v => by
    simp only [G, dotProduct, Matrix.mulVec, Matrix.of_apply, map_sum, map_smul,
      sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [g.symm x]
      ring
  have hG : ∀ x ∈ univ, (G x).PosDef := fun x _ => by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i j => by simpa [G] using g.symm x (e j x) (e i x)) fun v hv => ?_
    rw [star_trivial, hGv]
    refine g.pos x _ fun h0 => hv ?_
    exact funext (Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ x)) v h0)
  obtain ⟨P, hP, hPG⟩ := Matrix.exists_contMDiffOn_sqrt hGs hG
  have hdet : ∀ x, 0 < (P x).det := fun x => (hPG x (mem_univ x)).1.det_pos
  have hQ : ∀ x, 0 < ((P x)⁻¹).det := fun x => by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (hdet x)
  have he' := isLocalFrameOn_sum_smul he (P := fun x => (P x)⁻¹)
    (contMDiff_inv_apply (fun i j => contMDiffOn_univ.1 (hP i j)) fun x => (hdet x).ne')
    fun x => (hQ x).ne'.isUnit
  refine ⟨_, he', fun x i j => ?_, fun x => ?_⟩
  · have hu : IsUnit (P x).det := (hdet x).ne'.isUnit
    have hsym : ((P x)⁻¹)ᵀ = (P x)⁻¹ := by
      simpa using (hPG x (mem_univ x)).1.inv.isHermitian.eq
    have h : ((P x)⁻¹ * G x * ((P x)⁻¹)ᵀ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      rw [hsym, ← (hPG x (mem_univ x)).2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
        Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]
    rw [Matrix.one_apply] at h
    rw [← h]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, G, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · refine (((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm).trans (ho x)
    rw [Basis.det_reindex]
    refine lt_of_lt_of_eq (hQ x) ?_
    rw [Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply, Function.comp_apply,
      Basis.reindex_apply, Equiv.symm_apply_apply, IsLocalFrameOn.toBasisAt_coe]
    simp only [← IsLocalFrameOn.toBasisAt_coe he (mem_univ x), map_sum, map_smul,
      Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

end SeibergWitten
