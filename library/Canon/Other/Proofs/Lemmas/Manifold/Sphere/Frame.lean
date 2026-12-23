import Canon.Other.Proofs.Lemmas.Manifold.GnomonicChart
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Positive frames and positive gnomonic charts of the 2-sphere
-/

noncomputable section

open Metric Set Module Matrix
open scoped Manifold ContDiff Topology

namespace Canon

/-- The image in `ℝ³` of a tangent vector to the 2-sphere. -/
def sphereIncl (x : UnitSphere 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  differential (𝓡 2) (𝓡 3) (Subtype.val : UnitSphere 2 → EuclideanSpace ℝ (Fin 3)) x

theorem isPositiveFrame_euclidean_det {n : ℕ}
    (w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) :
    IsPositiveFrame (euclideanOrientation n) w ↔
      0 < (Matrix.of fun i j : Fin n => w (Fin.cast finrank_euclideanSpace_fin.symm j) i).det := by
  unfold euclideanOrientation
  rw [Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply]
  rfl

/-- A tangent frame of the 2-sphere is positive when, after the outward normal, it is positive in
`ℝ³`. -/
theorem isPositiveFrame_sphereTangentOrientation_two (x : UnitSphere 2)
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2)) :
    IsPositiveFrame (sphereTangentOrientation x) v ↔
      0 < (Matrix.of ![(x : EuclideanSpace ℝ (Fin 3)).ofLp,
        (sphereIncl x (v (Fin.cast finrank_euclideanSpace_fin.symm 0))).ofLp,
        (sphereIncl x (v (Fin.cast finrank_euclideanSpace_fin.symm 1))).ofLp]).det := by
  have hone : IsPositiveFrame realOrientation (fun _ => (1 : ℝ)) := by
    unfold realOrientation
    rw [Basis.isPositiveFrame_orientation, Basis.det_reindex]
    simp [Basis.det_apply, Basis.toMatrix_apply]
  obtain ⟨h, hp⟩ := preservesOrientation_sphereNormalMap x
  have hv : IsPositiveFrame (sphereTangentOrientation x) v ↔ IsPositiveFrame
      (prodOrientation realOrientation (sphereTangentOrientation x))
      (prodFrame (fun _ => (1 : ℝ)) v) := by
    rw [isPositiveFrame_prodOrientation_iff]
    exact ⟨fun hv => Or.inl ⟨hone, hv⟩,
      fun hor => hor.elim And.right fun hneg => absurd hneg.1 hone.not_neg⟩
  rw [hv, hp, isPositiveFrame_euclidean_det, ← Matrix.det_transpose]
  refine iff_of_eq (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => 0 < M.det) ?_)
  have hl : Fin.cast h (Fin.cast finrank_euclideanSpace_fin.symm 0) =
      prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2)) (Sum.inl (Fin.cast (finrank_self ℝ).symm 0)) :=
    Fin.ext (by simp [prodFrameEquiv])
  have hr : ∀ j : Fin 2, Fin.cast h (Fin.cast finrank_euclideanSpace_fin.symm j.succ) =
      prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))
        (Sum.inr (Fin.cast finrank_euclideanSpace_fin.symm j)) :=
    fun j => Fin.ext (by simp [prodFrameEquiv, add_comm])
  ext i j
  simp only [transpose_apply, Matrix.of_apply, frameMap, prodFrame, Function.comp_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [hl, Equiv.symm_apply_apply]
    simp [sphereNormalMap]
  · rw [hr, Equiv.symm_apply_apply]
    fin_cases k <;> simp [sphereNormalMap, sphereIncl]

/-- The gnomonic chart of a positively ordered orthonormal basis carries the orientation of the
sphere to the standard orientation of the plane. -/
theorem preservesOrientation_differential_gnomonicChart
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : 0 < (Matrix.of fun i => (b i).ofLp).det) {x : UnitSphere 2}
    (hx : x ∈ (gnomonicChart b).source) :
    PreservesOrientation (differential (𝓡 2) (𝓡 2) (gnomonicChart b) x).toLinearMap
      ((ManifoldOrientation.sphere 2).orient x) (euclideanOrientation 2) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hx : 0 < b.repr (x : EuclideanSpace ℝ (Fin 3)) 0 := hx
  set r := b.repr (x : EuclideanSpace ℝ (Fin 3)) with hr
  let L (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ∀ i v, L i v = b.repr v i := fun i v => rfl
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun i =>
        (r 0)⁻¹ • L i.succ + r i.succ • ((-(r 0 ^ 2)⁻¹) • L 0))
  have hg : HasFDerivAt (gnomonicMap b) D (x : EuclideanSpace ℝ (Fin 3)) := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    have h0 : HasFDerivAt (fun v => (b.repr v 0)⁻¹) ((-(r 0 ^ 2)⁻¹) • L 0)
        (x : EuclideanSpace ℝ (Fin 3)) :=
      (hasDerivAt_inv hx.ne').comp_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3))
        (L 0).hasFDerivAt
    have h1 := ((L i.succ).hasFDerivAt (x := (x : EuclideanSpace ℝ (Fin 3)))).mul h0
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    · ext v
      simp [D, hL, ← hr]
      ring
    · simp [gnomonicMap, hL, div_eq_mul_inv]
  have hd : differential (𝓡 2) (𝓡 2) (gnomonicChart b) x = D.comp (sphereIncl x) :=
    (hg.hasMFDerivAt.comp x
      ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
  refine ⟨rfl, fun v => ?_⟩
  rw [show (ManifoldOrientation.sphere 2).orient x = sphereTangentOrientation x from rfl,
    isPositiveFrame_sphereTangentOrientation_two, isPositiveFrame_euclidean_det, hd]
  set A := sphereIncl x (v (Fin.cast finrank_euclideanSpace_fin.symm 0))
  set B := sphereIncl x (v (Fin.cast finrank_euclideanSpace_fin.symm 1))
  have hkey : (Matrix.of ![(x : EuclideanSpace ℝ (Fin 3)).ofLp, A.ofLp, B.ofLp]).det =
      r 0 ^ 3 * (Matrix.of fun i j : Fin 2 => D (![A, B] j) i).det *
        (Matrix.of fun i => (b i).ofLp).det := by
    have hm : Matrix.of ![(x : EuclideanSpace ℝ (Fin 3)).ofLp, A.ofLp, B.ofLp] =
        Matrix.of ![r.ofLp, (b.repr A).ofLp, (b.repr B).ofLp] *
          Matrix.of fun i => (b i).ofLp := by
      have hs : ∀ (w : EuclideanSpace ℝ (Fin 3)) (j : Fin 3),
          w j = ∑ i, b.repr w i * b i j := fun w j => by
        conv_lhs => rw [← b.sum_repr w]
        simp
      ext i j
      fin_cases i <;> simp [Matrix.mul_apply, hr, ← hs]
    rw [hm, Matrix.det_mul]
    congr 1
    simp [Matrix.det_fin_two, Matrix.det_fin_three, D, hL]
    field_simp
    ring
  rw [hkey, mul_pos_iff_of_pos_right hb, mul_pos_iff_of_pos_left (pow_pos hx 3)]
  refine iff_of_eq (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => 0 < M.det) ?_)
  ext i j
  fin_cases j <;> rfl

end Canon

end
