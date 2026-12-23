/-
The orientation of the sphere along the radial retraction.
-/
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# The radial retraction and orientations

A map into punctured space, followed by the radial retraction onto the unit sphere, preserves
orientation exactly where its value and the images of a positive frame have positive determinant.

## Main results

* `Manifold.Orientation.preservesAt_sphereRetraction_iff`.
-/

open scoped Manifold ContDiff
open Module
open Schoenflies (sphereRetraction)

noncomputable section

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The value of a map into punctured space followed by the radial retraction has the derivative
of the map, up to a factor and a multiple of the value. -/
theorem exists_mfderiv_sphereRetraction {n : ℕ} {f : M → EuclideanSpace ℝ (Fin (n + 1))} {x : M}
    (hf : MDifferentiableAt I (𝓡 (n + 1)) f x) (h0 : f x ≠ 0) (v : TangentSpace I x) :
    ∃ c : ℝ, (show EuclideanSpace ℝ (Fin (n + 1)) from mfderiv I (𝓡 (n + 1))
        (fun p => (sphereRetraction n (f p) : EuclideanSpace ℝ (Fin (n + 1)))) x v) =
      ‖f x‖⁻¹ • ((show EuclideanSpace ℝ (Fin (n + 1)) from mfderiv I (𝓡 (n + 1)) f x v) -
        c • f x) := by
  have hn : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin (n + 1)) => ‖w‖⁻¹) (f x) :=
    (differentiableAt_id.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)
  let u : EuclideanSpace ℝ (Fin (n + 1)) := mfderiv I (𝓡 (n + 1)) f x v
  let a : ℝ := fderiv ℝ (fun w : EuclideanSpace ℝ (Fin (n + 1)) => ‖w‖⁻¹) (f x) u
  have heq : (fun p => (sphereRetraction n (f p) : EuclideanSpace ℝ (Fin (n + 1)))) =ᶠ[nhds x]
      (fun w => ‖w‖⁻¹ • w) ∘ f := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with z hz
    exact Schoenflies.coe_sphereRetraction hz
  have hN : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) => ‖w‖⁻¹ • w)
      (‖f x‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) +
        (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin (n + 1)) => ‖w‖⁻¹) (f x)).smulRight (f x)) (f x) :=
    hn.hasFDerivAt.smul (hasFDerivAt_id _)
  refine ⟨-(‖f x‖ * a), ?_⟩
  rw [heq.mfderiv_eq, (hN.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv]
  show ‖f x‖⁻¹ • u + a • f x = ‖f x‖⁻¹ • (u - -(‖f x‖ * a) • f x)
  rw [neg_smul, sub_neg_eq_add, smul_add, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]

/-- A map into punctured space followed by the radial retraction onto the sphere preserves
orientation exactly where its value and the images of a positive frame have positive
determinant. -/
theorem preservesAt_sphereRetraction_iff [IsManifold I 1 M] {n : ℕ} {o : Orientation I M}
    {f : M → EuclideanSpace ℝ (Fin (n + 1))} {x : M} (h : finrank ℝ E = n)
    (hf : MDifferentiableAt I (𝓡 (n + 1)) f x) (h0 : f x ≠ 0)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    o.PreservesAt (sphereOrientation n) (fun p => sphereRetraction n (f p)) x ↔
      0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (f x) fun j => (mfderiv I (𝓡 (n + 1)) f x (b (Fin.cast h.symm j)) :
          EuclideanSpace ℝ (Fin (n + 1)))) := by
  choose c hc using exists_mfderiv_sphereRetraction hf h0
  have hret : MDifferentiableAt I (𝓡 n) (fun p => sphereRetraction n (f p)) x :=
    ((contMDiffAt_sphereRetraction h0).mdifferentiableAt (by simp)).comp x hf
  refine (preservesAt_sphere_iff_det_pos h hret b hb).trans ?_
  let u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) := fun j =>
    mfderiv I (𝓡 (n + 1)) f x (b (Fin.cast h.symm j))
  have hcols : (Fin.cons (sphereRetraction n (f x) : EuclideanSpace ℝ (Fin (n + 1))) fun j =>
      (mfderiv I (𝓡 (n + 1)) (fun p => (sphereRetraction n (f p) :
        EuclideanSpace ℝ (Fin (n + 1)))) x (b (Fin.cast h.symm j)) :
          EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
      fun i => ‖f x‖⁻¹ • (Fin.cons (f x) fun j => u j - c (b (Fin.cast h.symm j)) • f x :
        Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Schoenflies.coe_sphereRetraction h0
    · exact hc _
  have hpos : 0 < ∏ _i : Fin (n + 1), ‖f x‖⁻¹ :=
    Finset.prod_pos fun _ _ => inv_pos.2 (norm_pos_iff.2 h0)
  rw [hcols, AlternatingMap.map_smul_univ, smul_eq_mul, det_cons_sub_smul]
  exact mul_pos_iff_of_pos_left hpos

end Manifold.Orientation
