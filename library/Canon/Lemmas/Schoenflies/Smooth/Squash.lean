/-
The radial squash of the punctured space onto an open shell.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-!
# The radial squash

For `b > 1` the map `Schoenflies.squash b` moves every point `z ≠ 0` of a real inner product
space along its ray to the distance `(b ‖z‖ + 1) / (‖z‖ + b)` from the origin.  It is a smooth
embedding of the punctured space into the open shell `b⁻¹ < ‖w‖ < b`, with invertible
derivative and left inverse `Schoenflies.unsquash b`, and it fixes the unit sphere pointwise.
So it turns a smooth embedding of a thin neighbourhood of the unit sphere into a smooth
embedding of the punctured space with the same image of the unit sphere.

## Main definitions and results

* `Schoenflies.squash`, `Schoenflies.unsquash`: the map and its inverse.
* `Schoenflies.contDiffOn_squash`, `Schoenflies.injOn_squash`, `Schoenflies.squash_mem_shell`,
  `Schoenflies.det_fderiv_squash_ne_zero`: the squash is a smooth embedding of the punctured
  space into the shell with invertible derivative.
* `Schoenflies.squash_squash`, `Schoenflies.det_fderiv_squash_pos`: squashing twice is squashing
  once with another parameter; hence the Jacobian determinant is positive on the unit sphere.
* `Schoenflies.det_fderiv_ne_zero_of_eventually_leftInverse`: a differentiable map with a
  differentiable local left inverse has invertible derivative;
  `Schoenflies.det_fderiv_comp_ne_zero`: so has a composition of maps with invertible
  derivatives.
-/

open Set Metric Topology Filter
open scoped ContDiff

namespace Schoenflies

section LeftInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map that is differentiable at a point and has there a differentiable local left inverse
has a derivative of nonzero determinant. -/
theorem det_fderiv_ne_zero_of_eventually_leftInverse {f g : E → E} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z))
    (h : ∀ᶠ x in 𝓝 z, g (f x) = x) : (fderiv ℝ f z).det ≠ 0 := by
  have h1 : fderiv ℝ (g ∘ f) z = (fderiv ℝ g (f z)).comp (fderiv ℝ f z) := fderiv_comp z hg hf
  have h2 : fderiv ℝ (g ∘ f) z = ContinuousLinearMap.id ℝ E := by
    have : g ∘ f =ᶠ[𝓝 z] id := h
    rw [this.fderiv_eq, fderiv_id]
  have h3 : (fderiv ℝ g (f z)).det * (fderiv ℝ f z).det = 1 := by
    have := congrArg ContinuousLinearMap.det (h1.symm.trans h2)
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this
  intro h0
  rw [h0, mul_zero] at h3
  exact zero_ne_one h3

/-- The composition of two differentiable maps with invertible derivatives has an invertible
derivative. -/
theorem det_fderiv_comp_ne_zero {f g : E → E} {z : E} (hg : DifferentiableAt ℝ g (f z))
    (hf : DifferentiableAt ℝ f z) (h1 : (fderiv ℝ g (f z)).det ≠ 0)
    (h2 : (fderiv ℝ f z).det ≠ 0) : (fderiv ℝ (g ∘ f) z).det ≠ 0 := by
  rw [fderiv_comp z hg hf, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]
  exact mul_ne_zero h1 h2

end LeftInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial squash with parameter `b`: the point `z` is moved along its ray from the origin
to the distance `(b ‖z‖ + 1) / (‖z‖ + b)`.  The origin is fixed. -/
noncomputable def squash (b : ℝ) (z : E) : E :=
  ((b * ‖z‖ + 1) / ((‖z‖ + b) * ‖z‖)) • z

/-- The inverse of the radial squash on the shell `b⁻¹ < ‖w‖ < b`: the point `w` is moved along
its ray from the origin to the distance `(b ‖w‖ - 1) / (b - ‖w‖)`. -/
noncomputable def unsquash (b : ℝ) (w : E) : E :=
  ((b * ‖w‖ - 1) / ((b - ‖w‖) * ‖w‖)) • w

/-- The distance from the origin of the squash of a point. -/
theorem norm_squash {b : ℝ} (hb : 0 < b) {z : E} (hz : z ≠ 0) :
    ‖squash b z‖ = (b * ‖z‖ + 1) / (‖z‖ + b) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [squash, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

/-- The squash of a nonzero point lies in the open shell. -/
theorem squash_mem_shell {b : ℝ} (hb : 1 < b) {z : E} (hz : z ≠ 0) :
    b⁻¹ < ‖squash b z‖ ∧ ‖squash b z‖ < b := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [norm_squash hb0 hz]
  constructor
  · rw [inv_eq_one_div, div_lt_div_iff₀ hb0 (by positivity)]
    nlinarith [mul_pos (show (0 : ℝ) < b ^ 2 - 1 by nlinarith) hr]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- The squash of a nonzero point is not zero. -/
theorem squash_ne_zero {b : ℝ} (hb : 1 < b) {z : E} (hz : z ≠ 0) : squash b z ≠ 0 := by
  have h := (squash_mem_shell hb hz).1
  have hb0 : 0 < b⁻¹ := inv_pos.2 (zero_lt_one.trans hb)
  exact norm_pos_iff.1 (hb0.trans h)

/-- The squash fixes the unit sphere. -/
theorem squash_of_norm_eq_one {b : ℝ} (hb : 0 < b) {z : E} (hz : ‖z‖ = 1) : squash b z = z := by
  have h : (b * 1 + 1) / ((1 + b) * 1) = (1 : ℝ) := by
    field_simp
    ring
  rw [squash, hz, h, one_smul]

/-- The inverse squash undoes the squash off the origin. -/
theorem unsquash_squash {b : ℝ} (hb : 1 < b) {z : E} (hz : z ≠ 0) :
    unsquash b (squash b z) = z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hs := norm_squash hb0 hz
  have h1 : b * ((b * ‖z‖ + 1) / (‖z‖ + b)) - 1 = (b ^ 2 - 1) * ‖z‖ / (‖z‖ + b) := by
    field_simp
    ring
  have h2 : b - (b * ‖z‖ + 1) / (‖z‖ + b) = (b ^ 2 - 1) / (‖z‖ + b) := by
    field_simp
    ring
  have hb2 : 0 < b ^ 2 - 1 := by nlinarith
  rw [unsquash, hs, h1, h2, squash, smul_smul]
  have h3 : (b ^ 2 - 1) * ‖z‖ / (‖z‖ + b) /
      ((b ^ 2 - 1) / (‖z‖ + b) * ((b * ‖z‖ + 1) / (‖z‖ + b))) *
        ((b * ‖z‖ + 1) / ((‖z‖ + b) * ‖z‖)) = 1 := by
    field_simp
  rw [h3, one_smul]

/-- The squash is injective off the origin. -/
theorem injOn_squash {b : ℝ} (hb : 1 < b) : InjOn (squash b : E → E) {0}ᶜ := by
  intro z hz z' hz' h
  rw [← unsquash_squash hb hz, ← unsquash_squash hb hz', h]

/-- The squash is smooth off the origin. -/
theorem contDiffOn_squash {b : ℝ} (hb : 0 < b) : ContDiffOn ℝ ∞ (squash b : E → E) {0}ᶜ := by
  intro z hz
  have hz' : z ≠ 0 := hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz'
  have hn : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) z := contDiffAt_norm ℝ hz'
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.smul ?_ contDiffAt_id
  exact ((contDiffAt_const.mul hn).add contDiffAt_const).div
    ((hn.add contDiffAt_const).mul hn) (by positivity)

/-- The inverse squash is smooth on the open shell. -/
theorem contDiffOn_unsquash (b : ℝ) :
    ContDiffOn ℝ ∞ (unsquash b : E → E) {w | b⁻¹ < ‖w‖ ∧ ‖w‖ < b} := by
  rintro w ⟨h1, h2⟩
  have hb0 : 0 < b := (norm_nonneg w).trans_lt h2
  have hs : 0 < ‖w‖ := (inv_pos.2 hb0).trans h1
  have h4 : 0 < b - ‖w‖ := by linarith
  have hn : ContDiffAt ℝ ∞ (fun w : E => ‖w‖) w := contDiffAt_norm ℝ (norm_pos_iff.1 hs)
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.smul ?_ contDiffAt_id
  exact ((contDiffAt_const.mul hn).sub contDiffAt_const).div
    ((contDiffAt_const.sub hn).mul hn) (by positivity)

omit [InnerProductSpace ℝ E] in
/-- The open shell is open. -/
theorem isOpen_shell (a b : ℝ) : IsOpen {w : E | a < ‖w‖ ∧ ‖w‖ < b} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The derivative of the squash at a nonzero point is invertible. -/
theorem det_fderiv_squash_ne_zero {b : ℝ} (hb : 1 < b) {z : E} (hz : z ≠ 0) :
    (fderiv ℝ (squash b : E → E) z).det ≠ 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hopen : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  refine det_fderiv_ne_zero_of_eventually_leftInverse (g := unsquash b) ?_ ?_ ?_
  · exact ((contDiffOn_squash hb0).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  · exact ((contDiffOn_unsquash b).contDiffAt ((isOpen_shell _ _).mem_nhds
      (squash_mem_shell hb hz))).differentiableAt (by simp)
  · filter_upwards [hopen.mem_nhds hz] with x hx using unsquash_squash hb hx

/-- A nonzero point is within `|‖w‖ - ρ|` of the sphere of radius `ρ > 0` about the origin. -/
theorem exists_mem_sphere_dist_eq {w : E} (hw : w ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s ∈ sphere (0 : E) ρ, dist w s = |‖w‖ - ρ| := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine ⟨(ρ / ‖w‖) • w, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  · have h : w - (ρ / ‖w‖) • w = ((‖w‖ - ρ) / ‖w‖) • w := by
      rw [sub_div, div_self hr.ne', sub_smul, one_smul]
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_div, abs_norm]
    field_simp

/-- Squashing twice with parameter `b` is squashing once with parameter `(b ^ 2 + 1) / (2 b)`. -/
theorem squash_squash {b : ℝ} (hb : 1 < b) {z : E} (hz : z ≠ 0) :
    squash b (squash b z) = squash ((b ^ 2 + 1) / (2 * b)) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hs := norm_squash hb0 hz
  have h1 : b * ((b * ‖z‖ + 1) / (‖z‖ + b)) + 1 = ((b ^ 2 + 1) * ‖z‖ + 2 * b) / (‖z‖ + b) := by
    field_simp
    ring
  have h2 : (b * ‖z‖ + 1) / (‖z‖ + b) + b = (2 * b * ‖z‖ + (b ^ 2 + 1)) / (‖z‖ + b) := by
    field_simp
    ring
  have h3 : ((b ^ 2 + 1) * ‖z‖ + 2 * b) / (‖z‖ + b) /
      ((2 * b * ‖z‖ + (b ^ 2 + 1)) / (‖z‖ + b) * ((b * ‖z‖ + 1) / (‖z‖ + b))) *
        ((b * ‖z‖ + 1) / ((‖z‖ + b) * ‖z‖)) =
      ((b ^ 2 + 1) / (2 * b) * ‖z‖ + 1) / ((‖z‖ + (b ^ 2 + 1) / (2 * b)) * ‖z‖) := by
    field_simp
  rw [squash, hs, h1, h2]
  conv_lhs => rw [squash, smul_smul, h3]
  rfl

/-- The Jacobian determinant of the squash is positive at the points of the unit sphere, which
it fixes: the squash is the square of another squash. -/
theorem det_fderiv_squash_pos [FiniteDimensional ℝ E] {b : ℝ} (hb : 1 < b) {z : E}
    (hz : ‖z‖ = 1) : 0 < (fderiv ℝ (squash b : E → E) z).det := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ zero_lt_one)
  have hopen : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hsq : 0 < b ^ 2 - 1 := by nlinarith
  set c : ℝ := b + Real.sqrt (b ^ 2 - 1) with hc
  have hc1 : 1 < c := by
    have := Real.sqrt_pos.2 hsq
    linarith
  have hc0 : 0 < c := zero_lt_one.trans hc1
  have hcb : (c ^ 2 + 1) / (2 * c) = b := by
    have h1 : Real.sqrt (b ^ 2 - 1) ^ 2 = b ^ 2 - 1 := Real.sq_sqrt hsq.le
    rw [div_eq_iff (by positivity), hc]
    nlinarith
  have hd : DifferentiableAt ℝ (squash c : E → E) z :=
    ((contDiffOn_squash hc0).contDiffAt (hopen.mem_nhds hz0)).differentiableAt (by simp)
  have hfix : squash c z = z := squash_of_norm_eq_one hc0 hz
  have heq : (squash b : E → E) =ᶠ[𝓝 z] squash c ∘ squash c := by
    filter_upwards [hopen.mem_nhds hz0] with x hx
    rw [Function.comp_apply, squash_squash hc1 hx, hcb]
  have hd' : DifferentiableAt ℝ (squash c : E → E) (squash c z) := by rwa [hfix]
  rw [heq.fderiv_eq, fderiv_comp z hd' hd, hfix, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_self_pos.2 (det_fderiv_squash_ne_zero hc1 hz0)

end Schoenflies
