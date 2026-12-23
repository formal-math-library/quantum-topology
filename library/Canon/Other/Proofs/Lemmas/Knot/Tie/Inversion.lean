import Canon.Other.Proofs.Lemmas.Knot.Move
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The inversion that makes long knots

The map `(x, y, z) ↦ (-x, y, z) / |x, y, z| ^ 2` is an involution of space less the origin that
keeps the orientation. It sends the first axis to itself with the same direction, so it turns a
knot with a straight germ at the origin into a long knot.
-/

noncomputable section

open scoped ContDiff Topology
open Filter

namespace Canon.Tie

/-- The point with coordinate `s` on the first axis. -/
def axis (s : ℝ) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 s

/-- The axis is parametrised smoothly. -/
lemma contDiff_axis {n : WithTop ℕ∞} : ContDiff ℝ n axis :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [axis] <;> fun_prop

/-- The axis is parametrised by arc length. -/
@[simp] lemma norm_axis (s : ℝ) : ‖axis s‖ = |s| := by simp [axis]

/-- The axis passes through the origin at time zero. -/
@[simp] lemma axis_zero : axis 0 = 0 := by simp [axis]

/-- Scaling a point of the axis scales its coordinate. -/
lemma smul_axis (r s : ℝ) : r • axis s = axis (r * s) := by
  ext j; fin_cases j <;> simp [axis]

/-- The coordinate of a point of the axis. -/
lemma axis_injective : Function.Injective axis := fun a b h => by
  simpa [axis] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h

/-- The axis has constant velocity. -/
lemma hasDerivAt_axis (s : ℝ) : HasDerivAt axis (axis 1) s := by
  have : axis = fun t => t • axis 1 := funext fun t => by rw [smul_axis, mul_one]
  rw [this]
  simpa using (hasDerivAt_id s).smul_const (axis 1)

/-- The velocity of the axis is not zero. -/
lemma deriv_axis_ne_zero (s : ℝ) : deriv axis s ≠ 0 := by
  rw [(hasDerivAt_axis s).deriv]
  exact norm_ne_zero_iff.1 (by simp)

/-- A curve keeps its non-zero velocity under a map with a left inverse. -/
lemma deriv_comp_ne_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : E → F} {h : F → E} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g (f t))
    (hh : DifferentiableAt ℝ h (g (f t))) (hgh : ∀ᶠ s in 𝓝 t, h (g (f s)) = f s)
    (hd : deriv f t ≠ 0) : deriv (fun s => g (f s)) t ≠ 0 := fun h0 => by
  have h1 : HasDerivAt (fun s => g (f s)) 0 t := h0 ▸ (hg.comp t hf).hasDerivAt
  have h2 := hh.hasFDerivAt.comp_hasDerivAt t h1
  rw [map_zero] at h2
  exact hd ((h2.congr_of_eventuallyEq (hgh.mono fun s hs => hs.symm)).deriv)

/-- Inversion in the unit sphere followed by the reflection in the first coordinate. The origin
is sent to itself. -/
def inversion (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖x‖ ^ 2)⁻¹ • !₂[-x 0, x 1, x 2]

/-- The reflected point has the norm of the point. -/
lemma norm_reflect (x : EuclideanSpace ℝ (Fin 3)) : ‖!₂[-x 0, x 1, x 2]‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The inversion inverts the norm. -/
lemma norm_inversion (x : EuclideanSpace ℝ (Fin 3)) : ‖inversion x‖ = ‖x‖⁻¹ := by
  rw [inversion, norm_smul, norm_reflect, Real.norm_eq_abs, abs_inv, abs_pow, abs_norm]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · field_simp

/-- The inversion is an involution. -/
lemma inversion_inversion (x : EuclideanSpace ℝ (Fin 3)) : inversion (inversion x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [inversion]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    conv_lhs => rw [inversion, norm_inversion, inv_pow, inv_inv, inversion]
    ext j; fin_cases j <;> simp <;> field_simp

/-- The inversion vanishes at the origin alone. -/
lemma inversion_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) : inversion x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_inversion]
  simpa using hx

/-- The inversion is smooth away from the origin. -/
lemma contDiffAt_inversion {n : WithTop ℕ∞} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ContDiffAt ℝ n inversion x := by
  have h2 : ContDiff ℝ n fun y : EuclideanSpace ℝ (Fin 3) => !₂[-y 0, y 1, y 2] :=
    contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
  exact (((contDiff_norm_sq ℝ).contDiffAt).inv (by simpa using hx)).smul h2.contDiffAt

/-- A regular curve off the origin stays regular under the inversion. -/
lemma deriv_inversion_comp_ne_zero {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (h0 : f t ≠ 0) (hd : deriv f t ≠ 0) :
    deriv (fun s => inversion (f s)) t ≠ 0 :=
  deriv_comp_ne_zero hf ((contDiffAt_inversion h0 (n := 1)).differentiableAt (by simp))
    ((contDiffAt_inversion (inversion_ne_zero h0) (n := 1)).differentiableAt (by simp))
    (Eventually.of_forall fun _ => inversion_inversion _) hd

/-- The inversion carries a point of the axis to minus its reciprocal. -/
lemma inversion_axis (s : ℝ) : inversion (axis s) = axis (-s⁻¹) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [inversion]
  · rw [inversion, norm_axis, sq_abs]
    ext j; fin_cases j <;> simp [axis]
    field_simp

end Canon.Tie
