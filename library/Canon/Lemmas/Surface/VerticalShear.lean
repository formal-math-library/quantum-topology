/-
The vertical shear of the plane supported in a disc.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UnitInterval

/-!
# The vertical shear supported in a disc

The map `z ↦ z + a max (0, r - ‖z - c‖) i` of the plane moves every point of the open disc of
radius `r` about `c` along its vertical line, by an amount which decreases linearly to zero
towards the boundary circle, and fixes every other point.  For `|a| < 1` it is a homeomorphism
of the plane, and the shears of amplitudes `t a`, `0 ≤ t ≤ 1`, form an isotopy from the identity
supported in the disc.  It is the local move that pushes a curve off a line which it touches,
and that separates a curve from a line along which the two run together.

## Main definitions and results

* `Surface.verticalShear c r a`: the shear of amplitude `a` supported in the disc of radius `r`
  about `c`.
* `Surface.verticalShear_re`, `Surface.verticalShear_im`: its coordinates.
* `Surface.verticalShear_of_le`: it fixes the points outside the open disc.
* `Surface.verticalShear_amplitude_injective`: at a point of the open disc, different amplitudes
  give different images.
* `Surface.verticalShear_mem_ball_iff`: for `|a| < 1` it maps the open disc onto itself.
* `Surface.exists_family_verticalShear`: for `|a| < 1`, the jointly continuous family of
  homeomorphisms `z ↦ verticalShear c r (t a) z`, `0 ≤ t ≤ 1`.
-/

open Set Metric

open scoped unitInterval

namespace Surface

/-- The *vertical shear* of amplitude `a` supported in the disc of radius `r` about `c`: the map
`z ↦ z + a max (0, r - ‖z - c‖) i` of the plane. -/
noncomputable def verticalShear (c : ℂ) (r a : ℝ) (z : ℂ) : ℂ :=
  z + ((a * max 0 (r - ‖z - c‖) : ℝ) : ℂ) * Complex.I

variable {c : ℂ} {r a : ℝ} {z : ℂ}

/-- The vertical shear keeps the real part of every point. -/
@[simp]
theorem verticalShear_re (c : ℂ) (r a : ℝ) (z : ℂ) : (verticalShear c r a z).re = z.re := by
  simp [verticalShear]

/-- The vertical shear raises the imaginary part of `z` by `a max (0, r - ‖z - c‖)`. -/
theorem verticalShear_im (c : ℂ) (r a : ℝ) (z : ℂ) :
    (verticalShear c r a z).im = z.im + a * max 0 (r - ‖z - c‖) := by
  simp [verticalShear]

/-- The vertical shear fixes every point outside the open disc. -/
theorem verticalShear_of_le (a : ℝ) (h : r ≤ ‖z - c‖) : verticalShear c r a z = z := by
  simp [verticalShear, max_eq_left (sub_nonpos.2 h)]

/-- The vertical shear fixes every point outside the open disc. -/
theorem verticalShear_of_notMem_ball (a : ℝ) (h : z ∉ ball c r) : verticalShear c r a z = z :=
  verticalShear_of_le a (by simpa [mem_ball, dist_eq_norm] using h)

/-- The vertical shear of amplitude zero is the identity. -/
@[simp]
theorem verticalShear_zero (c : ℂ) (r : ℝ) (z : ℂ) : verticalShear c r 0 z = z := by
  simp [verticalShear]

/-- At a point of the open disc the shears of different amplitudes have different images. -/
theorem verticalShear_amplitude_injective (h : ‖z - c‖ < r) :
    Function.Injective fun a : ℝ => verticalShear c r a z := by
  intro a a' haa'
  have him := congrArg Complex.im haa'
  simp only [verticalShear_im] at him
  have hpos : 0 < max 0 (r - ‖z - c‖) := lt_max_of_lt_right (sub_pos.2 h)
  exact mul_right_cancel₀ hpos.ne' (add_left_cancel him)

/-- A shear of positive amplitude moves the points of the open disc that lie on or above a
horizontal line strictly above that line. -/
theorem lt_verticalShear_im (ha : 0 < a) (h : ‖z - c‖ < r) {y : ℝ} (hy : y ≤ z.im) :
    y < (verticalShear c r a z).im := by
  rw [verticalShear_im]
  have hpos : 0 < max 0 (r - ‖z - c‖) := lt_max_of_lt_right (sub_pos.2 h)
  have := mul_pos ha hpos
  linarith

/-- The shears are jointly continuous in the amplitude and the point. -/
theorem continuous_verticalShear (c : ℂ) (r : ℝ) :
    Continuous fun q : ℝ × ℂ => verticalShear c r q.1 q.2 := by
  unfold verticalShear
  fun_prop

/-- The displacement of the vertical shear of amplitude `a` is Lipschitz with constant `|a|`. -/
theorem norm_verticalShear_sub_sub_le (c : ℂ) (r a : ℝ) (z w : ℂ) :
    ‖verticalShear c r a z - verticalShear c r a w - (z - w)‖ ≤ |a| * ‖z - w‖ := by
  have h1 : verticalShear c r a z - verticalShear c r a w - (z - w) =
      ((a * (max 0 (r - ‖z - c‖) - max 0 (r - ‖w - c‖)) : ℝ) : ℂ) * Complex.I := by
    simp only [verticalShear]
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
  have h2 : |max 0 (r - ‖z - c‖) - max 0 (r - ‖w - c‖)| ≤ |r - ‖z - c‖ - (r - ‖w - c‖)| := by
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ 0
  refine h2.trans ?_
  have h3 : r - ‖z - c‖ - (r - ‖w - c‖) = ‖w - c‖ - ‖z - c‖ := by ring
  rw [h3]
  have h4 := abs_norm_sub_norm_le (w - c) (z - c)
  have h5 : w - c - (z - c) = -(z - w) := by ring
  rwa [h5, norm_neg] at h4

/-- The vertical shear of amplitude `a` is approximated on the whole plane by the identity, with
constant `|a|`. -/
theorem approximatesLinearOn_verticalShear (c : ℂ) (r a : ℝ) :
    ApproximatesLinearOn (verticalShear c r a)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ ‖a‖₊ := by
  intro z _ w _
  simpa using norm_verticalShear_sub_sub_le c r a z w

/-- A vertical shear of amplitude less than one in absolute value is injective. -/
theorem verticalShear_injective (ha : |a| < 1) : Function.Injective (verticalShear c r a) := by
  intro z w hzw
  have h := norm_verticalShear_sub_sub_le c r a z w
  rw [hzw, sub_self, zero_sub, norm_neg] at h
  by_contra hne
  have hpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith

/-- A vertical shear of amplitude less than one in absolute value maps the open disc onto
itself. -/
theorem verticalShear_mem_ball_iff (ha : |a| < 1) :
    verticalShear c r a z ∈ ball c r ↔ z ∈ ball c r := by
  constructor
  · intro h
    by_contra hz
    rw [verticalShear_of_notMem_ball a hz] at h
    exact hz h
  · intro h
    by_contra hw
    have h1 := verticalShear_injective ha (verticalShear_of_notMem_ball a hw)
    exact hw (h1.symm ▸ h)

/-- **The vertical shear as an isotopy.**  For `|a| < 1` the shears of amplitudes `t a`,
`0 ≤ t ≤ 1`, supported in the disc of radius `r` about `c`, are homeomorphisms of the plane;
they form a jointly continuous family which starts at the identity and moves no point outside
the open disc. -/
theorem exists_family_verticalShear (c : ℂ) (r : ℝ) (ha : |a| < 1) :
    ∃ Ψ : I → ℂ ≃ₜ ℂ, Continuous (fun q : I × ℂ => Ψ q.1 q.2) ∧ Ψ 0 = Homeomorph.refl ℂ ∧
      (∀ t z, z ∉ ball c r → Ψ t z = z) ∧ ∀ t z, Ψ t z = verticalShear c r (t * a) z := by
  have hlt : ∀ t : I, ‖(t : ℝ) * a‖₊ <
      ‖((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    intro t
    have h1 : ‖((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      have : ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ →L[ℝ] ℂ) =
          ContinuousLinearMap.id ℝ ℂ := rfl
      rw [this]
      exact ContinuousLinearMap.nnnorm_id
    rw [h1, inv_one, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg t.2.1]
    calc (t : ℝ) * |a| ≤ 1 * |a| := mul_le_mul_of_nonneg_right t.2.2 (abs_nonneg a)
      _ < 1 := by rwa [one_mul]
  refine ⟨fun t => (approximatesLinearOn_verticalShear c r (t * a)).toHomeomorph _
    (Or.inr (hlt t)), ?_, ?_, fun t z hz => ?_, fun t z => rfl⟩
  · change Continuous fun q : I × ℂ => verticalShear c r (q.1 * a) q.2
    exact (continuous_verticalShear c r).comp
      (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd)
  · ext z
    change verticalShear c r ((0 : I) * a) z = z
    simp
  · exact verticalShear_of_notMem_ball _ hz

end Surface
