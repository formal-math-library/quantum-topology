/-
Discs in the closed half-plane: the discs bounded by a round circle, and the half disc.
-/
import Canon.Lemmas.MarkedSurface.HalfPlanePLink
import Canon.Lemmas.Topology.DiscBoundary

/-!
# Discs in the closed half-plane

Two facts about closed discs embedded in the closed half-plane
`EuclideanHalfSpace 2 = {(x₀, x₁) | 0 ≤ x₀}`, for tests about curves which do or do not bound a
disc without marked points.

* `Manifold.HalfPlane.exists_eq_center_of_image_sphere_eq`: every embedded closed disc whose
  boundary circle is the round circle of radius one about `(a, 0)` has the centre `(a, 0)` in its
  interior. So a round circle about a marked point bounds no disc whose interior is free of
  marked points.
* `Manifold.HalfPlane.disc_one_ne_origin`, `val_disc_zero_mem_Icc`: where the round discs lie.
* `Manifold.HalfPlane.halfDisc`: the closed half disc of radius one about the origin, as an
  embedding of the closed unit disc of the complex plane. Its boundary circle is the half circle
  from `south` to `north` together with the segment of the boundary line between these points
  (`image_halfDisc_sphere`), and the points `south` and `north` are not in its interior
  (`halfDisc_notMem_pair`).
-/

open Set Metric
open scoped Manifold ContDiff Real

namespace Manifold.HalfPlane

/-- Every closed disc embedded in the closed half-plane whose boundary circle is the round circle
of radius one about `(a, 0)` has the centre `(a, 0)` in its interior. -/
theorem exists_eq_center_of_image_sphere_eq (a : ℝ) (ha : 1 ≤ a)
    {e : closedBall (0 : ℂ) 1 → EuclideanHalfSpace 2} (he : Continuous e)
    (hei : Function.Injective e) (h : e '' {z | ‖(z : ℂ)‖ = 1} = range (roundCircle a ha)) :
    ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 ∧ e z = center a ha := by
  by_contra hne
  push Not at hne
  -- the vector from the centre to the point `e z`, as a complex number
  have hg : Continuous fun z : closedBall (0 : ℂ) 1 => planeEquiv.symm (e z).val - (a : ℂ) :=
    (planeEquiv.symm.continuous.comp (continuous_subtype_val.comp he)).sub continuous_const
  have hcirc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ‖planeEquiv.symm (e z).val - (a : ℂ)‖ = 1 := by
    intro z hz
    obtain ⟨w, hw⟩ : e z ∈ range (roundCircle a ha) := h ▸ mem_image_of_mem e hz
    rw [← hw, val_roundCircle, shift, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel_right,
      Circle.norm_coe]
  have h0 : ∀ z : closedBall (0 : ℂ) 1, planeEquiv.symm (e z).val - (a : ℂ) ≠ 0 := by
    intro z hz
    have h1 : e z = center a ha := by
      refine Subtype.ext ?_
      change (e z).val = shift a 0
      rw [shift, zero_add, ← sub_eq_zero.1 hz, ContinuousLinearEquiv.apply_symm_apply]
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 z.2) with hlt | heq
    · exact hne z hlt h1
    · have h2 := hcirc z heq
      rw [hz, norm_zero] at h2
      exact zero_ne_one h2
  obtain ⟨z, hz, hdir⟩ := Complex.exists_div_norm_eq_neg_of_continuous_closedBall hg h0
  have hz' : ‖((-z : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by
    rw [coe_neg_closedBall, norm_neg, hz]
  rw [hcirc z hz, hcirc (-z) hz', Complex.ofReal_one, div_one, div_one] at hdir
  have h1 : e z = e (-z) :=
    Subtype.ext (planeEquiv.symm.injective (sub_left_injective hdir))
  have h2 : (z : ℂ) = -(z : ℂ) := congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) (hei h1)
  have h3 : (z : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * h2
  rw [h3, norm_zero] at hz
  exact zero_ne_one hz

/-- The origin is not in the interior of the disc of radius one about `(1, 0)`: that disc touches
the boundary line at the origin, a point of its boundary circle. -/
theorem disc_one_ne_origin {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    disc 1 le_rfl z ≠ origin := fun h => by
  have h1 : (disc 1 le_rfl z).val 0 = 0 := by
    rw [h]
    exact val_origin_zero
  rw [val_disc, shift_apply_zero] at h1
  have h2 := Complex.abs_re_le_norm (z : ℂ)
  rw [show (z : ℂ).re = -1 by linarith] at h2
  norm_num at h2
  linarith

/-- A point of the closed disc of radius one about `(a, 0)` has first coordinate between `a - 1`
and `a + 1`. -/
theorem val_disc_zero_mem_Icc (a : ℝ) (ha : 1 ≤ a) (z : closedBall (0 : ℂ) 1) :
    (disc a ha z).val 0 ∈ Icc (a - 1) (a + 1) := by
  rw [val_disc, shift_apply_zero]
  have h := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (mem_closedBall_zero_iff.1 z.2))
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The plane point `((x + √(1 - y²)) / 2, y)` for the complex number `x + i y`: each horizontal
chord of the unit disc is squeezed onto its right half. -/
noncomputable def squeeze (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  planeEquiv (⟨(z.re + √(1 - z.im ^ 2)) / 2, z.im⟩ : ℂ)

/-- The first coordinate of the squeezed point. -/
theorem squeeze_apply_zero (z : ℂ) : squeeze z 0 = (z.re + √(1 - z.im ^ 2)) / 2 := by
  simp [squeeze, planeEquiv, Complex.orthonormalBasisOneI_repr_apply]

/-- The second coordinate of the squeezed point. -/
theorem squeeze_apply_one (z : ℂ) : squeeze z 1 = z.im := by
  simp [squeeze, planeEquiv, Complex.orthonormalBasisOneI_repr_apply]

/-- The squeezing map is continuous. -/
theorem continuous_squeeze : Continuous squeeze := by
  have h1 : Continuous fun z : ℂ => (⟨(z.re + √(1 - z.im ^ 2)) / 2, z.im⟩ : ℂ) := by
    have h2 : (fun z : ℂ => (⟨(z.re + √(1 - z.im ^ 2)) / 2, z.im⟩ : ℂ)) =
        fun z : ℂ => (((z.re + √(1 - z.im ^ 2)) / 2 : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I :=
      funext fun z => (Complex.mk_eq_add_mul_I _ _)
    rw [h2]
    fun_prop
  exact planeEquiv.continuous.comp h1

/-- On the closed unit disc, the real part is bounded by the half length of the horizontal
chord. -/
theorem abs_re_le_sqrt {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.re| ≤ √(1 - z.im ^ 2) := by
  apply Real.abs_le_sqrt
  have h1 := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at h1
  nlinarith [norm_nonneg z]

/-- On the unit circle, the half length of the horizontal chord is the absolute value of the real
part. -/
theorem sqrt_eq_abs_re {z : ℂ} (hz : ‖z‖ = 1) : √(1 - z.im ^ 2) = |z.re| := by
  have h1 := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply, hz] at h1
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  linarith

/-- The squeezed points of the closed unit disc lie in the closed half-plane. -/
theorem squeeze_apply_zero_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ squeeze z 0 := by
  rw [squeeze_apply_zero]
  linarith [(abs_le.1 (abs_re_le_sqrt hz)).1]

/-- The closed half disc of radius one about the origin of the closed half-plane, as a map of the
closed unit disc of the complex plane: `x + i y ↦ ((x + √(1 - y²)) / 2, y)`. -/
noncomputable def halfDisc (z : closedBall (0 : ℂ) 1) : EuclideanHalfSpace 2 :=
  ⟨squeeze (z : ℂ), squeeze_apply_zero_nonneg (mem_closedBall_zero_iff.1 z.2)⟩

/-- The plane point under a point of the half disc. -/
theorem val_halfDisc (z : closedBall (0 : ℂ) 1) : (halfDisc z).val = squeeze (z : ℂ) :=
  rfl

/-- The half disc is a topological embedding of the closed unit disc into the half-plane. -/
theorem isEmbedding_halfDisc : Topology.IsEmbedding halfDisc := by
  have hcont : Continuous halfDisc :=
    (continuous_squeeze.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective halfDisc := fun z w h => by
    have h0 : squeeze (z : ℂ) 0 = squeeze (w : ℂ) 0 :=
      congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) h
    have h1 : squeeze (z : ℂ) 1 = squeeze (w : ℂ) 1 :=
      congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) h
    rw [squeeze_apply_one, squeeze_apply_one] at h1
    rw [squeeze_apply_zero, squeeze_apply_zero, h1] at h0
    exact Subtype.ext (Complex.ext (by linarith) h1)
  have : T2Space (EuclideanHalfSpace 2) := t2Space
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- A complex number whose real and imaginary parts have squares adding up to one has norm
one. -/
theorem norm_eq_one_of_sq_add_sq {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  have h1 := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 (by rw [← h1, ← h]; ring)

/-- The boundary circle of the half disc is the half circle from `south` to `north` together with
the segment of the boundary line between them. -/
theorem image_halfDisc_sphere :
    halfDisc '' {z | ‖(z : ℂ)‖ = 1} = range semicircle ∪ range boundarySegment := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖(z : ℂ)‖ = 1 := hz
    have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h1 := Complex.normSq_eq_norm_sq (z : ℂ)
      rw [Complex.normSq_apply, hz'] at h1
      linarith
    have hsqrt := sqrt_eq_abs_re hz'
    have him1 : -1 ≤ (z : ℂ).im := by nlinarith [sq_nonneg (z : ℂ).re]
    have him2 : (z : ℂ).im ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).re]
    rcases le_total 0 (z : ℂ).re with hre | hre
    · left
      have hmul : π * (Real.arccos (-(z : ℂ).im) / π) = Real.arccos (-(z : ℂ).im) := by
        field_simp
      refine ⟨⟨Real.arccos (-(z : ℂ).im) / π, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        by rw [div_le_one Real.pi_pos]; exact Real.arccos_le_pi _⟩, Subtype.ext ?_⟩
      change semicirclePath (Real.arccos (-(z : ℂ).im) / π) = squeeze (z : ℂ)
      ext i
      fin_cases i
      · change semicirclePath _ 0 = squeeze (z : ℂ) 0
        rw [semicirclePath_apply_zero, squeeze_apply_zero, hmul, Real.sin_arccos, neg_sq, hsqrt,
          abs_of_nonneg hre]
        ring
      · change semicirclePath _ 1 = squeeze (z : ℂ) 1
        rw [semicirclePath_apply_one, squeeze_apply_one, hmul,
          Real.cos_arccos (by linarith) (by linarith), neg_neg]
    · right
      refine ⟨⟨((z : ℂ).im + 1) / 2, by linarith, by linarith⟩, Subtype.ext ?_⟩
      change boundaryPath (((z : ℂ).im + 1) / 2) = squeeze (z : ℂ)
      ext i
      fin_cases i
      · change boundaryPath _ 0 = squeeze (z : ℂ) 0
        rw [boundaryPath_apply_zero, squeeze_apply_zero, hsqrt, abs_of_nonpos hre]
        ring
      · change boundaryPath _ 1 = squeeze (z : ℂ) 1
        rw [squeeze_apply_one]
        simp [boundaryPath]
        ring
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · have hsin : 0 ≤ Real.sin (π * t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
          (by nlinarith [Real.pi_pos, t.2.2])
      have hnorm : ‖(⟨Real.sin (π * t), -Real.cos (π * t)⟩ : ℂ)‖ = 1 :=
        norm_eq_one_of_sq_add_sq (by
          change Real.sin (π * t) ^ 2 + (-Real.cos (π * t)) ^ 2 = 1
          rw [neg_sq, Real.sin_sq_add_cos_sq])
      refine ⟨⟨(⟨Real.sin (π * t), -Real.cos (π * t)⟩ : ℂ), mem_closedBall_zero_iff.2 hnorm.le⟩,
        hnorm, Subtype.ext ?_⟩
      change squeeze (⟨Real.sin (π * t), -Real.cos (π * t)⟩ : ℂ) = semicirclePath t
      ext i
      fin_cases i
      · change squeeze _ 0 = semicirclePath t 0
        rw [squeeze_apply_zero, semicirclePath_apply_zero, sqrt_eq_abs_re hnorm]
        change (Real.sin (π * t) + |Real.sin (π * t)|) / 2 = _
        rw [abs_of_nonneg hsin]
        ring
      · change squeeze _ 1 = semicirclePath t 1
        rw [squeeze_apply_one, semicirclePath_apply_one]
    · have hy1 : -1 ≤ 2 * (t : ℝ) - 1 := by linarith [t.2.1]
      have hy2 : 2 * (t : ℝ) - 1 ≤ 1 := by linarith [t.2.2]
      have hnn : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith
      have hnorm : ‖(⟨-√(1 - (2 * (t : ℝ) - 1) ^ 2), 2 * (t : ℝ) - 1⟩ : ℂ)‖ = 1 :=
        norm_eq_one_of_sq_add_sq (by
          change (-√(1 - (2 * (t : ℝ) - 1) ^ 2)) ^ 2 + (2 * (t : ℝ) - 1) ^ 2 = 1
          rw [neg_sq, Real.sq_sqrt hnn]
          ring)
      refine ⟨⟨(⟨-√(1 - (2 * (t : ℝ) - 1) ^ 2), 2 * (t : ℝ) - 1⟩ : ℂ),
        mem_closedBall_zero_iff.2 hnorm.le⟩, hnorm, Subtype.ext ?_⟩
      change squeeze (⟨-√(1 - (2 * (t : ℝ) - 1) ^ 2), 2 * (t : ℝ) - 1⟩ : ℂ) = boundaryPath t
      ext i
      fin_cases i
      · change squeeze _ 0 = boundaryPath t 0
        rw [squeeze_apply_zero, boundaryPath_apply_zero]
        change (-√(1 - (2 * (t : ℝ) - 1) ^ 2) + √(1 - (2 * (t : ℝ) - 1) ^ 2)) / 2 = 0
        ring
      · change squeeze _ 1 = boundaryPath t 1
        rw [squeeze_apply_one]
        simp [boundaryPath]

/-- The points `south` and `north` are not in the interior of the half disc. -/
theorem halfDisc_notMem_pair {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    halfDisc z ∉ ({south, north} : Set (EuclideanHalfSpace 2)) := by
  have hval : (halfDisc z).val 1 = (z : ℂ).im := squeeze_apply_one _
  have him := Complex.abs_im_le_norm (z : ℂ)
  rintro (h | h)
  · rw [h] at hval
    simp [south] at hval
    rw [← hval] at him
    norm_num at him
    linarith
  · rw [h] at hval
    simp [north] at hval
    rw [← hval] at him
    norm_num at him
    linarith

end Manifold.HalfPlane
