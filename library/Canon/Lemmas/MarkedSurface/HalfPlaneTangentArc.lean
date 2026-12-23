/-
A closed arc in the closed half-plane which bounds a disc, and the round discs of the half-plane.
-/
import Canon.Lemmas.MarkedSurface.HalfPlaneArcs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The tangent arc and the round discs of the closed half-plane

In the closed half-plane `EuclideanHalfSpace 2 = {(x₀, x₁) | 0 ≤ x₀}` the circle of radius one
about `(1, 0)` touches the boundary line at the origin. Run once from the origin back to the
origin it is an arc whose two ends coincide, and it bounds the closed disc of radius one about
`(1, 0)`. These are models for tests about arcs which cut out a disc.

## Main definitions

* `Manifold.HalfPlane.tangentArc`: the map of the interval `[0, 1]` once around the circle of
  radius one about `(1, 0)`, starting and ending at `origin`. It is smooth, its differential is
  injective at every point, it is injective away from its two ends, and only its ends are on the
  boundary line.
* `Manifold.HalfPlane.disc a ha`: the closed disc of radius one about `(a, 0)`, `1 ≤ a`, as a
  map of the closed unit disc of the complex plane. It is a topological embedding, its boundary
  circle is the image of `Manifold.HalfPlane.roundCircle a ha`, and for `a = 1` also the image
  of `tangentArc`; for `a = 1` the disc meets the boundary line only at `origin`.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold.HalfPlane

/-- The path `t ↦ (1 - cos (2 π t), -sin (2 π t))` once around the circle of radius one about
`(1, 0)`. -/
noncomputable def tangentPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - Real.cos (2 * π * t)) • EuclideanSpace.single 0 1 -
    Real.sin (2 * π * t) • EuclideanSpace.single 1 1

/-- The first coordinate of the tangent circle path. -/
theorem tangentPath_apply_zero (t : ℝ) : tangentPath t 0 = 1 - Real.cos (2 * π * t) := by
  simp [tangentPath]

/-- The second coordinate of the tangent circle path. -/
theorem tangentPath_apply_one (t : ℝ) : tangentPath t 1 = -Real.sin (2 * π * t) := by
  simp [tangentPath]

/-- The tangent circle path stays in the closed half-plane. -/
theorem tangentPath_apply_zero_nonneg (t : ℝ) : 0 ≤ tangentPath t 0 := by
  rw [tangentPath_apply_zero]
  linarith [Real.cos_le_one (2 * π * t)]

/-- The velocity of the tangent circle path. -/
theorem hasDerivAt_tangentPath (t : ℝ) :
    HasDerivAt tangentPath
      ((Real.sin (2 * π * t) * (2 * π)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        (Real.cos (2 * π * t) * (2 * π)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 : HasDerivAt (fun s : ℝ => 1 - Real.cos (2 * π * s))
      (Real.sin (2 * π * t) * (2 * π)) t := by
    simpa using (((Real.hasDerivAt_cos _).comp t h1).const_sub 1)
  exact (h2.smul_const _).sub (((Real.hasDerivAt_sin _).comp t h1).smul_const _)

/-- The tangent circle path is smooth. -/
theorem contDiff_tangentPath : ContDiff ℝ ∞ tangentPath :=
  ((contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).smul
    contDiff_const).sub
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

/-- The velocity of the tangent circle path is never zero. -/
theorem deriv_tangentPath_ne_zero (t : ℝ) : deriv tangentPath t ≠ 0 := fun h => by
  rw [(hasDerivAt_tangentPath t).deriv] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [Real.pi_ne_zero] at h0 h1
  have h2 := Real.cos_sq_add_sin_sq (2 * π * t)
  rw [h0, h1] at h2
  norm_num at h2

/-- The circle of radius one about `(1, 0)` in the closed half-plane, run once from `origin`
back to `origin`: an arc whose two ends coincide. -/
noncomputable def tangentArc : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  arc tangentPath fun t _ => tangentPath_apply_zero_nonneg t

/-- The tangent arc starts at `origin`. -/
theorem tangentArc_bot : tangentArc ⊥ = origin := by
  refine Subtype.ext ?_
  change tangentPath 0 = 0
  simp [tangentPath]

/-- The tangent arc ends at `origin`. -/
theorem tangentArc_top : tangentArc ⊤ = origin := by
  refine Subtype.ext ?_
  change tangentPath 1 = 0
  simp [tangentPath]

/-- The tangent arc is a smooth map of the interval into the half-plane. -/
theorem contMDiff_tangentArc : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ tangentArc :=
  contMDiff_arc _ contDiff_tangentPath

/-- The differential of the tangent arc is injective at every point, end points included. -/
theorem injective_mfderiv_tangentArc (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) tangentArc t) :=
  injective_mfderiv_arc _ contDiff_tangentPath t (deriv_tangentPath_ne_zero t)

/-- The points of the tangent arc other than its two ends are not on the boundary line. -/
theorem tangentArc_notMem_boundary (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    tangentArc t ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff]
  change tangentPath t 0 ≠ 0
  rw [tangentPath_apply_zero]
  intro h
  have h2 : Real.cos (2 * π * t) = 1 := by linarith
  rw [Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    at h2
  have h3 := Real.pi_pos
  have h4 : (t : ℝ) = 0 := by
    rcases mul_eq_zero.1 h2 with h5 | h5
    · linarith
    · exact h5
  linarith

/-- The tangent arc is injective away from its two ends. -/
theorem injOn_tangentArc :
    InjOn tangentArc {t : Icc (0 : ℝ) 1 | (0 : ℝ) < t ∧ (t : ℝ) < 1} := by
  intro s hs t ht hst
  have h := congrArg Subtype.val hst
  change tangentPath s = tangentPath t at h
  have hc : Real.cos (2 * π * s) = Real.cos (2 * π * t) := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp only [tangentPath_apply_zero] at h0
    linarith
  have hsin : Real.sin (2 * π * s) = Real.sin (2 * π * t) := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [tangentPath_apply_one] at h1
    linarith
  have hang : ((2 * π * s : ℝ) : Real.Angle) = ((2 * π * t : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (by simpa using hc) (by simpa using hsin)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hpi := Real.pi_pos
  have hk1 : (s : ℝ) - t = k := by
    have h2 : 2 * π * ((s : ℝ) - t) = 2 * π * k := by linarith
    exact mul_left_cancel₀ (by positivity) h2
  have hk2 : (k : ℝ) < 1 := by rw [← hk1]; linarith [hs.1, hs.2, ht.1, ht.2]
  have hk3 : (-1 : ℝ) < k := by rw [← hk1]; linarith [hs.1, hs.2, ht.1, ht.2]
  have hk0 : k = 0 := by
    have h5 : k < 1 := by exact_mod_cast hk2
    have h6 : -1 < k := by exact_mod_cast hk3
    omega
  rw [hk0, Int.cast_zero] at hk1
  exact Subtype.ext (sub_eq_zero.1 hk1)

/-- The point `z + a` of the plane, for `z` in the closed unit disc and `1 ≤ a`, lies in the
closed half-plane. -/
theorem shift_apply_zero_nonneg_of_norm_le {a : ℝ} (ha : 1 ≤ a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ shift a z 0 := by
  rw [shift_apply_zero]
  linarith [(abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1]

/-- The closed disc of radius one about `(a, 0)`, `1 ≤ a`, in the closed half-plane, as a map of
the closed unit disc of the complex plane: `z ↦ z + a`. -/
noncomputable def disc (a : ℝ) (ha : 1 ≤ a) (z : Metric.closedBall (0 : ℂ) 1) :
    EuclideanHalfSpace 2 :=
  ⟨shift a (z : ℂ), shift_apply_zero_nonneg_of_norm_le ha (mem_closedBall_zero_iff.1 z.2)⟩

/-- The point of the plane under a point of the disc. -/
theorem val_disc (a : ℝ) (ha : 1 ≤ a) (z : Metric.closedBall (0 : ℂ) 1) :
    (disc a ha z).val = shift a (z : ℂ) :=
  rfl

/-- The map `w ↦ w + a` of the complex plane to the Euclidean plane is injective. -/
theorem injective_shift (a : ℝ) : Function.Injective (shift a) := fun _ _ h =>
  add_right_cancel (planeEquiv.injective h)

/-- The closed disc of radius one about `(a, 0)` is a topological embedding of the closed unit
disc into the half-plane. -/
theorem isEmbedding_disc (a : ℝ) (ha : 1 ≤ a) : Topology.IsEmbedding (disc a ha) := by
  have hcont : Continuous (disc a ha) :=
    ((contDiff_shift a).continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective (disc a ha) := fun _ _ h =>
    Subtype.ext (injective_shift a (congrArg Subtype.val h))
  have : T2Space (EuclideanHalfSpace 2) := t2Space
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- The boundary circle of the disc of radius one about `(a, 0)` is the image of the round
circle. -/
theorem image_disc_sphere (a : ℝ) (ha : 1 ≤ a) :
    disc a ha '' {z | ‖(z : ℂ)‖ = 1} = range (roundCircle a ha) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨(z : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, Circle.norm_coe z, rfl⟩

/-- The round circle is injective. -/
theorem injective_roundCircle (a : ℝ) (ha : 1 ≤ a) : Function.Injective (roundCircle a ha) :=
  fun _ _ h => Circle.ext (injective_shift a (congrArg Subtype.val h))

/-- The boundary circle of the disc of radius one about `(1, 0)` is the image of the tangent
arc. -/
theorem image_disc_sphere_one :
    disc 1 le_rfl '' {z | ‖(z : ℂ)‖ = 1} = range tangentArc := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : (z : ℂ) ≠ 0 := fun h => by simp [h] at hz
    have hpi := Real.pi_pos
    have harg1 := Complex.neg_pi_lt_arg (z : ℂ)
    have harg2 := Complex.arg_le_pi (z : ℂ)
    have hmul : 2 * π * ((Complex.arg (z : ℂ) + π) / (2 * π)) = Complex.arg (z : ℂ) + π := by
      field_simp
    refine ⟨⟨(Complex.arg (z : ℂ) + π) / (2 * π), div_nonneg (by linarith) (by positivity),
      by rw [div_le_one (by positivity)]; linarith⟩, Subtype.ext ?_⟩
    change tangentPath ((Complex.arg (z : ℂ) + π) / (2 * π)) = shift 1 (z : ℂ)
    have hcos := Complex.cos_arg hz0
    have hsin := Complex.sin_arg (z : ℂ)
    rw [hz] at hcos hsin
    ext i
    fin_cases i
    · change tangentPath _ 0 = shift 1 (z : ℂ) 0
      rw [tangentPath_apply_zero, shift_apply_zero, hmul, Real.cos_add_pi, hcos]
      simp [add_comm]
    · change tangentPath _ 1 = shift 1 (z : ℂ) 1
      rw [tangentPath_apply_one, shift_apply_one, hmul, Real.sin_add_pi, hsin]
      simp
  · rintro ⟨t, rfl⟩
    have hnorm : ‖-Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I)‖ = 1 := by
      rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
    refine ⟨⟨-Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I),
      mem_closedBall_zero_iff.2 hnorm.le⟩, hnorm, Subtype.ext ?_⟩
    change shift 1 (-Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I)) = tangentPath t
    ext i
    fin_cases i
    · change shift 1 _ 0 = tangentPath t 0
      rw [tangentPath_apply_zero, shift_apply_zero, Complex.neg_re, Complex.exp_ofReal_mul_I_re]
      ring
    · change shift 1 _ 1 = tangentPath t 1
      rw [tangentPath_apply_one, shift_apply_one, Complex.neg_im, Complex.exp_ofReal_mul_I_im]

/-- The disc of radius one about `(1, 0)` meets the boundary line of the half-plane only at
`origin`. -/
theorem disc_one_eq_origin_of_mem_boundary (z : Metric.closedBall (0 : ℂ) 1)
    (h : disc 1 le_rfl z ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) : disc 1 le_rfl z = origin := by
  rw [mem_boundary_euclideanHalfSpace_iff, val_disc, shift_apply_zero] at h
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hre : (z : ℂ).re = -1 := by linarith
  have hsq : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im ≤ 1 := by
    have h1 := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Complex.normSq_apply] at h1
    rw [h1]
    nlinarith [norm_nonneg (z : ℂ)]
  have him : (z : ℂ).im = 0 := by
    rw [hre] at hsq
    nlinarith [mul_self_nonneg (z : ℂ).im]
  refine Subtype.ext ?_
  change shift 1 (z : ℂ) = 0
  ext i
  fin_cases i
  · change shift 1 (z : ℂ) 0 = 0
    rw [shift_apply_zero, hre]
    simp
  · change shift 1 (z : ℂ) 1 = 0
    rw [shift_apply_one, him]

/-- The tangent arc passes through `origin` only at its two ends. -/
theorem tangentArc_eq_origin_iff (t : Icc (0 : ℝ) 1) :
    tangentArc t = origin ↔ t = ⊥ ∨ t = ⊤ := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h' => hne.1 (Subtype.ext h'.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h' => hne.2 (Subtype.ext h')
    refine tangentArc_notMem_boundary t h0 h1 ?_
    rw [h, mem_boundary_euclideanHalfSpace_iff]
    exact val_origin_zero
  · rintro (rfl | rfl)
    exacts [tangentArc_bot, tangentArc_top]

end Manifold.HalfPlane
