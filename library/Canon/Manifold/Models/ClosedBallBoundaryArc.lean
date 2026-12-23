/-
The boundary circle of the closed unit disc as an arc with coinciding ends.
-/
import Canon.Lemmas.MarkedSurface.HalfPlaneTangentArc
import Canon.Manifold.Models.ClosedBallArcs

/-!
# The boundary arc of the closed unit disc

The boundary circle of the closed unit disc, run once from the point `east = (1, 0)` back to
`east`, is an arc whose two ends coincide, and it bounds the whole disc. With `east` as its only
marked point the disc is the monogon, a compact marked surface, and this arc is a model for tests
about arcs which cut out a disc.

## Main definitions

* `Manifold.ClosedBall.boundaryArc`: the map of the interval `[0, 1]` once around the unit
  circle, starting and ending at `east`. It is smooth, its differential is injective at every
  point, it is injective away from its two ends, and it passes through `east` only at its ends
  and through `west` at the middle.
* `Manifold.ClosedBall.unitDisc`: the closed unit disc of the complex plane as the closed unit
  disc of the Euclidean plane. It is a topological embedding whose boundary circle is the image
  of `boundaryArc`.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold.ClosedBall

/-- The path `t ↦ (cos (2 π t), sin (2 π t))` once around the unit circle. -/
noncomputable def circlePath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  upperPath (2 * t)

/-- The first coordinate of the path around the unit circle. -/
theorem circlePath_apply_zero (t : ℝ) : circlePath t 0 = Real.cos (2 * π * t) := by
  rw [circlePath, upperPath_apply_zero]
  ring_nf

/-- The second coordinate of the path around the unit circle. -/
theorem circlePath_apply_one (t : ℝ) : circlePath t 1 = Real.sin (2 * π * t) := by
  rw [circlePath, upperPath_apply_one]
  ring_nf

/-- The path around the unit circle stays on the unit circle. -/
theorem norm_circlePath (t : ℝ) : ‖circlePath t‖ = 1 :=
  norm_upperPath (2 * t)

/-- The path around the unit circle is smooth. -/
theorem contDiff_circlePath : ContDiff ℝ ∞ circlePath :=
  contDiff_upperPath.comp (contDiff_const.mul contDiff_id)

/-- The velocity of the path around the unit circle is never zero. -/
theorem deriv_circlePath_ne_zero (t : ℝ) : deriv circlePath t ≠ 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h2 : HasDerivAt circlePath ((2 : ℝ) • deriv upperPath (2 * t)) t :=
    ((contDiff_upperPath.differentiable (by simp)).differentiableAt.hasDerivAt).scomp t h1
  rw [h2.deriv]
  exact smul_ne_zero two_ne_zero (deriv_upperPath_ne_zero (2 * t))

/-- The boundary circle of the closed unit disc, run once from `east` back to `east`: an arc
whose two ends coincide. -/
noncomputable def boundaryArc : Icc (0 : ℝ) 1 → ClosedBall 2 :=
  arc circlePath fun t _ => (norm_circlePath t).le

/-- The boundary arc starts at `east`. -/
theorem boundaryArc_bot : boundaryArc ⊥ = east := by
  refine ext ?_
  change circlePath 0 = EuclideanSpace.single 0 1
  simp [circlePath, upperPath]

/-- The boundary arc ends at `east`. -/
theorem boundaryArc_top : boundaryArc ⊤ = east := by
  refine ext ?_
  change circlePath 1 = EuclideanSpace.single 0 1
  rw [circlePath, upperPath, mul_one, mul_comm π 2, Real.cos_two_pi, Real.sin_two_pi, zero_smul,
    one_smul, add_zero]

/-- The middle point of the boundary arc is `west`. -/
theorem boundaryArc_half : boundaryArc ⟨1 / 2, by norm_num, by norm_num⟩ = west := by
  refine ext ?_
  change circlePath (1 / 2) = -EuclideanSpace.single 0 1
  simp [circlePath, upperPath]

/-- The boundary arc is a smooth map of the interval into the disc. -/
theorem contMDiff_boundaryArc : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ boundaryArc :=
  contMDiff_arc _ contDiff_circlePath

/-- The differential of the boundary arc is injective at every point, end points included. -/
theorem injective_mfderiv_boundaryArc (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) boundaryArc t) :=
  injective_mfderiv_arc _ contDiff_circlePath t (deriv_circlePath_ne_zero t)

/-- The boundary arc passes through `east` only at its two ends. -/
theorem boundaryArc_eq_east_iff (t : Icc (0 : ℝ) 1) : boundaryArc t = east ↔ t = ⊥ ∨ t = ⊤ := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h' => hne.1 (Subtype.ext h'.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h' => hne.2 (Subtype.ext h')
    have h2 := congrArg (fun p : ClosedBall 2 => p.val 0) h
    change circlePath t 0 = (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 0 at h2
    rw [circlePath_apply_zero] at h2
    simp only [PiLp.single_apply, if_true] at h2
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])] at h2
    have h3 := Real.pi_pos
    rcases mul_eq_zero.1 h2 with h5 | h5
    · linarith
    · linarith
  · rintro (rfl | rfl)
    exacts [boundaryArc_bot, boundaryArc_top]

/-- The boundary arc is injective away from its two ends. -/
theorem injOn_boundaryArc :
    InjOn boundaryArc {t : Icc (0 : ℝ) 1 | (0 : ℝ) < t ∧ (t : ℝ) < 1} := by
  intro s hs t ht hst
  have h := congrArg val hst
  change circlePath s = circlePath t at h
  have hc : Real.cos (2 * π * s) = Real.cos (2 * π * t) := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simpa only [circlePath_apply_zero] using h0
  have hsin : Real.sin (2 * π * s) = Real.sin (2 * π * t) := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simpa only [circlePath_apply_one] using h1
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

/-- The identification of the complex plane with the Euclidean plane preserves the norm. -/
theorem norm_planeEquiv (z : ℂ) : ‖HalfPlane.planeEquiv z‖ = ‖z‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z

/-- The closed unit disc of the complex plane as the closed unit disc of the Euclidean plane. -/
noncomputable def unitDisc (z : Metric.closedBall (0 : ℂ) 1) : ClosedBall 2 :=
  mk (HalfPlane.planeEquiv (z : ℂ)) ((norm_planeEquiv _).le.trans (mem_closedBall_zero_iff.1 z.2))

/-- The point of the plane under a point of the disc. -/
theorem val_unitDisc (z : Metric.closedBall (0 : ℂ) 1) :
    (unitDisc z).val = HalfPlane.planeEquiv (z : ℂ) :=
  rfl

/-- The first coordinate of a point of the disc is the real part. -/
theorem val_unitDisc_zero (z : Metric.closedBall (0 : ℂ) 1) : (unitDisc z).val 0 = (z : ℂ).re := by
  rw [val_unitDisc]
  simp [HalfPlane.planeEquiv, Complex.orthonormalBasisOneI_repr_apply]

/-- The second coordinate of a point of the disc is the imaginary part. -/
theorem val_unitDisc_one (z : Metric.closedBall (0 : ℂ) 1) : (unitDisc z).val 1 = (z : ℂ).im := by
  rw [val_unitDisc]
  simp [HalfPlane.planeEquiv, Complex.orthonormalBasisOneI_repr_apply]

/-- The closed unit disc of the complex plane is embedded onto the closed unit disc of the
Euclidean plane. -/
theorem isEmbedding_unitDisc : Topology.IsEmbedding unitDisc := by
  have hcont : Continuous unitDisc :=
    isEmbedding_val.continuous_iff.2
      (HalfPlane.planeEquiv.continuous.comp continuous_subtype_val)
  have hinj : Function.Injective unitDisc := fun _ _ h =>
    Subtype.ext (HalfPlane.planeEquiv.injective (congrArg val h))
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- The boundary circle of the disc is the image of the boundary arc. -/
theorem image_unitDisc_sphere : unitDisc '' {z | ‖(z : ℂ)‖ = 1} = range boundaryArc := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖-(z : ℂ)‖ = 1 := by rw [norm_neg]; exact hz
    have hz0 : -(z : ℂ) ≠ 0 := fun h => by simp [h] at hz'
    have hpi := Real.pi_pos
    have harg1 := Complex.neg_pi_lt_arg (-(z : ℂ))
    have harg2 := Complex.arg_le_pi (-(z : ℂ))
    have hmul : 2 * π * ((Complex.arg (-(z : ℂ)) + π) / (2 * π)) = Complex.arg (-(z : ℂ)) + π := by
      field_simp
    refine ⟨⟨(Complex.arg (-(z : ℂ)) + π) / (2 * π), div_nonneg (by linarith) (by positivity),
      by rw [div_le_one (by positivity)]; linarith⟩, ext ?_⟩
    change circlePath ((Complex.arg (-(z : ℂ)) + π) / (2 * π)) = (unitDisc z).val
    have hcos := Complex.cos_arg hz0
    have hsin := Complex.sin_arg (-(z : ℂ))
    rw [hz'] at hcos hsin
    ext i
    fin_cases i
    · change circlePath _ 0 = (unitDisc z).val 0
      rw [circlePath_apply_zero, val_unitDisc_zero, hmul, Real.cos_add_pi, hcos]
      simp
    · change circlePath _ 1 = (unitDisc z).val 1
      rw [circlePath_apply_one, val_unitDisc_one, hmul, Real.sin_add_pi, hsin]
      simp
  · rintro ⟨t, rfl⟩
    have hnorm : ‖Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    refine ⟨⟨Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I),
      mem_closedBall_zero_iff.2 hnorm.le⟩, hnorm, ext ?_⟩
    change (unitDisc _).val = circlePath t
    ext i
    fin_cases i
    · change (unitDisc _).val 0 = circlePath t 0
      rw [circlePath_apply_zero, val_unitDisc_zero, Complex.exp_ofReal_mul_I_re]
    · change (unitDisc _).val 1 = circlePath t 1
      rw [circlePath_apply_one, val_unitDisc_one, Complex.exp_ofReal_mul_I_im]

end Manifold.ClosedBall
