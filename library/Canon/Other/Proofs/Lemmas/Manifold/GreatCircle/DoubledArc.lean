import Canon.Other.Proofs.Lemmas.Manifold.DrawnCircleEquation
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Knot.SphereChart

/-!
# A round circle of the plane of the drawing

The circle `(-4 cos 2πt / (5 - 4 sin 2πt), 0, 3 / (5 - 4 sin 2πt))`, of centre `(0, 0, 5/3)` and
radius `4/3`, is orthogonal to the unit sphere: its image in the three-sphere is the round circle
`x₁ = 0`, `x₂ = 3/5`, invariant under the exchange of the two halves. It is framed towards its
centre, by a vector of length one in the sphere. Straight lines move it to the circle drawn by a
minimum and a maximum, the framing turning once half way round the tangent.

## Main definitions

* `Canon.DoubledArc.curve`, `Canon.DoubledArc.frame`, `Canon.DoubledArc.circle`: the framed circle;
* `Canon.DoubledArc.family`: the motion to the drawn circle.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.DoubledArc

open RibbonGraphExamples (circleCurve offset)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The denominator of the coordinates. -/
def den (t : ℝ) : ℝ := 5 - 4 * sin (2 * π * t)

theorem den_pos (t : ℝ) : 0 < den t := by
  unfold den
  linarith [sin_le_one (2 * π * t)]

/-- The circle. -/
def curve (t : ℝ) : E3 := !₂[-(4 * cos (2 * π * t)) / den t, 0, 3 / den t]

/-- The velocity of the circle. -/
def velocity (t : ℝ) : E3 :=
  !₂[2 * π * (20 * sin (2 * π * t) - 16) / den t ^ 2, 0,
    2 * π * (12 * cos (2 * π * t)) / den t ^ 2]

/-- The framing: the velocity turned a quarter in the plane and scaled. -/
def frame (t : ℝ) : E3 := (-(5 / (8 * π))) • planeFraming (velocity t)

theorem contDiff_den : ContDiff ℝ ∞ den := by
  unfold den
  fun_prop

theorem contDiff_curve : ContDiff ℝ ∞ curve :=
  RibbonGraphExamples.contDiff_vec
    ((by fun_prop : ContDiff ℝ ∞ fun t => -(4 * cos (2 * π * t))).div contDiff_den
      fun t => (den_pos t).ne') contDiff_const
    (contDiff_const.div contDiff_den fun t => (den_pos t).ne')

theorem contDiff_velocity : ContDiff ℝ ∞ velocity :=
  RibbonGraphExamples.contDiff_vec
    ((by fun_prop : ContDiff ℝ ∞ fun t => 2 * π * (20 * sin (2 * π * t) - 16)).div
      (contDiff_den.pow 2) fun t => pow_ne_zero 2 (den_pos t).ne') contDiff_const
    ((by fun_prop : ContDiff ℝ ∞ fun t => 2 * π * (12 * cos (2 * π * t))).div
      (contDiff_den.pow 2) fun t => pow_ne_zero 2 (den_pos t).ne')

theorem hasDerivAt_curve (t : ℝ) : HasDerivAt curve (velocity t) t := by
  have ha : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  have hd : HasDerivAt den (-(4 * (cos (2 * π * t) * (2 * π)))) t :=
    (ha.sin.const_mul 4).const_sub 5
  have hx : HasDerivAt (fun u => -(4 * cos (2 * π * u)) / den u)
      (2 * π * (20 * sin (2 * π * t) - 16) / den t ^ 2) t := by
    refine (((ha.cos.const_mul 4).fun_neg).fun_div hd (den_pos t).ne').congr_deriv ?_
    congr 1
    unfold den
    linear_combination (-32 * π) * sin_sq_add_cos_sq (2 * π * t)
  have hz : HasDerivAt (fun u => 3 / den u) (2 * π * (12 * cos (2 * π * t)) / den t ^ 2) t := by
    refine ((hasDerivAt_const t 3).fun_div hd (den_pos t).ne').congr_deriv ?_
    congr 1
    ring
  have := hasDerivAt_pi.2 fun i : Fin 3 =>
    (show HasDerivAt (fun u => ![-(4 * cos (2 * π * u)) / den u, 0, 3 / den u] i)
      (![2 * π * (20 * sin (2 * π * t) - 16) / den t ^ 2, 0,
        2 * π * (12 * cos (2 * π * t)) / den t ^ 2] i) t by
      fin_cases i
      exacts [hx, hasDerivAt_const t 0, hz])
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    this

theorem periodic_curve : Function.Periodic curve 1 := fun t => by
  simp [curve, den, mul_add]

theorem periodic_velocity : Function.Periodic velocity 1 := fun t => by
  simp [velocity, den, mul_add]

/-! ### The motion to the drawn circle -/

/-- The abscissa of the drawn circle. -/
theorem circleCurve_zero (t : ℝ) : circleCurve t 0 = 3 / 2 + offset (-cos (2 * π * t)) := by
  simp [circleCurve, SlicedTangle.swell, offset, show π * (2 * t) = 2 * π * t by ring,
    ← sub_eq_add_neg]
  ring

theorem circleCurve_two (t : ℝ) : circleCurve t 2 = 1 + sin (2 * π * t) / 4 := by
  simp [circleCurve]

theorem strictMonoOn_offset : StrictMonoOn offset (Icc (-1) 1) := fun u hu v hv h => by
  have := smoothTransition_strictMonoOn
    (show (1 + u) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (show (1 + v) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    (by linarith)
  unfold RibbonGraphExamples.offset
  linarith

/-- The curves between the two circles. -/
def mix (σ t : ℝ) : E3 := (1 - σ) • curve t + σ • circleCurve t

theorem mix_zero (σ t : ℝ) : mix σ t 0 =
    (1 - σ) * (-(4 * cos (2 * π * t)) / den t) + σ * (3 / 2 + offset (-cos (2 * π * t))) := by
  simp [mix, curve, circleCurve_zero]

theorem mix_two (σ t : ℝ) : mix σ t 2 =
    (1 - σ) * (3 / den t) + σ * (1 + sin (2 * π * t) / 4) := by
  simp [mix, curve, circleCurve_two]

theorem mix_injective {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {s t : ℝ} (h : mix σ s = mix σ t) :
    ∃ k : ℤ, t = s + k := by
  have h0 := congrArg (fun p : E3 => p 0) h
  have h2 := congrArg (fun p : E3 => p 2) h
  simp only [mix_zero, mix_two] at h0 h2
  have hs := den_pos s
  have ht := den_pos t
  set a := sin (2 * π * s) with ha
  set b := sin (2 * π * t) with hb
  have hab : a = b := by
    have e : (1 - σ) * (3 / den s) - (1 - σ) * (3 / den t) =
        (a - b) * ((1 - σ) * (12 / (den s * den t))) := by
      field_simp
      rw [ha, hb]
      unfold den
      ring
    have hpos : 0 < (1 - σ) * (12 / (den s * den t)) + σ / 4 := by
      rcases eq_or_lt_of_le hσ.2 with h1 | h1
      · rw [h1]; norm_num
      · have := hσ.1
        have : 0 < (1 - σ) * (12 / (den s * den t)) := by
          have : 0 < 1 - σ := by linarith
          positivity
        linarith [hσ.1]
    have : (a - b) * ((1 - σ) * (12 / (den s * den t)) + σ / 4) = 0 := by
      linear_combination h2 - e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hpos.ne')
  have hden : den t = den s := by
    unfold den
    rw [← ha, ← hb, hab]
  have hmono : StrictMonoOn
      (fun u => (1 - σ) * (4 * u / den s) + σ * (3 / 2 + offset u)) (Icc (-1) 1) := by
    intro u hu v hv huv
    have h1 : 4 * u / den s < 4 * v / den s := by gcongr
    have h2 := strictMonoOn_offset hu hv huv
    rcases eq_or_lt_of_le hσ.1 with h' | h'
    · simp only [← h', sub_zero, one_mul, zero_mul, add_zero]
      exact h1
    · simp only
      nlinarith [hσ.2]
  have hc : -cos (2 * π * s) = -cos (2 * π * t) := by
    refine hmono.injOn ⟨by linarith [cos_le_one (2 * π * s)],
      by linarith [neg_one_le_cos (2 * π * s)]⟩ ⟨by linarith [cos_le_one (2 * π * t)],
      by linarith [neg_one_le_cos (2 * π * t)]⟩ ?_
    rw [hden] at h0
    simp only [mul_neg]
    exact h0
  have := Real.Angle.cos_sin_inj (neg_injective hc) hab
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at this
  obtain ⟨k, hk⟩ := this
  refine ⟨-k, ?_⟩
  push_cast
  nlinarith [Real.pi_pos]

theorem contDiff_mix : ContDiff ℝ ∞ fun p : ℝ × ℝ => mix p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).smul (contDiff_curve.comp contDiff_snd)).add
    (contDiff_fst.smul (RibbonGraphExamples.contDiff_circleCurve.comp contDiff_snd))

/-- The velocity of the curves between. -/
def mixVelocity (σ t : ℝ) : E3 := (1 - σ) • velocity t + σ • deriv circleCurve t

theorem hasDerivAt_mix (σ t : ℝ) : HasDerivAt (mix σ) (mixVelocity σ t) t :=
  ((hasDerivAt_curve t).const_smul (1 - σ)).fun_add
    (((RibbonGraphExamples.contDiff_circleCurve.differentiable (by simp) t).hasDerivAt).const_smul
      σ)

theorem mixVelocity_one (σ t : ℝ) : mixVelocity σ t 1 = 0 := by
  simp [mixVelocity, velocity, RibbonGraphExamples.deriv_circleCurve_one]

theorem mixVelocity_ne_zero {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (t : ℝ) : mixVelocity σ t ≠ 0 := by
  intro h
  have hproj : ∀ i : Fin 3, HasDerivAt (fun u => circleCurve u i) (deriv circleCurve t i) t :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (RibbonGraphExamples.contDiff_circleCurve.differentiable (by simp) t).hasDerivAt
  have ha : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  have h2' : deriv circleCurve t 2 = cos (2 * π * t) * (2 * π) / 4 := by
    refine (hproj 2).unique ?_
    simp only [circleCurve_two]
    exact (ha.sin.div_const 4).const_add 1
  have hd := den_pos t
  have h2 := congrArg (fun p : E3 => p 2) h
  simp [mixVelocity, velocity, h2'] at h2
  have hc : cos (2 * π * t) = 0 := by
    have hp : 0 < (1 - σ) * (12 / den t ^ 2) + σ / 4 := by
      rcases eq_or_lt_of_le hσ.2 with h1 | h1
      · rw [h1]; norm_num
      · have : 0 < 1 - σ := by linarith
        have : 0 < (1 - σ) * (12 / den t ^ 2) := by positivity
        linarith [hσ.1]
    have : cos (2 * π * t) * (2 * π * ((1 - σ) * (12 / den t ^ 2) + σ / 4)) = 0 := by
      linear_combination h2
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have h0' : deriv circleCurve t 0 = sin (2 * π * t) * (2 * π) := by
    refine (hproj 0).unique ?_
    simp only [circleCurve_zero]
    have hg : HasDerivAt offset 1 (-cos (2 * π * t)) := by
      rw [hc, neg_zero]
      exact RibbonGraphExamples.hasDerivAt_offset_zero
    refine ((hg.comp t ha.cos.fun_neg).const_add (3 / 2)).congr_deriv ?_
    simp
  have hs : sin (2 * π * t) ^ 2 = 1 := by
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hc] at this
    linarith [this]
  have h0 := congrArg (fun p : E3 => p 0) h
  simp [mixVelocity, velocity, h0'] at h0
  have hp : 0 < (1 - σ) * (4 / den t) + σ := by
    rcases eq_or_lt_of_le hσ.2 with h1 | h1
    · rw [h1]; norm_num
    · have : 0 < 1 - σ := by linarith
      have : 0 < (1 - σ) * (4 / den t) := by positivity
      linarith [hσ.1]
  have e : (20 * sin (2 * π * t) - 16) / den t ^ 2 = sin (2 * π * t) * (4 / den t) := by
    field_simp
    unfold den
    linear_combination 16 * hs
  have : sin (2 * π * t) * (2 * π * ((1 - σ) * (4 / den t) + σ)) = 0 := by
    linear_combination h0 - 2 * π * (1 - σ) * e
  have := (mul_eq_zero.1 this).resolve_right (by positivity)
  rw [this] at hs
  norm_num at hs

/-- The framings between, turning half way round the tangent. -/
def mixFrame (σ t : ℝ) : E3 :=
  (-cos (π * σ) * ((1 - σ) * (5 / (8 * π)) + σ)) • planeFraming (mixVelocity σ t) +
    sin (π * σ) • EuclideanSpace.single 1 1

theorem linearIndependent_mixFrame {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    LinearIndependent ℝ ![mixVelocity σ t, mixFrame σ t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hv := mixVelocity_one σ t
  have h1 := congrArg (fun p : E3 => p 1) hab
  simp [mixFrame, planeFraming, hv] at h1
  have h := LinearIndependent.pair_iff.1 (RibbonGraphExamples.linearIndependent_planeFraming hv
    (mixVelocity_ne_zero hσ t)) a (b * (-cos (π * σ) * ((1 - σ) * (5 / (8 * π)) + σ))) ?_
  · refine ⟨h.1, ?_⟩
    rcases h1 with hb | hs
    · exact hb
    · have hc : cos (π * σ) ≠ 0 := fun hc => by
        have := sin_sq_add_cos_sq (π * σ)
        rw [hs, hc] at this
        norm_num at this
      have hp : (1 - σ) * (5 / (8 * π)) + σ ≠ 0 := by
        rcases eq_or_lt_of_le hσ.2 with h1 | h1
        · rw [h1]; norm_num
        · have : 0 < 1 - σ := by linarith
          have : 0 < (1 - σ) * (5 / (8 * π)) := by positivity
          exact ne_of_gt (by linarith [hσ.1])
      exact (mul_eq_zero.1 h.2).resolve_right (mul_ne_zero (neg_ne_zero.2 hc) hp)
  · rw [← hab, mixFrame, smul_add, smul_smul, smul_smul,
      show b * sin (π * σ) = 0 from mul_eq_zero.2 h1, zero_smul, add_zero]

/-- The framed curves between, at the time `smoothTransition s`. -/
def family (p : ℝ × ℝ) : TangentBundle (𝓡 3) E3 :=
  Skein.RibbonExamples.framedPoint (mix (smoothTransition p.1) p.2)
    (mixFrame (smoothTransition p.1) p.2)

theorem contMDiff_family : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ family := by
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => mixVelocity (smoothTransition p.1) p.2 :=
    ((contDiff_const.sub hσ).smul (contDiff_velocity.comp contDiff_snd)).add
      (hσ.smul ((contDiff_infty_iff_deriv.mp RibbonGraphExamples.contDiff_circleCurve).2.comp
        contDiff_snd))
  have hpf : ContDiff ℝ ∞ fun v : E3 => planeFraming v := by
    unfold planeFraming
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  refine Skein.RibbonExamples.contMDiff_framedPoint
    (contDiff_mix.comp (hσ.prodMk contDiff_snd)) ?_
  exact ((((contDiff_cos.comp (contDiff_const.mul hσ)).neg).mul
    (((contDiff_const.sub hσ).mul contDiff_const).add hσ)).smul (hpf.comp hv)).add
      ((contDiff_sin.comp (contDiff_const.mul hσ)).smul contDiff_const)

/-- At every time the curve is a framed knot. -/
theorem isFramedLinkBand_family (s : ℝ) :
    IsFramedLinkBand (n := 1) fun _ t => family (s, t) where
  smooth _ := contMDiff_family.comp
    (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))
  periodic _ t := by
    have hd : deriv circleCurve (t + 1) = deriv circleCurve t := by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f t) (funext RibbonGraphExamples.periodic_circleCurve)
    simp [family, mix, mixFrame, mixVelocity, periodic_curve t, periodic_velocity t,
      RibbonGraphExamples.periodic_circleCurve t, hd]
  injective i j a b h := ⟨Subsingleton.elim i j,
    mix_injective ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩ h⟩
  independent _ t := by
    show LinearIndependent ℝ (M := E3)
      ![curveVelocity (𝓡 3) (mix (smoothTransition s)) t, mixFrame (smoothTransition s) t]
    rw [RibbonGraphExamples.curveVelocity_eq_deriv, (hasDerivAt_mix _ t).deriv]
    exact linearIndependent_mixFrame ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩ t

/-- The round circle with its framing, as a framed link. -/
def circle : FramedLink (𝓡 3) E3 :=
  ⟨1, fun _ t => family (0, t), isFramedLinkBand_family 0⟩

theorem band_circle (i : Fin circle.numComponents) (t : ℝ) :
    circle.band i t = Skein.RibbonExamples.framedPoint (curve t) (frame t) := by
  show family (0, t) = _
  simp [family, mix, mixFrame, mixVelocity, frame, smoothTransition.zero]

theorem family_one (t : ℝ) : family (1, t) = RibbonGraphExamples.circleBand t := by
  refine congrArg₂ Skein.RibbonExamples.framedPoint (x' := circleCurve t)
    (y' := planeFraming (deriv circleCurve t)) ?_ ?_ <;>
  · show _ = _
    rw [smoothTransition.one_of_one_le le_rfl]
    simp [mix, mixFrame, mixVelocity]

end Canon.DoubledArc

end
