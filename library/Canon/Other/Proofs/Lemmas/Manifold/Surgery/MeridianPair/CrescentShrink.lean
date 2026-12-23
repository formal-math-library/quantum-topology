import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SlabLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TwistedSlide
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The twisted crescent shrinks to the inner circle

Inside a ball the twisted crescent is deformed to the flat crescent, this to the curve which is
an ellipse in logarithmic polar coordinates, and this through ellipses to the inner circle. So it
is isotopic to the inner circle, keeping any link outside the ball fixed.

## Main results

* `Canon.SurgeryExamples.exists_twistedCrescent_shrink`
-/

noncomputable section

open Set Function Real Filter
open scoped ContDiff Topology

namespace Canon.SurgeryExamples

open SlabLink (point point_eq_iff hasDerivAt_point contDiff_point)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An embedded family of closed curves is followed, up to translation, by isotopies that fix
every link far enough away. -/
private lemma exists_family_isotopy {H : ℝ → ℝ → E} (hH : ContDiff ℝ ∞ (uncurry H))
    (hp : ∀ u, Periodic (H u) 1) (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (H u) t ≠ 0)
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, H u s = H u t → ∃ k : ℤ, t = s + k) :
    ∃ R, ∀ (G : Link) (a : E), (∀ k t, R < ‖G.curve k t - a‖) →
      ∃ ψ : AmbientIsotopy, (∀ k t, ψ.toFun 1 (G.curve k t) = G.curve k t) ∧
        ∀ t, ψ.toFun 1 (H 0 t + a) = H 1 t + a := by
  obtain ⟨R, hR⟩ :=
    (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hH.continuous.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  refine ⟨R, fun G a hG => G.exists_ambientIsotopy_of_extraFamily
    (H := fun u t => H u t + a) (hH.add contDiff_const) fun u hu =>
    ⟨(hH.comp (contDiff_const.prodMk contDiff_id)).add contDiff_const, fun t => by simp [hp u t],
      fun t => by rw [deriv_add_const]; exact hd u hu t,
      fun s t e => hi u hu s t (add_right_cancel e), fun k s t e => ?_⟩⟩
  have h1 : H u (Int.fract s) = H u s := by
    simpa only [Int.fract, mul_one] using (hp u).sub_int_mul_eq (x := s) ⌊s⌋
  have h2 := hR (u, Int.fract s) ⟨hu, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  simp only [uncurry] at h2
  rw [h1, show H u s = G.curve k t - a by rw [← e]; abel] at h2
  linarith [hG k t]

/-- Part of the way from the crescent to the twisted one. -/
private def liftedCrescent (r u : ℝ) : E :=
  circle (crescentRadius u + 3 * r * (outerPart u * radialTurn (crescentTurn u)))
    (3 * r * (outerPart u * (upTurn (crescentTurn u) - 1))) (crescentTurn u)

private lemma liftedCrescent_cases {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    (upTurn (crescentTurn u) = 1 ∧ liftedCrescent r u = crescent u) ∨
      (outerPart u = 0 ∧ liftedCrescent r u = crescent u ∧ crescentRadius u = exp (-1)) ∨
      (outerPart u = 1 ∧ crescentRadius u = exp 1 ∧
        1 < crescentRadius u + 3 * r * (outerPart u * radialTurn (crescentTurn u))) := by
  rcases twistedCrescent_cases u with h | h | h
  · refine .inl ⟨h, ?_⟩
    simp [liftedCrescent, crescent_eq_circle, h, radialTurn_eq_zero_of_upTurn h]
  · exact .inr (.inl ⟨h, by simp [liftedCrescent, crescent_eq_circle, h],
      by rw [crescentRadius_eq, h]; norm_num⟩)
  · have he : crescentRadius u = exp 1 := by rw [crescentRadius_eq, h]; norm_num
    refine .inr (.inr ⟨h, he, ?_⟩)
    rw [h, he, one_mul]
    exact pushOff_radius_gt ⟨by linarith [hr.1], by linarith [hr.2]⟩ _

private lemma liftedCrescent_radius_pos {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    0 < crescentRadius u + 3 * r * (outerPart u * radialTurn (crescentTurn u)) := by
  rcases liftedCrescent_cases hr u with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
  · simp [radialTurn_eq_zero_of_upTurn h, crescentRadius, exp_pos]
  · simp [h, crescentRadius, exp_pos]
  · linarith

private lemma liftedCrescent_eq_imp {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : liftedCrescent r s = liftedCrescent r t) : ∃ k : ℤ, t = s + k := by
  obtain ⟨he, -, k, hk⟩ :=
    circle_eq_imp (liftedCrescent_radius_pos hr s) (liftedCrescent_radius_pos hr t) h
  refine crescent_eq_imp ?_
  have hu : upTurn (crescentTurn t) = upTurn (crescentTurn s) := by
    rw [hk, periodic_add_int upTurn_periodic]
  by_cases hone : upTurn (crescentTurn s) = 1
  · have h1 : ∀ u, upTurn (crescentTurn u) = 1 → liftedCrescent r u = crescent u := fun u hu => by
      simp [liftedCrescent, crescent_eq_circle, hu, radialTurn_eq_zero_of_upTurn hu]
    rw [← h1 s hone, h, h1 t (hu.trans hone)]
  have hsame : crescentRadius s = crescentRadius t := by
    rcases liftedCrescent_cases hr s with ⟨c, -⟩ | ⟨c, -, e⟩ | ⟨c, e, e'⟩
    · exact absurd c hone
    all_goals
      rcases liftedCrescent_cases hr t with ⟨d, -⟩ | ⟨d, -, f⟩ | ⟨d, f, f'⟩
      · exact absurd (hu ▸ d) hone
    · rw [e, f]
    · rw [c, e, zero_mul, mul_zero, add_zero] at he
      linarith [exp_neg_one_lt]
    · rw [d, f, zero_mul, mul_zero, add_zero] at he
      linarith [exp_neg_one_lt]
    · rw [e, f]
  rw [crescent_eq_circle, crescent_eq_circle, hsame, hk, periodic_add_int (circle_periodic _ _)]

private lemma exists_flatten : ∃ R, ∀ (G : Link) (a : E), (∀ k t, R < ‖G.curve k t - a‖) →
    ∃ ψ : AmbientIsotopy, (∀ k t, ψ.toFun 1 (G.curve k t) = G.curve k t) ∧
      ∀ t, ψ.toFun 1 (twistedCrescent t + a) = crescent t + a := by
  have hcr : ContDiff ℝ ∞ fun q : ℝ × ℝ => crescentTurn q.2 :=
    contDiff_crescentTurn.comp contDiff_snd
  have hfac : ContDiff ℝ ∞ fun q : ℝ × ℝ => 3 * (1 - q.1) :=
    contDiff_const.mul (contDiff_const.sub contDiff_fst)
  refine (exists_family_isotopy (H := fun w => liftedCrescent (1 - w))
    (contDiff_circle_comp
      ((contDiff_crescentRadius.comp contDiff_snd).add (hfac.mul
        ((contDiff_outerPart.comp contDiff_snd).mul (contDiff_radialTurn.comp hcr))))
      (hfac.mul ((contDiff_outerPart.comp contDiff_snd).mul
        ((contDiff_upTurn.comp hcr).sub contDiff_const))) hcr)
    (fun w u => by
      simp [liftedCrescent, crescentRadius_eq, crescentTurn_periodic u, outerPart_periodic u])
    (fun w hw u h0 => ?_) fun w hw s t =>
      liftedCrescent_eq_imp ⟨by linarith [hw.2], by linarith [hw.1]⟩).imp fun R hR G a hG =>
    (hR G a hG).imp fun ψ hψ => ⟨hψ.1, fun t => ?main⟩
  case main =>
    have h := hψ.2 t
    simp [liftedCrescent] at h
    simpa [twistedCrescent, slidRadius, slidHeight, crescent_eq_circle] using h
  -- the velocity
  have hr : (1 - w) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have e : angular (crescentTurn u) (deriv (liftedCrescent (1 - w)) u) = _ :=
    angular_deriv
      (r := fun u => crescentRadius u + 3 * (1 - w) * (outerPart u * radialTurn (crescentTurn u)))
      (z := fun u => 3 * (1 - w) * (outerPart u * (upTurn (crescentTurn u) - 1)))
      (contDiff_crescentRadius.add (contDiff_const.mul
        (contDiff_outerPart.mul (contDiff_radialTurn.comp contDiff_crescentTurn))))
      (contDiff_const.mul (contDiff_outerPart.mul
        ((contDiff_upTurn.comp contDiff_crescentTurn).sub contDiff_const)))
      contDiff_crescentTurn u
  rw [h0, deriv_crescentTurn] at e
  have hc : cos (2 * π * u) = 0 := by
    simpa [angular, (liftedCrescent_radius_pos hr u).ne', pi_ne_zero] using e.symm
  have hev : liftedCrescent (1 - w) =ᶠ[𝓝 u] crescent := by
    have hcont : ContinuousAt (fun x => |cos (2 * π * x)|) u := by fun_prop
    filter_upwards [hcont.eventually_lt continuousAt_const
      (show |cos (2 * π * u)| < 1 / 4 by simp [hc])] with x hx
    have hup := upTurn_crescentTurn hx
    simp [liftedCrescent, crescent_eq_circle, hup, radialTurn_eq_zero_of_upTurn hup]
  exact deriv_crescent_ne_zero u (hev.deriv_eq ▸ h0)

private lemma exists_linearise : ∃ R, ∀ (G : Link) (a : E), (∀ k t, R < ‖G.curve k t - a‖) →
    ∃ ψ : AmbientIsotopy, (∀ k t, ψ.toFun 1 (G.curve k t) = G.curve k t) ∧
      ∀ t, ψ.toFun 1 (crescent t + a) =
        circle (exp (cos (2 * π * t))) 0 (crescentTurn t) + a := by
  set σ : ℝ → ℝ → ℝ := fun w c => (1 - w) * step c + w * c
  have hσs : ∀ w ∈ Icc (0 : ℝ) 1, ∀ c, (0 < c → 0 < σ w c) ∧ (c < 0 → σ w c < 0) := fun w hw c => by
    rcases hw.2.eq_or_lt with rfl | h
    · simp [σ]
    · refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> simp only [σ]
      · nlinarith [mul_pos (sub_pos.2 h) (step_pos hc), mul_nonneg hw.1 hc.le]
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h) (step_neg hc),
          mul_nonpos_of_nonneg_of_nonpos hw.1 hc.le]
  have hc2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => cos (2 * π * q.2) := by fun_prop
  refine (exists_family_isotopy
    (H := fun w u => circle (exp (σ w (cos (2 * π * u)))) 0 (crescentTurn u))
    (contDiff_circle_comp (((contDiff_const.sub contDiff_fst).mul (contDiff_step.comp hc2)).add
      (contDiff_fst.mul hc2)).exp contDiff_const (contDiff_crescentTurn.comp contDiff_snd))
    (fun w u => by simp [mul_add, crescentTurn_periodic u]) (fun w hw u h0 => ?_)
    (fun w hw s t e => ?_)).imp fun R hR G a hG =>
    (hR G a hG).imp fun ψ hψ => ⟨hψ.1, fun t => ?main⟩
  case main =>
    simpa [σ, crescent_eq_circle, crescentRadius] using hψ.2 t
  · -- the velocity
    have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * π)
    have hrd : ∀ x, HasDerivAt (σ w) ((1 - w) * deriv step x + w * 1) x := fun x =>
      ((contDiff_step.differentiable (by simp) x).hasDerivAt.const_mul _).add
        ((hasDerivAt_id x).const_mul w)
    have hρ := ((hrd _).comp u hl.cos).exp
    have hρs : ContDiff ℝ ∞ fun u => exp (σ w (cos (2 * π * u))) :=
      ((contDiff_const.mul (contDiff_step.comp (by fun_prop))).add
        (contDiff_const.mul (by fun_prop))).exp
    have e := angular_deriv hρs (contDiff_const (c := (0 : ℝ))) contDiff_crescentTurn u
    rw [h0, deriv_crescentTurn] at e
    have hc : cos (2 * π * u) = 0 := by
      simpa [angular, exp_ne_zero, pi_ne_zero] using e.symm
    obtain ⟨d, hd0, hd'⟩ := hasDerivAt_step_zero
    simp only [Function.comp_apply, hc, hd'.deriv, mul_one] at hρ
    have hs : sin (2 * π * u) ≠ 0 := fun h => by simpa [h, hc] using sin_sq_add_cos_sq (2 * π * u)
    have hd := ((contDiff_circle_comp hρs (contDiff_const (c := (0 : ℝ)))
      contDiff_crescentTurn).differentiable (by simp) u).hasDerivAt
    rw [h0] at hd
    -- the derivative of the squared distance from the axis vanishes
    have hsq : HasDerivAt (fun u => exp (σ w (cos (2 * π * u))) ^ 2) 0 u := by
      have h0' := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd
      have h1' := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd
      refine ((h0'.pow 2).add (h1'.pow 2)).congr_of_eventuallyEq
        (.of_forall fun x => ?_) |>.congr_deriv
        (by simp)
      simp [circle]
      linear_combination -exp (σ w (cos (2 * π * x))) ^ 2 *
        sin_sq_add_cos_sq (2 * π * crescentTurn x)
    have := (hρ.pow 2).unique hsq
    simp [exp_ne_zero, pi_ne_zero, hs] at this
    rcases hw.2.eq_or_lt with rfl | h
    · simp at this
    · nlinarith [mul_pos (sub_pos.2 h) hd0, hw.1]
  · obtain ⟨hr, -, k, hk⟩ := circle_eq_imp (exp_pos _) (exp_pos _) e
    have b1 := abs_le.1 (abs_sin_le_one (2 * π * s))
    have b2 := abs_le.1 (abs_sin_le_one (2 * π * t))
    have hp := pi_pos
    have h' : crescentAngle t = crescentAngle s + 2 * π * k := by
      rw [← two_pi_mul_crescentTurn, ← two_pi_mul_crescentTurn, hk]; ring
    unfold crescentAngle at h'
    have hk0 : k = 0 := by
      have hk1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith
      have hk2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith
      rw [Int.cast_lt] at hk1 hk2
      omega
    subst hk0
    have hsin : sin (2 * π * s) = sin (2 * π * t) := by
      apply mul_left_cancel₀ (by positivity : (3 * π / 4 : ℝ) ≠ 0)
      push_cast at h'
      linarith
    have hσe := exp_injective hr
    refine exists_int_of_cos_sin ?_ hsin
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cos (2 * π * s) ^ 2 = cos (2 * π * t) ^ 2 by
      rw [cos_sq', cos_sq', hsin]) with h | h
    · exact h
    rcases lt_trichotomy (cos (2 * π * t)) 0 with hc | hc | hc
    · linarith [(hσs w hw _).2 hc, (hσs w hw (cos (2 * π * s))).1 (by linarith)]
    · simpa [hc] using h
    · linarith [(hσs w hw _).1 hc, (hσs w hw (cos (2 * π * s))).2 (by linarith)]

/-- The point of the ellipse with semiaxes `1` and `3π/4`. -/
private def ellipsePoint (t : ℝ) : ℂ :=
  ⟨cos (2 * π * t), 3 * π / 4 * sin (2 * π * t)⟩

private lemma ellipsePoint_eq_imp {s t : ℝ} (h : ellipsePoint s = ellipsePoint t) :
    ∃ k : ℤ, t = s + k := by
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp [ellipsePoint, pi_ne_zero] at h0 h1
  exact exists_int_of_cos_sin h0 h1

private lemma hasDerivAt_ellipsePoint (t : ℝ) : ∃ w, w ≠ 0 ∧ HasDerivAt ellipsePoint w t := by
  have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  refine ⟨_, fun h0 => ?_, (hl.cos.ofReal_comp.add
    (((hl.sin).const_mul (3 * π / 4)).ofReal_comp.mul_const Complex.I)).congr_of_eventuallyEq
      (.of_forall fun x => by
        apply Complex.ext <;>
          simp [ellipsePoint, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_mul])⟩
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp [pi_ne_zero, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_mul] at h1 h2
  simpa [h1, h2] using sin_sq_add_cos_sq (2 * π * t)

private lemma exists_shrink : ∃ R, ∀ (G : Link) (a : E), (∀ k t, R < ‖G.curve k t - a‖) →
    ∃ ψ : AmbientIsotopy, (∀ k t, ψ.toFun 1 (G.curve k t) = G.curve k t) ∧
      ∀ t, ψ.toFun 1 (circle (exp (cos (2 * π * t))) 0 (crescentTurn t) + a) =
        point (-(1 + ellipsePoint t)) 0 + a := by
  set φ : ℂ → ℂ := dslope Complex.exp 0
  have hφ : ContDiff ℝ ∞ φ := by
    have h : Differentiable ℂ φ := differentiableOn_univ.1
      ((Complex.differentiableOn_dslope univ_mem).2 Complex.differentiable_exp.differentiableOn)
    exact h.contDiff.restrict_scalars ℝ
  have hmul : ∀ z, z * φ z = Complex.exp z - 1 := fun z => by
    simpa using sub_smul_dslope Complex.exp 0 z
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ => ellipsePoint q.2 := by
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      (f := fun q : ℝ × ℝ => (cos (2 * π * q.2), 3 * π / 4 * sin (2 * π * q.2))) (by fun_prop)
  refine (exists_family_isotopy
    (H := fun r u => point (-(1 + ellipsePoint u * φ (((1 - r : ℝ) : ℂ) * ellipsePoint u))) 0)
    (contDiff_point ((contDiff_const.add (hw.mul (hφ.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub contDiff_fst)).mul hw)))).neg) contDiff_const)
    (fun r u => by simp [ellipsePoint, mul_add]) (fun r hr u => ?_)
      (fun r hr s t e => ?_)).imp fun R hR G a hG =>
    (hR G a hG).imp fun ψ hψ => ⟨hψ.1, fun t => ?main⟩
  case main =>
    have h0 : φ 0 = 1 := by simp [φ, dslope_same]
    have h1 := hψ.2 t
    simp only [sub_zero, Complex.ofReal_one, one_mul, sub_self, Complex.ofReal_zero, zero_mul, h0,
      mul_one, hmul, add_sub_cancel] at h1
    rw [← h1]
    congr 2
    ext j
    have he := two_pi_mul_crescentTurn t
    fin_cases j <;> simp [circle, point, ellipsePoint, he, crescentAngle, add_comm π,
      Complex.exp_re, Complex.exp_im]
  · obtain ⟨w, hw0, hwd⟩ := hasDerivAt_ellipsePoint u
    intro h0
    set c : ℂ := ((1 - r : ℝ) : ℂ)
    have key : ∀ {g : ℝ → ℂ} {g' : ℂ}, HasDerivAt g g' u →
        (∀ x, g x = 1 + ellipsePoint x * φ (c * ellipsePoint x)) → g' = 0 :=
          fun {g g'} hg hgeq => by
      have h1 := (hasDerivAt_point hg.neg (hasDerivAt_const u (0 : ℝ))).deriv
      rw [show (fun x => point ((-g) x) 0) = _ from funext fun x => by
        rw [Pi.neg_apply, hgeq x]] at h1
      have h2 := h1.symm.trans h0
      rw [show (0 : E) = point 0 0 by ext j; fin_cases j <;> simp [point], point_eq_iff] at h2
      simpa using h2.1
    rcases eq_or_ne c 0 with hc | hc
    · exact hw0 (key (hwd.const_add 1) fun x => by simp [hc, φ, dslope_same])
    · have hg : HasDerivAt (fun x => 1 + c⁻¹ * (Complex.exp (c * ellipsePoint x) - 1))
          (c⁻¹ * (Complex.exp (c * ellipsePoint u) * (c * w))) u :=
        ((((Complex.hasDerivAt_exp _).comp u (hwd.const_mul c)).sub_const 1).const_mul _).const_add 1
      have := key hg fun x => by
        rw [← hmul, mul_assoc c, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc, one_mul]
      simp [hc, hw0, Complex.exp_ne_zero] at this
  · obtain ⟨hz, -⟩ := point_eq_iff.1 e
    rw [neg_inj, add_right_inj] at hz
    refine ellipsePoint_eq_imp ?_
    set c : ℂ := ((1 - r : ℝ) : ℂ) with hcdef
    rcases eq_or_ne c 0 with hc | hc
    · simpa [hc, φ, dslope_same] using hz
    have he : Complex.exp (c * ellipsePoint s) = Complex.exp (c * ellipsePoint t) := by
      have h1 := hmul (c * ellipsePoint s)
      have h2 := hmul (c * ellipsePoint t)
      linear_combination -h1 + h2 + c * hz
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him := congrArg Complex.im hm
    simp [hcdef, ellipsePoint] at him
    have b1 := abs_le.1 (abs_sin_le_one (2 * π * s))
    have b2 := abs_le.1 (abs_sin_le_one (2 * π * t))
    have hp := pi_pos
    have hr0 : 0 ≤ 1 - r ∧ 1 - r ≤ 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hd1 : (1 - r) * (sin (2 * π * s) - sin (2 * π * t)) ≤ 2 := by nlinarith
    have hd2 : -2 ≤ (1 - r) * (sin (2 * π * s) - sin (2 * π * t)) := by nlinarith
    have hk1 : ((-1 : ℤ) : ℝ) < m := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hd2 hp.le]
    have hk2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hd1 hp.le]
    rw [Int.cast_lt] at hk1 hk2
    obtain rfl : m = 0 := by omega
    exact mul_left_cancel₀ hc (by simpa using hm)

private lemma exists_round : ∃ R, ∀ (G : Link) (a : E), (∀ k t, R < ‖G.curve k t - a‖) →
    ∃ ψ : AmbientIsotopy, (∀ k t, ψ.toFun 1 (G.curve k t) = G.curve k t) ∧
      ∀ t, ψ.toFun 1 (point (-(1 + ellipsePoint t)) 0 + a) =
        circle (exp (-1)) 0 (t + 1 / 2) + a := by
  set e₁ := exp (-1)
  have he : 0 < e₁ := exp_pos _
  set A : ℝ → ℝ := fun r => (1 - r) + r * e₁
  set B : ℝ → ℝ := fun r => (1 - r) * (3 * π / 4) + r * e₁
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < A r ∧ 0 < B r := fun r hr => by
    have hB : (0 : ℝ) < 3 * π / 4 := by positivity
    rcases hr.2.eq_or_lt with rfl | h
    · simp [A, B, he]
    · have h' := sub_pos.2 h
      constructor <;> simp only [A, B] <;>
        nlinarith [mul_pos h' hB, mul_nonneg hr.1 he.le]
  refine (exists_family_isotopy
    (H := fun r u => (!₂[-(1 - r) - A r * cos (2 * π * u), -(B r * sin (2 * π * u)), 0] : E))
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [uncurry, A, B] <;> fun_prop)
    (fun r u => by simp [mul_add]) (fun r hr u h0 => ?_)
      (fun r hr s t e => ?_)).imp fun R hR G a hG =>
    (hR G a hG).imp fun ψ hψ => ⟨hψ.1, fun t => ?main⟩
  case main =>
    have h1 := hψ.2 t
    simp only [A, B] at h1
    rw [show point (-(1 + ellipsePoint t)) 0 = _ from ?_, h1]
    · congr 1
      ext j
      fin_cases j <;> simp [circle, e₁, mul_add, show 2 * π * (2 : ℝ)⁻¹ = π by ring]
    · ext j
      fin_cases j <;> simp [point, ellipsePoint]
      ring
  · have hd : HasDerivAt (fun u : ℝ =>
        point ⟨-(1 - r) - A r * cos (2 * π * u), -(B r * sin (2 * π * u))⟩ 0)
        (deriv (fun u : ℝ => (!₂[-(1 - r) - A r * cos (2 * π * u), -(B r * sin (2 * π * u)), 0] : E)) u)
        u := ((contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop :
          ContDiff ℝ ∞ fun u : ℝ =>
            (!₂[-(1 - r) - A r * cos (2 * π * u), -(B r * sin (2 * π * u)), 0] : E)).differentiable
              (by simp) u).hasDerivAt
    rw [h0] at hd
    have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * π)
    have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd
    have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd
    simp [Function.comp_def, point] at hx hy
    have e0 := hx.unique ((hl.cos.const_mul (A r)).const_sub (r - 1))
    have e1 := hy.unique (hl.sin.const_mul (B r)).neg
    simp [(hpos r hr).1.ne', (hpos r hr).2.ne', pi_ne_zero] at e0 e1
    simpa [e0, e1] using sin_sq_add_cos_sq (2 * π * u)
  · have h0 := congrArg (fun p : E => p 0) e
    have h1 := congrArg (fun p : E => p 1) e
    simp [(hpos r hr).1.ne', (hpos r hr).2.ne'] at h0 h1
    exact exists_int_of_cos_sin h0 h1

/-- The twisted crescent, anywhere, is carried to the inner circle by an isotopy which fixes any
link far enough from it. -/
theorem exists_twistedCrescent_shrink :
    ∃ R, ∀ (G : Link) (a : EuclideanSpace ℝ (Fin 3)), (∀ k t, R < ‖G.curve k t - a‖) →
      ∃ ψ : AmbientIsotopy, (∀ k t, ψ.toFun 1 (G.curve k t) = G.curve k t) ∧
        ψ.toFun 1 '' range (fun t => twistedCrescent t + a) =
          range fun t => circle (exp (-1)) 0 t + a := by
  obtain ⟨R₁, h₁⟩ := exists_flatten
  obtain ⟨R₂, h₂⟩ := exists_linearise
  obtain ⟨R₃, h₃⟩ := exists_shrink
  obtain ⟨R₄, h₄⟩ := exists_round
  refine ⟨max (max R₁ R₂) (max R₃ R₄), fun G a hG => ?_⟩
  simp only [max_lt_iff] at hG
  obtain ⟨ψ₁, f₁, g₁⟩ := h₁ G a fun k t => (hG k t).1.1
  obtain ⟨ψ₂, f₂, g₂⟩ := h₂ G a fun k t => (hG k t).1.2
  obtain ⟨ψ₃, f₃, g₃⟩ := h₃ G a fun k t => (hG k t).2.1
  obtain ⟨ψ₄, f₄, g₄⟩ := h₄ G a fun k t => (hG k t).2.2
  refine ⟨((ψ₁.trans ψ₂).trans ψ₃).trans ψ₄, fun k t => ?_, ?_⟩
  · show ψ₄.toFun 1 (ψ₃.toFun 1 (ψ₂.toFun 1 (ψ₁.toFun 1 (G.curve k t)))) = _
    rw [f₁, f₂, f₃, f₄]
  · rw [← range_comp, ← ((Equiv.addRight (1 / 2 : ℝ)).surjective.range_comp
      fun t => circle (exp (-1)) 0 t + a)]
    refine congrArg range (funext fun t => ?_)
    show ψ₄.toFun 1 (ψ₃.toFun 1 (ψ₂.toFun 1 (ψ₁.toFun 1 (twistedCrescent t + a)))) = _
    rw [g₁, g₂, g₃, g₄]
    rfl

end Canon.SurgeryExamples
