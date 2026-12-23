import Canon.Other.Proofs.Lemmas.Knot.Framing.Turns
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.FrameField
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TwistedSlide

/-!
# The inner circle slid over the twisted one, among other components

The inner circle of the crescent band has framings of every framing number that are vertical
where the first coordinate is not negative. With such a framing, and with other components out
of the way, it slides over the outer circle of framing number `-1` and becomes the twisted
crescent, with a framing number one less.

## Main results

* `Canon.SurgeryExamples.exists_innerFraming`
* `Canon.SurgeryExamples.exists_isBandedAlong_twistedCrescent`
-/

noncomputable section

open Set Function Real Metric
open scoped ContDiff

namespace Canon.SurgeryExamples

open SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma inner_isShadowImmersed : IsShadowImmersed (circle (exp (-1)) 0) := by
  refine ⟨contDiff_circle _ _, circle_periodic _ _, fun t => ?_⟩
  simp only [deriv_circle, Matrix.cons_val]
  rw [show (exp (-1) * (-sin (2 * π * t) * (2 * π))) ^ 2 +
      (exp (-1) * (cos (2 * π * t) * (2 * π))) ^ 2 = (exp (-1) * (2 * π)) ^ 2 by
    linear_combination (exp (-1) * (2 * π)) ^ 2 * sin_sq_add_cos_sq (2 * π * t)]
  positivity

/-- The inner circle has framings of every framing number which are vertical where the first
coordinate is not negative and nowhere have a part along the circle. -/
theorem exists_innerFraming (n : ℤ) : ∃ v, IsFraming (circle (exp (-1)) 0) v ∧
    HasPushOffLinking (circle (exp (-1)) 0) v n ∧
    (∀ t, 0 ≤ cos (2 * π * t) → v t = ez) ∧ ∀ t, angular t (v t) = 0 := by
  set γ := circle (exp (-1)) 0
  have hγ : IsShadowImmersed γ := inner_isShadowImmersed
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k := fun s t h =>
    (circle_eq_imp (exp_pos _) (exp_pos _) h).2.2
  obtain ⟨K, hK⟩ := hγ.exists_hasPushOffLinking_turned hinj (t₀ := 0) fun s h₀ h₁ => by
    obtain ⟨k, hk⟩ := hinj 0 s (PiLp.ext fun j => by
      fin_cases j
      exacts [h₀.symm, h₁.symm, by simp [γ, circle]])
    exact ⟨k, hk⟩
  set f : ℝ → ℝ := fun t => smoothTransition (4 * t - 3 / 2)
  have hf0 : ∀ t ≤ 3 / 8, f t = 0 := fun t ht => smoothTransition.zero_of_nonpos (by linarith)
  have hf1 : ∀ t, 1 - 3 / 8 ≤ t → f t = 1 := fun t ht =>
    smoothTransition.one_of_one_le (by linarith)
  set S := turnStaircase 1 f
  have hS : ContDiff ℝ ∞ S := contDiff_turnStaircase (n := 1) (κ := 3 / 8) (by norm_num)
    (by norm_num)
    (smoothTransition.contDiff.comp (by fun_prop)) hf0 (by simpa using hf1)
  set θ : ℝ → ℝ := fun t => π / 2 + (n - K : ℤ) * (2 * π) * S t
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.add (contDiff_const.mul hS)
  have hθk : ∀ t, θ (t + 1) = θ t + (n - K : ℤ) * (2 * π) := fun t => by
    simp only [θ, S, turnStaircase_add_one]
    push_cast
    ring
  refine ⟨Canon.turnedField γ θ, hγ.isFraming_turnedField hθ hθk, ?_, fun t ht => ?_, fun t => ?_⟩
  · have h := hγ.areFramingsHomotopic_turnedField (r := fun _ => 0) contDiff_const (fun _ => rfl)
      (φ := fun t => ((n - K : ℤ) : ℝ) * (2 * π) * t) (by fun_prop) hθ (k := n - K)
      (fun t => by ring) hθk
    obtain ⟨W, hW, hWf, h0, h1⟩ := h
    rw [← h1]
    refine HasPushOffLinking.of_family (Γ := fun _ => γ) ((contDiff_circle _ _).comp contDiff_snd)
      hW (fun _ => circle_periodic _ _) (fun _ => hinj)
      (fun _ => deriv_circle_ne_zero (exp_ne_zero _) _) hWf ?_
    rw [h0]
    simpa [Canon.turnedField] using hK (n - K)
  · -- the staircase stands at an integer
    obtain ⟨m, hm⟩ : ∃ m : ℤ, S t = m := by
      rcases le_or_gt (Int.fract t) (3 / 8) with h | h
      · exact ⟨⌊t⌋, by simp [S, turnStaircase, hf0 _ h]⟩
      rcases le_or_gt (1 - 3 / 8) (Int.fract t) with h' | h'
      · exact ⟨⌊t⌋ + 1, by simp [S, turnStaircase, hf1 _ h']⟩
      exfalso
      have hneg : cos (2 * π * Int.fract t) < 0 :=
        cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      rw [show 2 * π * Int.fract t = 2 * π * t - ⌊t⌋ * (2 * π) by rw [Int.fract]; ring,
        cos_sub_int_mul_two_pi] at hneg
      linarith
    have e : θ t = π / 2 + ((n - K) * m : ℤ) * (2 * π) := by
      simp only [θ, hm]
      push_cast
      ring
    ext j
    simp only [Canon.turnedField, normalField, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
      cos_pi_div_two, sin_pi_div_two]
    fin_cases j <;> simp [ez]
  · simp [angular, Canon.turnedField, normalField, blackboardField, γ, deriv_circle]
    ring

/-- The framing of the twisted crescent that follows `v` along its inner side. -/
def slidFraming (v : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  twistedCrescentFraming u + (1 - outerPart u) • (v (crescentTurn u) - ez)

variable {v : ℝ → E} (hv : IsFraming (circle (exp (-1)) 0) v)
  (hup : ∀ t, 0 ≤ cos (2 * π * t) → v t = ez) (hang : ∀ t, angular t (v t) = 0)

include hup in
private lemma slidFraming_cases (u : ℝ) :
    slidFraming v u = twistedCrescentFraming u ∨
      (outerPart u = 0 ∧ slidFraming v u = v (crescentTurn u)) := by
  rcases lt_or_ge |cos (2 * π * u)| (1 / 4) with h | h
  · left
    simp [slidFraming, hup _ (cos_crescentTurn_pos h).le]
  rcases le_abs'.1 h with h | h
  · have ho : outerPart u = 0 := smoothTransition.zero_of_nonpos (by linarith)
    exact .inr ⟨ho, by simp [slidFraming, ho, (twistedCrescent_eq (.inr ho)).2]⟩
  · left
    simp [slidFraming, show outerPart u = 1 from smoothTransition.one_of_one_le (by linarith)]

include hv hup hang in
/-- The slid framing is a framing of the twisted crescent. -/
theorem isFraming_slidFraming : IsFraming twistedCrescent (slidFraming v) := by
  refine ⟨contDiff_twistedCrescentFraming.add ((contDiff_const.sub contDiff_outerPart).smul
    ((hv.smooth.comp contDiff_crescentTurn).sub contDiff_const)), fun u => ?_, fun u c e => ?_⟩
  · simp [slidFraming, twistedCrescentFraming_periodic u, outerPart_periodic u,
      crescentTurn_periodic u]
  rcases slidFraming_cases hup u with h | ⟨ho, h⟩ <;> rw [h] at e
  · exact twistedCrescentFraming_ne_smul u c e
  · have e' := congrArg (angular (crescentTurn u)) e
    rw [hang] at e'
    have hc : c * (slidRadius u * (3 * π / 4 * cos (2 * π * u) * (2 * π))) = 0 := by
      rw [← twistedCrescent_dot, e']
      simp [angular]
      ring
    rcases mul_eq_zero.1 hc with rfl | hc
    · exact hv.ne_smul_deriv (crescentTurn u) 0 (by simpa using e)
    · have h0 : cos (2 * π * u) = 0 := by simpa [(slidRadius_pos u).ne', pi_ne_zero] using hc
      have : (0 : ℝ) < outerPart u := smoothTransition.pos_of_pos (by rw [h0]; norm_num)
      linarith

include hv hup hang in
/-- Among components that keep off the band, the annulus of the outer circle and the crescent,
the inner circle slides over the outer one and becomes the twisted crescent. Its framing number
falls by one. -/
theorem exists_isBandedAlong_twistedCrescent {F : SpatialFramedLink}
    {i j : Fin F.numComponents} (hij : i ≠ j) (hi : F.curve i = circle (exp (-1)) 0)
    (hiv : F.framing i = v) (hj : F.curve j = circle (exp 1) (-3)) (hjv : F.framing j = twistVec)
    (hband : ∀ k, k ≠ i → k ≠ j → Disjoint (range (F.curve k)) (chart '' bandCube))
    (hann : ∀ k, k ≠ i → k ≠ j → ∀ s ∈ Icc (0 : ℝ) 3, ∀ t u,
      twistedBefore.pushOff (1 : Fin 2) s t ≠ F.curve k u)
    (hcres : ∀ k, k ≠ i → k ≠ j → ∀ t u, twistedCrescent t ≠ F.curve k u) :
    ∃ h : F.FitsAt i twistedCrescent (slidFraming v),
      F.IsHandleSlide (replace h) ∧ (∀ k, k ≠ i → (replace h).framingNumber k = F.framingNumber k) ∧
      (replace h).framingNumber i = F.framingNumber i - 1 := by
  have hpush : ∀ s, F.pushOff j s = twistedBefore.pushOff (1 : Fin 2) s := fun s => by
    funext t
    simp only [pushOff, hj, hjv]
    rfl
  obtain ⟨-, ⟨hε, hind, hinj, hne⟩, hs, hφi, hφd, -, hout₀, h₁, h₂, hann₀, hrange, hins, -, hv₂,
    -, -, hk₂⟩ := twistedBefore_isBandedAlong
  have hjk : ∀ k, k ≠ i → k = j ∨ (k ≠ i ∧ k ≠ j) := fun k hk =>
    (eq_or_ne k j).imp_right fun h => ⟨hk, h⟩
  have hfit : F.FitsAt i twistedCrescent (slidFraming v) :=
    ⟨contDiff_twistedCrescent, twistedCrescent_periodic, deriv_twistedCrescent_ne_zero,
      fun s t h => twistedCrescent_eq_imp h, fun k hk s t => by
        rcases hjk k hk with rfl | ⟨h, h'⟩
        · rw [hj]; exact twistedCrescent_ne_outer s t
        · exact hcres k h h' s t,
      isFraming_slidFraming hv hup hang⟩
  have hBi : (replace hfit).curve i = twistedCrescent := replace_curve_self hfit
  have hBv : (replace hfit).framing i = slidFraming v := replace_framing_self hfit
  have hwidth : F.IsParallelWidth j 3 := by
    refine ⟨hε, fun s hs' t => ?_, fun s hs' r hr t u h => ?_, fun k hk s hs' t u => ?_⟩
    · rw [hpush, hjv]
      exact hind s hs' t
    · rw [hpush, hpush] at h
      exact hinj s hs' r hr t u h
    · rw [hpush]
      rcases eq_or_ne k i with rfl | hki
      · rw [hi]
        exact hne (0 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide) s hs' t u
      · exact hann k hki hk s hs' t u
  have hband' : F.IsBandedAlong (replace hfit) (Equiv.refl _) i j 3 chart := by
    refine ⟨hij, hwidth, hs, hφi, hφd, fun k hk => ⟨replace_curve_of_ne hfit hk,
      replace_framing_of_ne hfit hk⟩, fun k hk => ?_, by rw [hi]; exact h₁, by rw [hpush]; exact h₂,
      fun s hs' t q hq hq0 => by rw [hpush]; exact hann₀ s hs' t q hq hq0,
      ?_, ?_, fun t q hq e => ?_, fun t q hq e => ?_, fun t q hq e => ?_, fun t s _ e => ?_,
      fun t s hn e => ?_⟩
    · rcases hjk k hk with rfl | ⟨h, h'⟩
      · rw [hj]
        exact hout₀ (1 : Fin 2) (show (1 : Fin 2) ≠ 0 by decide)
      · exact hband k h h'
    · show range ((replace hfit).curve i) \ _ = _
      rw [hBi, hi, hpush]
      exact hrange
    · show chart ⁻¹' range ((replace hfit).curve i) ∩ _ ⊆ _
      rw [hBi]
      exact hins
    · rw [hi] at e
      have hx := chart_zero_pos q
      rw [e] at hx
      simp [circle] at hx
      refine ⟨1, one_pos, ?_⟩
      rw [hiv, hup t (by nlinarith [exp_pos (-1)]), one_smul]
      exact (fderiv_chart_ez q).symm
    · rw [hpush] at e
      rw [hjv]
      exact hv₂ t q hq e
    · show ∃ c : ℝ, 0 < c ∧ (replace hfit).framing i t = _
      replace e : chart q = twistedCrescent t := e.trans (congrFun hBi t)
      refine ⟨1, one_pos, ?_⟩
      rw [hBv, one_smul]
      have hx := chart_zero_pos q
      rw [e] at hx
      simp [twistedCrescent, circle] at hx
      have hc : 0 ≤ cos (2 * π * crescentTurn t) := by nlinarith [slidRadius_pos t]
      simp only [slidFraming, hup _ hc, sub_self, smul_zero, add_zero]
      exact ((twistedCrescent_of_chart e.symm).2).trans (fderiv_chart_ez q).symm
    · show ∃ c : ℝ, 0 < c ∧ (replace hfit).framing i t = _
      have e' : twistedCrescent t = circle (exp (-1)) 0 s :=
        (congrFun hBi t).symm.trans (e.trans (congrFun hi s))
      obtain ⟨hr, -, k, hk⟩ := circle_eq_imp (slidRadius_pos t) (exp_pos _) e'
      have ho : outerPart t = 0 := by
        rcases twistedCrescent_cases t with c | c | c
        · simp [slidRadius, radialTurn_eq_zero_of_upTurn c, crescentRadius_eq] at hr
          linarith
        · exact c
        · rw [slidRadius, crescentRadius_eq, c] at hr
          have := pushOff_radius_gt (show (3 : ℝ) ∈ Icc (0 : ℝ) 3 by norm_num) (crescentTurn t)
          norm_num at hr
          linarith [exp_neg_one_lt]
      refine ⟨1, one_pos, ?_⟩
      rw [hBv, hiv, one_smul, slidFraming, ho, (twistedCrescent_eq (.inr ho)).2, hk,
        show v (crescentTurn t + k) = v (crescentTurn t) by simpa using hv.periodic.int_mul k _]
      simp
    · show ∃ c : ℝ, 0 < c ∧ (replace hfit).framing i t = _
      have e' : twistedCrescent t = twistedBefore.pushOff (1 : Fin 2) 3 s :=
        (congrFun hBi t).symm.trans (e.trans (congrFun (hpush 3) s))
      have ho : outerPart t = 1 := by
        rw [pushOff_twistedBefore] at e'
        obtain ⟨hr, -, k, hk⟩ := circle_eq_imp (slidRadius_pos t)
          (zero_lt_one.trans (pushOff_radius_gt (by norm_num) s)) e'
        rw [hk, periodic_add_int radialTurn_periodic] at hr
        rcases twistedCrescent_cases t with c | c | c
        · simp [slidRadius, radialTurn_eq_zero_of_upTurn c, crescentRadius_eq] at hr
          linarith
        · simp [slidRadius, crescentRadius_eq, c] at hr
          have := pushOff_radius_gt (show (3 : ℝ) ∈ Icc (0 : ℝ) 3 by norm_num) (crescentTurn t)
          linarith [exp_neg_one_lt]
        · exact c
      obtain ⟨c, hc, hw⟩ := hk₂ t s (by
        show twistedCrescent t ∉ _
        rw [← congrFun hBi t]
        exact hn) e'
      refine ⟨c, hc, ?_⟩
      rw [hBv, slidFraming, ho, hjv]
      rw [sub_self, zero_smul, add_zero]
      exact hw
  obtain ⟨a, b, hkeep, -, hii⟩ := exists_linkingMatrix_of_isBandedAlong hband'
  have hdiag : ∀ (G : SpatialFramedLink) k, G.linkingMatrix k k = G.framingNumber k := fun G k =>
    dif_pos rfl
  refine ⟨hfit, ⟨F, replace hfit, F.isIsotopicUnoriented_refl, ⟨_, i, j, 3, chart, hband'⟩,
    (replace hfit).isIsotopicUnoriented_refl⟩, fun k hk => ?_, ?_⟩
  · exact ((hdiag (replace hfit) k).symm.trans (hkeep k k hk hk)).trans (hdiag F k)
  · have hlk : F.linkingMatrix i j = 0 := by
      rw [linkingMatrix, dif_neg hij]
      refine linkingNumber_eq_of_eq_intCast _ (k := 0) ?_
      show gaussLinkingIntegral (F.curve i) (F.curve j) = _
      rw [hi, hj, Int.cast_zero, show circle (exp (-1)) 0 = fun t =>
        (!₂[exp (-1) * (rimPoint t).re, exp (-1) * (rimPoint t).im, 0] : E) from funext fun t => by
          simp only [circle, rimPoint_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]]
      refine gaussLinkingIntegral_eq_zero_of_disc
        (η := fun z : ℂ => (!₂[exp (-1) * z.re, exp (-1) * z.im, 0] : E))
        (contDiff_euclidean.2 fun l => by
          fin_cases l <;> simp
          exacts [contDiff_const.mul Complex.reCLM.contDiff,
            contDiff_const.mul Complex.imCLM.contDiff, contDiff_const])
        ((contDiff_circle _ _).of_le (by simp)) (circle_periodic _ _) fun z _ t e => ?_
      have := congrArg (fun p : E => p 2) e
      simp [circle] at this
    have hjn : F.framingNumber j = -1 := by
      refine framingNumber_eq_of_hasPushOffLinking F _ ?_
      rw [hj, hjv, ← framingNumber_twistedBefore]
      exact twistedBefore.hasPushOffLinking_framingNumber (1 : Fin 2)
    refine ((hdiag (replace hfit) i).symm.trans hii).trans ?_
    rw [hdiag, hdiag, hlk, hjn]
    ring

end Canon.SurgeryExamples
