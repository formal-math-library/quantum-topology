import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Cancel.Loop

/-!
# A parallel pair in a tube

Two components are a parallel pair when in coordinates round the lower one, affine across it, the
upper one keeps to the position `1 + 2i`, the lower one is framed by the turning factor and the
upper one by its conjugate, and no other component comes near. The loops round the crossing of
the annulus between them may stand in the place of the upper component.

## Main definitions

* `LayerCancel.ParallelPair L i j`;
* `LayerCancel.ParallelPair.loopCurve`: the loops in space.

## Main results

* `LayerCancel.ParallelPair.fitsAt_loop`.
-/

noncomputable section

open Set Function Complex
open scoped ContDiff

namespace Canon.LayerCancel

open LayerCrossing (turnFactor)

/-- Two components of a framed link in coordinates round the second: the first is parallel to it
at the position `1 + 2i`, their framings turn once in opposite senses, and nothing else comes
near. -/
structure ParallelPair (L : SpatialFramedLink) (i j : Fin L.numComponents) where
  /-- The coordinates. -/
  chart : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)
  ne : i ≠ j
  contDiff_chart : ContDiff ℝ ∞ chart
  periodic_chart : ∀ t w, chart (t + 1, w) = chart (t, w)
  injective_mod : ∀ x y, chart x = chart y → x.2 = y.2 ∧ ∃ n : ℤ, y.1 = x.1 + n
  injective_fderiv : ∀ x, Injective (fderiv ℝ chart x)
  affine : ∀ t w, ‖w‖ ≤ 8 → chart (t, w) = chart (t, 0) + fderiv ℝ chart (t, 0) (0, w)
  curve_upper : ∀ t, L.curve i t = chart (t, far)
  framing_upper : ∀ t,
    L.framing i t = fderiv ℝ chart (t, far) (0, starRingEnd ℂ (turnFactor t))
  curve_lower : ∀ t, L.curve j t = chart (t, 0)
  framing_lower : ∀ t, L.framing j t = fderiv ℝ chart (t, 0) (0, turnFactor t)
  others : ∀ k, k ≠ i → k ≠ j → ∀ t x, ‖x.2‖ ≤ 8 → L.curve k t ≠ chart x

/-- A direction along the annulus is not the constant direction across the core. -/
theorem annulus_direction_ne_one (t a b c : ℝ) :
    ((a, b • (turnFactor t - far) + (a * c) • (I * turnFactor t)) : ℝ × ℂ) ≠ (0, 1) := fun h => by
  obtain ⟨ha, hw⟩ := Prod.ext_iff.1 h
  simp only at ha hw
  rw [ha, zero_mul, zero_smul, add_zero] at hw
  obtain ⟨hre, him⟩ := Complex.ext_iff.1 hw
  simp only [real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
    one_re, one_im, mul_eq_zero] at hre him
  rw [him.resolve_right (turnFactor_sub_far_im_neg t).ne] at hre
  simp at hre

/-- The constant direction is never tangent to a loop in the annulus. -/
theorem one_ne_smul_deriv_loop (p : ℝ × ℝ) (u τ r : ℝ) :
    ((0, 1) : ℝ × ℂ) ≠ r • deriv (fun x => annulus (loop p u x)) τ := fun h => by
  have hd := hasDerivAt_annulus (a := 2 * Real.pi * (loopVelocity u τ).1)
    (b := 2 * Real.pi * (loopVelocity u τ).2) (hasDerivAt_loop p u τ)
  rw [hd.deriv, Prod.smul_mk, smul_add, smul_smul, smul_smul, smul_eq_mul] at h
  refine annulus_direction_ne_one (loop p u τ).1 (r * (2 * Real.pi * (loopVelocity u τ).1))
    (r * (2 * Real.pi * (loopVelocity u τ).2))
    ((loop p u τ).2 * (2 * Real.pi * deriv LayerCrossing.phase (loop p u τ).1)) (Eq.trans ?_ h.symm)
  refine Prod.ext rfl ?_
  simp only [real_smul]
  push_cast
  ring

namespace ParallelPair

variable {L : SpatialFramedLink} {i j : Fin L.numComponents} (P : ParallelPair L i j)

theorem chart_add_int (t : ℝ) (w : ℂ) (n : ℤ) : P.chart (t + n, w) = P.chart (t, w) := by
  have hp : Periodic (fun u => P.chart (u, w)) 1 := fun u => P.periodic_chart u w
  have h := hp.int_mul n t
  simpa using h

theorem fderiv_chart_add_int (t : ℝ) (w : ℂ) (n : ℤ) :
    fderiv ℝ P.chart (t + n, w) = fderiv ℝ P.chart (t, w) := by
  rw [show ((t + n : ℝ), w) = (t, w) + ((n : ℝ), (0 : ℂ)) by simp, ← fderiv_comp_add_right]
  exact congrArg (fderiv ℝ · (t, w)) (funext fun x => by
    rw [show x + ((n : ℝ), (0 : ℂ)) = (x.1 + n, x.2) from Prod.ext rfl (add_zero _)]
    exact P.chart_add_int _ _ _)

/-- Across the core the differential of the coordinates does not change near it. -/
theorem fderiv_chart_across (t : ℝ) {w : ℂ} (hw : ‖w‖ < 8) (v : ℂ) :
    fderiv ℝ P.chart (t, w) (0, v) = fderiv ℝ P.chart (t, 0) (0, v) := by
  have hline : HasDerivAt (fun r : ℝ => ((t, w) : ℝ × ℂ) + r • (0, v)) (0, v) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : ℝ), v)).const_add (t, w)
  have h₁ : HasDerivAt (fun r : ℝ => P.chart ((t, w) + r • (0, v)))
      (fderiv ℝ P.chart (t, w) (0, v)) 0 :=
    (P.contDiff_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (by simp)
  have hlin : HasDerivAt (fun r : ℝ => ((0 : ℝ), w) + r • ((0 : ℝ), v)) ((0 : ℝ), v) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : ℝ), v)).const_add ((0 : ℝ), w)
  refine h₁.unique ((((fderiv ℝ P.chart (t, 0)).hasFDerivAt.comp_hasDerivAt 0 hlin).const_add
    (P.chart (t, 0))).congr_of_eventuallyEq ?_)
  have hc : ContinuousAt (fun r : ℝ => ‖w + r • v‖) 0 := by fun_prop
  filter_upwards [hc.eventually (Iio_mem_nhds (show ‖w + (0 : ℝ) • v‖ < 8 by simpa using hw))]
    with r hr
  show P.chart ((t, w) + r • ((0 : ℝ), v)) =
    P.chart (t, 0) + fderiv ℝ P.chart (t, 0) (((0 : ℝ), w) + r • ((0 : ℝ), v))
  rw [show ((t, w) : ℝ × ℂ) + r • ((0 : ℝ), v) = (t, w + r • v) by simp,
    show ((0 : ℝ), w) + r • ((0 : ℝ), v) = ((0 : ℝ), w + r • v) by simp]
  exact P.affine t _ (le_of_lt hr)

/-- The push-offs of the lower component. -/
theorem pushOff_lower {r : ℝ} (h : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    L.pushOff j r t = P.chart (t, r • turnFactor t) := by
  rw [SpatialFramedLink.pushOff, P.curve_lower, P.framing_lower, ← map_smul,
    P.affine t (r • turnFactor t) (by
      rw [norm_smul, LayerCrossing.norm_turnFactor, mul_one, Real.norm_eq_abs, abs_of_nonneg h.1]
      linarith [h.2])]
  simp

/-- The loops in space. -/
def loopCurve (p : ℝ × ℝ) (u τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  P.chart (annulus (loop p u τ))

/-- A field of the coordinates along a loop, in space. -/
def loopFraming (p : ℝ × ℝ) (u : ℝ) (W : ℝ → ℝ × ℂ) (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ P.chart (annulus (loop p u τ)) (W τ)

theorem contDiff_loopCurve (p : ℝ × ℝ) : ContDiff ℝ ∞ (uncurry (P.loopCurve p)) :=
  P.contDiff_chart.comp (contDiff_annulus.comp (contDiff_loop p))

theorem contDiff_loopFraming (p : ℝ × ℝ) {f : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℝ × ℂ}
    (hf : ContDiff ℝ ∞ f) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ fun q => P.loopFraming p (f q) (fun τ => W (q.1, τ)) q.2 :=
  ((P.contDiff_chart.fderiv_right (m := ∞) le_rfl).comp
    (contDiff_annulus.comp ((contDiff_loop p).comp (hf.prodMk contDiff_snd)))).clm_apply hW

/-- The velocity of a loop in space. -/
theorem hasDerivAt_loopCurve (p : ℝ × ℝ) (u τ : ℝ) : HasDerivAt (P.loopCurve p u)
    (fderiv ℝ P.chart (annulus (loop p u τ)) (deriv (fun x => annulus (loop p u x)) τ)) τ :=
  (P.contDiff_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
    ((contDiff_annulus.comp ((contDiff_loop p).comp
      (contDiff_prodMk_right u))).differentiable (by simp) τ).hasDerivAt

variable {p : ℝ × ℝ} (hp : p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (7 / 10))
  (hp0 : (annulus p).2 = 0)

include hp hp0

/-- The loops miss the core. -/
theorem annulus_loop_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    (annulus (loop p u τ)).2 ≠ 0 := fun h => by
  obtain ⟨h1, h2⟩ := loop_mem hu hp τ
  exact loop_ne hu hp τ (eq_of_annulus_eq_zero ⟨⟨h1.1.le, h1.2.le⟩, h2⟩
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩ h hp0)

/-- A loop, with a field nowhere tangent to it, fits in the place of the upper component. -/
theorem fitsAt_loop {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {W : ℝ → ℝ × ℂ} (hW : ContDiff ℝ ∞ W)
    (hWp : Periodic W 1)
    (hne : ∀ (τ r : ℝ), W τ ≠ r • deriv (fun x => annulus (loop p u x)) τ) :
    SpatialFramedLink.FitsAt L i (P.loopCurve p u) (P.loopFraming p u W) where
  smooth := (P.contDiff_loopCurve p).comp (contDiff_prodMk_right u)
  periodic τ := by simp only [loopCurve, periodic_loop p u τ]
  deriv_ne_zero τ h := by
    rw [(P.hasDerivAt_loopCurve p u τ).deriv] at h
    have h' := P.injective_fderiv _ (h.trans (map_zero _).symm)
    have hd := hasDerivAt_annulus (a := 2 * Real.pi * (loopVelocity u τ).1)
      (b := 2 * Real.pi * (loopVelocity u τ).2) (hasDerivAt_loop p u τ)
    rw [hd.deriv] at h'
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h'
    simp only [Prod.fst_zero, Prod.snd_zero] at ha hb
    rw [ha, mul_zero, zero_mul, zero_smul, add_zero] at hb
    exact loopVelocity_ne_zero hu τ (Prod.ext (by simpa [Real.pi_ne_zero] using ha)
      (by simpa [Real.pi_ne_zero, sub_ne_zero.2 (turnFactor_ne_far _)] using hb))
  eq_imp s t h := by
    obtain ⟨hw, n, hn⟩ := P.injective_mod _ _ h
    obtain ⟨hs, -⟩ := loop_mem hu hp s
    obtain ⟨ht, -⟩ := loop_mem hu hp t
    simp only [annulus_fst] at hn
    obtain rfl : n = 0 := by
      have : -1 < (n : ℝ) ∧ (n : ℝ) < 1 :=
        ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
      have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    rw [Int.cast_zero, add_zero] at hn
    exact loop_eq_imp hu s t (injective_annulus (Prod.ext hn.symm hw))
  ne_curve k hk s t h := by
    rcases eq_or_ne k j with rfl | hkj
    · rw [P.curve_lower] at h
      exact annulus_loop_ne_zero hp hp0 hu s (P.injective_mod _ _ h).1
    · exact P.others k hk hkj t _
        ((norm_annulus_le (loop_mem hu hp s).2).trans (by norm_num)) h.symm
  isFraming := by
    refine ⟨?_, fun τ => ?_, fun τ r h => ?_⟩
    · exact ((P.contDiff_chart.fderiv_right (m := ∞) le_rfl).comp
        (contDiff_annulus.comp ((contDiff_loop p).comp (contDiff_prodMk_right u)))).clm_apply hW
    · simp only [loopFraming, periodic_loop p u τ, hWp τ]
    · rw [(P.hasDerivAt_loopCurve p u τ).deriv, loopFraming, ← map_smul] at h
      exact hne τ r (P.injective_fderiv _ h)

end ParallelPair

end Canon.LayerCancel
