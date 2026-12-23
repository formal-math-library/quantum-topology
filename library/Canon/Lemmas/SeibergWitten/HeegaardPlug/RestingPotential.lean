/-
The potentials of discs on the wide strip at late times.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.DiscRep
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLifts
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Potentials at late times

On the pages of a wide strip the linearised equation of a holomorphic disc has a potential as its
term of order zero. It belongs to a frame along the disc. If the frame has a limit at an end, then
so has the potential: it is the logarithmic derivative of that limit.

## Main result

* `SeibergWitten.HeegaardPlug.exists_norm_potential_sub_le`: **potentials of frames with one limit**
  are near each other at late times.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open HeegaardFloer Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The limit of the potential at an end where the frame tends to `H`. -/
private theorem endLimit_gaugePotential {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {ς : ℤˣ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {H : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hr : r.IsOver φ) (he : r.HasEnd z ς) (hG : ContDiffOn ℝ ∞ G strip)
    (hH : ContDiffOn ℝ ∞ H (Icc 0 1)) (hHu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (H s))
    (h : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p)) H ς) :
    EndLimit (gaugePotential r G) (fun s => Ring.inverse (H s) * derivWithin H (Icc 0 1) s) ς := by
  obtain ⟨R, l, hR, hlu, -, hf, hp⟩ := exists_rep_end hr he
  have hl := hf.contDiffOn_limit
  have hK : EndLimit (fun p => r.frameInChart z p * G p) H ς :=
    endLimit_of_convergesAtEnd (R := R) (fun p hp => ((contDiffWithinAt_frameInChart hr hp.1
      (hR p hp.1 hp.2.le)).1.clm_mul (hG p hp.1)).mono inter_subset_left) hH h
  let L (s : ℝ) := Ring.inverse (l s) * H s
  have hG' : EndLimit G L ς := ((hf.inverse hlu).mul hK).congr (T₀ := R) fun p hp hT => by
    rw [← mul_assoc, Ring.inverse_mul_cancel _ (frameInChart_inverse (hr.2.1 p hp) (hR p hp hT)),
      one_mul]
  have hj : EndLimit (frameStructure r) (fun s => Ring.inverse (l s) * Gauge.mulI d * l s) ς :=
    (((hf.inverse hlu).mul (EndLimit.const (Gauge.mulI d) ς)).mul hf).congr (T₀ := R)
      fun p hp hT => frameStructure_eq hr hp (hR p hp hT)
  refine (((hG'.inverse fun s hs => (hlu s hs).ringInverse.mul (hHu s hs)).mul
    (((hG'.fderivWithin_apply (1, 0)).add (hj.mul (hG'.fderivWithin_apply (0, 1)))).add
      (hp.mul hG'))).congr (T₀ := 0) fun p _ _ => rfl).congr_limit fun s hs => ?_
  have h1 : H s = l s * L s := (Ring.mul_inverse_cancel_left _ _ (hlu s hs)).symm
  have h2 : derivWithin H (Icc 0 1) s =
      derivWithin l (Icc 0 1) s * L s + l s * derivWithin L (Icc 0 1) s := by
    rw [← derivWithin_clm_mul (uniqueDiffOn_Icc zero_lt_one s hs)
      ((hl s hs).differentiableWithinAt (by simp))
      ((hG'.contDiffOn_limit s hs).differentiableWithinAt (by simp))]
    exact derivWithin_congr (fun s hs => (Ring.mul_inverse_cancel_left _ _ (hlu s hs)).symm) h1
  have h3 := Ring.mul_inverse_cancel_left (L s)
    (derivWithin L (Icc 0 1) s + Ring.inverse (l s) * derivWithin l (Icc 0 1) s * L s)
      ((hlu s hs).ringInverse.mul (hHu s hs))
  have h4 : ((0 : ℝ), (1 : ℝ)).1 • derivWithin L (Icc 0 1) s = 0 := by
    simp only
    module
  beta_reduce
  rw [h4, mul_zero, add_zero, Ring.inverse_mul_eq_iff_eq_mul _ _ _ (hHu s hs), h2, h1,
    mul_assoc (l s), one_smul]
  refine Eq.trans ?_ (congrArg (l s * ·) h3).symm
  rw [mul_add, mul_assoc (Ring.inverse (l s)), Ring.mul_inverse_cancel_left _ _ (hlu s hs),
    add_comm]

/-- **The potentials of discs** on the wide strip are near each other at late times, if their frames
have the same limit `H` at the end `ς`. -/
theorem exists_norm_potential_sub_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {g : ℕ} {a b : Fin g → Circle → S} {p p' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ p')] {s s' : S} {x x' y y' z : SymmetricProductSpace S g}
    {f f' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n n' : ℕ}
    (R : RegularDisc p a b s x y f n) (R' : RegularDisc p' a b s' x' y' f' n') {ς : ℤˣ}
    (hz : ς = 1 ∧ z = y ∨ ς = -1 ∧ z = x) (hz' : ς = 1 ∧ z = y' ∨ ς = -1 ∧ z = x')
    {G G' : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : ContDiffOn ℝ ∞ G strip)
    (hG' : ContDiffOn ℝ ∞ G' strip) {H : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hH : ContDiffOn ℝ ∞ H (Icc 0 1)) (hHu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (H s)) :
    let r := Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)
    let r' := Transverse.chartRep R'.chart (complexStructurePath _) (CR.rep R'.curve)
    ConvergesAtEnd (fun q => (r.frameInChart z q).comp (G q)) H ς →
    ConvergesAtEnd (fun q => (r'.frameInChart z q).comp (G' q)) H ς → ∀ {m k : ℝ}, m ≤ 0 →
    1 - m ≤ k → ∀ {Q Q' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)},
    (∀ q ∈ strip, Q q = widePotential r G m k (q.1 + q.2 * I)) →
    (∀ q ∈ strip, Q' q = widePotential r' G' m k (q.1 + q.2 * I)) → ∀ {η : ℝ}, 0 < η →
    ∃ T, ∀ z : ℂ, T ≤ ((ς : ℤ) : ℝ) * z.im → z.re ∈ Icc 0 1 →
      ‖Q (z.re, z.im) - Q' (z.re, z.im)‖ ≤ η := by
  intro r r' h h' m k hm hk Q Q' hQ hQ' η hη
  have hk0 : 0 < k := by linarith
  let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
  let A : ((Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) →L[ℝ]
      EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
    (e.symm.arrowCongr e.symm).toContinuousLinearMap
  have hη' : 0 < η / (2 * (‖A‖ + 1)) := by positivity
  -- one disc
  have key {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x y : SymmetricProductSpace S g}
      {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}
      (R : RegularDisc p a b s x y f n) (hz : ς = 1 ∧ z = y ∨ ς = -1 ∧ z = x)
      {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : ContDiffOn ℝ ∞ G strip) :
      let r := Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)
      ConvergesAtEnd (fun q => (r.frameInChart z q).comp (G q)) H ς →
      ∃ T, ∀ q ∈ strip, T ≤ ((ς : ℤ) : ℝ) * q.2 → ‖gaugePotential r G q -
        Ring.inverse (H q.1) * derivWithin H (Icc 0 1) q.1‖ ≤ η / (2 * (‖A‖ + 1)) := by
    intro r h
    have he : r.HasEnd z ς := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hz
      exacts [R.isOver_chartRep.2.2.2.2.2.2, R.isOver_chartRep.2.2.2.2.2.1]
    obtain ⟨δ, hδ, C, T₀, hC⟩ :=
      (endLimit_gaugePotential R.isOver_chartRep he hG hH hHu h).convergesAtEnd 0
    have h1 : Tendsto (fun t => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hδ)).const_mul C
      simpa [Function.comp_def] using h2
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (h1.eventually_le_const hη')
    refine ⟨max T₀ T₁, fun q hq hT => ?_⟩
    have h2 : ((ς : ℤ) : ℝ) * q.2 ≤ |q.2| := by
      rcases Int.units_eq_one_or ς with rfl | rfl
      · simpa using le_abs_self q.2
      · simpa using neg_le_abs q.2
    have h3 := hC q hq ((le_max_left _ _).trans hT)
    rw [norm_iteratedFDerivWithin_zero] at h3
    exact h3.trans (hT₁ _ ((le_max_right _ _).trans (hT.trans h2)))
  obtain ⟨T₁, hT₁⟩ := key R hz hG h
  obtain ⟨T₂, hT₂⟩ := key R' hz' hG' h'
  refine ⟨k * max T₁ T₂, fun w hw hw' => ?_⟩
  let q : ℝ × ℝ := ((w.re - m) / k, w.im / k)
  have hq : q ∈ strip := ⟨⟨div_nonneg (by linarith [hw'.1]) hk0.le,
    (div_le_one hk0).2 (by linarith [hw'.2])⟩, mem_univ _⟩
  have hqT : max T₁ T₂ ≤ ((ς : ℤ) : ℝ) * q.2 := by
    rw [← mul_div_assoc, le_div_iff₀' hk0]
    exact hw
  have h1 : Q (w.re, w.im) - Q' (w.re, w.im) =
      (-(I / k)) • A (gaugePotential r G q - gaugePotential r' G' q) := by
    have h2 (r : StripRep g (SymmetricProductSpace S g))
        (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) :
        widePotential r G m k (w.re + w.im * I) = (-(I / k)) • A (gaugePotential r G q) := by
      rw [re_add_im]
      rfl
    rw [hQ _ ⟨hw', mem_univ _⟩, hQ' _ ⟨hw', mem_univ _⟩, map_sub, smul_sub, h2, h2]
  have h2 : ‖gaugePotential r G q - gaugePotential r' G' q‖ ≤ η / (‖A‖ + 1) := by
    have h3 := norm_sub_le
      (gaugePotential r G q - Ring.inverse (H q.1) * derivWithin H (Icc 0 1) q.1)
      (gaugePotential r' G' q - Ring.inverse (H q.1) * derivWithin H (Icc 0 1) q.1)
    rw [sub_sub_sub_cancel_right] at h3
    refine h3.trans ((add_le_add (hT₁ q hq ((le_max_left _ _).trans hqT))
      (hT₂ q hq ((le_max_right _ _).trans hqT))).trans_eq ?_)
    field_simp
    ring
  rw [h1, norm_smul, norm_neg, norm_div, norm_I, norm_real, Real.norm_of_nonneg hk0.le]
  refine (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hk0).2 (by linarith))).trans
    ((A.le_of_opNorm_le_of_le le_rfl h2).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg A]

end SeibergWitten.HeegaardPlug
