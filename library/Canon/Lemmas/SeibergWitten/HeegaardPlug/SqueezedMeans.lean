/-
Means over the points of a disc that is squeezed into a narrower strip.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMeanEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscStart

/-!
# Means over squeezed discs

The zeros of solutions for one field of the plug tend to a disc that is squeezed into a narrower
strip. Its means are near those of the disc itself if the strip is nearly as wide.

## Main result

* `SeibergWitten.HeegaardPlug.eventually_abs_integral_squeezedDisc_sub_lt`
-/

open Complex Filter FloerAnalysis HeegaardFloer MeasureTheory Metric Set SymmetricProductSpace
open Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- The integral of a continuous function with compact support over the plane, line by line. -/
private theorem integral_complex_eq {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ ζ, f ζ = ∫ t : ℝ, ∫ s : ℝ, f (s + t * I) := by
  have h := volume_preserving_equiv_real_prod.symm
  have hi : Integrable fun p : ℝ × ℝ => f (p.1 + p.2 * I) := by
    refine (h.integrable_comp_of_integrable (hf.integrable_of_hasCompactSupport hc)).congr ?_
    exact .of_forall fun p => congrArg f (mk_eq_add_mul_I p.1 p.2)
  rw [← h.integral_comp', ← integral_prod_symm _ hi]
  exact integral_congr_ae (.of_forall fun p => congrArg f (mk_eq_add_mul_I p.1 p.2))

/-- **Means over squeezed discs** are near those of the disc. -/
theorem eventually_abs_integral_squeezedDisc_sub_lt
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) {h : S × ℝ → ℝ} (hh : Continuous h)
    (hc : HasCompactSupport h) (hs : ∀ p ∈ tsupport h, p.2 ∈ Ioo 1 2) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ p ∈ tsupport h, p.2 ∈ Ioo (1 + ε) (2 - ε)) ∧ ∀ e ∈ Icc 0 ε,
      |(∫ ζ in {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)},
        ρ ζ.im * ((points (squeezedDisc e u ζ)).map fun p => h (p, 2 - ζ.re)).sum) -
          ∫ t, ρ t * discMean u h t| < δ := by
  -- the sums over the points, continuous on the whole plane
  let q (e : ℝ) (ζ : ℂ) : SymmetricProductSpace S g :=
    stripForm u (max 0 (min 1 ((ζ.re - e) / (1 - 2 * e))), ζ.im / (1 - 2 * e))
  let f (e : ℝ) (ζ : ℂ) : ℝ := ρ ζ.im * ((points (q e ζ)).map fun p => h (p, 2 - ζ.re)).sum
  have hf : ContinuousOn f.uncurry (Iio (1 / 4) ×ˢ univ) := by
    have h1 (p : ℝ × ℂ) (hp : p ∈ Iio (1 / 4 : ℝ) ×ˢ (univ : Set ℂ)) : 1 - 2 * p.1 ≠ 0 := by
      have := mem_Iio.1 hp.1
      linarith
    have h2 : ContinuousOn (fun p : ℝ × ℂ => q p.1 p.2) (Iio (1 / 4) ×ˢ univ) :=
      (StripDisc.continuousOn_stripForm u).comp
        (((continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
          (ContinuousOn.div (by fun_prop) (by fun_prop) h1)).prodMk
            (ContinuousOn.div (by fun_prop) (by fun_prop) h1))
        fun p _ => ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, trivial⟩
    exact (hρ.comp (continuous_im.comp continuous_snd)).continuousOn.mul
      ((continuous_sum_points hh).comp_continuousOn
        ((continuous_re.comp continuous_snd).continuousOn.prodMk h2))
  have hK := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.reProdIm hρc.isCompact
  have hfK (e : ℝ) (ζ : ℂ) (hζ : ζ ∉ Icc 0 1 ×ℂ tsupport ρ) : f e ζ = 0 := by
    by_cases h1 : ζ.im ∈ tsupport ρ
    · have h2 : 2 - ζ.re ∉ Ioo 1 2 := fun h2 =>
        hζ ⟨⟨by linarith [h2.2], by linarith [h2.1]⟩, h1⟩
      have h3 (p : S) : h (p, 2 - ζ.re) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hp => h2 (hs _ hp)
      simp [f, h3]
    · simp [f, image_eq_zero_of_notMem_tsupport h1]
  have hcont := (continuousOn_integral_of_compact_support (μ := volume) hK hf
    fun e ζ _ hζ => hfK e ζ hζ).continuousAt (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  -- the integral over the disc itself
  have h0 : ∫ ζ, f 0 ζ = ∫ t, ρ t * discMean u h t := by
    refine (integral_complex_eq (hf.comp_continuous (f := fun ζ => (0, ζ)) (by fun_prop)
      fun ζ => ⟨by simp, trivial⟩) (.intro hK (hfK 0))).trans
        (integral_congr_ae (.of_forall fun t => ?_))
    change _ = ρ t * _
    rw [discMean, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 1) fun s hs' =>
      ?_).symm.trans (setIntegral_congr_fun measurableSet_Ioc fun s hs' => ?_)
    · have h3 (p : S) : h (p, 2 - s) = 0 := image_eq_zero_of_notMem_tsupport fun hp =>
        hs' ⟨by linarith [(hs _ hp).2], by linarith [(hs _ hp).1]⟩
      simp [f, h3]
    · simp [f, q, hs'.1.le, hs'.2]
  obtain ⟨ε₀, hε₀, hnear⟩ := Metric.continuousAt_iff.1 hcont δ hδ
  have hsupp : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ tsupport h, p.2 ∈ Ioo (1 + ε) (2 - ε) :=
    hc.isCompact.eventually_forall_of_forall_eventually fun p hp =>
      (Tendsto.eventually_lt (f := fun z : ℝ × S × ℝ => 1 + z.1) (g := fun z => z.2.2)
        (Continuous.tendsto (by fun_prop) _) (Continuous.tendsto (by fun_prop) _)
          (by simpa using (hs p hp).1)).and
        (Tendsto.eventually_lt (f := fun z : ℝ × S × ℝ => z.2.2) (g := fun z => 2 - z.1)
          (Continuous.tendsto (by fun_prop) _) (Continuous.tendsto (by fun_prop) _)
            (by simpa using (hs p hp).2))
  filter_upwards [hsupp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (lt_min hε₀ (by norm_num : (0 : ℝ) < 1 / 4))] with ε h1 hε hε' 
  refine ⟨h1, fun e he => ?_⟩
  rw [← h0]
  have he4 : 0 < 1 - 2 * e := by linarith [he.2, (lt_min_iff.1 hε'.2).2]
  refine lt_of_eq_of_lt (congrArg (|· - _|) ?_) (hnear (x := e) ?_)
  · refine (setIntegral_congr_fun (isOpen_Ioo.preimage continuous_re).measurableSet
      fun ζ hζ => ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => ?_)
    · have h2 := squeezedDisc_add_mul_I e ζ.re ζ.im u
      rw [re_add_im] at h2
      have h3 : (ζ.re - e) / (1 - 2 * e) ∈ Icc 0 1 :=
        ⟨div_nonneg (by linarith [he.2, hζ.1]) he4.le,
          (div_le_one he4).2 (by linarith [he.2, hζ.2])⟩
      simp only [f, q, h2, min_eq_right h3.2, max_eq_right h3.1]
    · have h3 (p : S) : h (p, 2 - ζ.re) = 0 := image_eq_zero_of_notMem_tsupport fun hp =>
        hζ ⟨by linarith [(h1 _ hp).2], by linarith [(h1 _ hp).1]⟩
      simp [f, h3]
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg he.1]
    exact he.2.trans_lt (lt_min_iff.1 hε'.2).1

end SeibergWitten.HeegaardPlug
