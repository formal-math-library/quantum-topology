/-
The defect of the scalar curvature in limits of flows whose normalised volume stays almost constant.
-/
import Canon.Lemmas.Riemannian.Geometrisation.PinchedLimit
import Canon.Lemmas.Riemannian.Geometrisation.Rescale
import Canon.Lemmas.Riemannian.Global.ImageVolume

/-!
# The defect in the limit

Along a Ricci flow with `R ≥ -n / (2 (t + d))` the decrease of the normalised volume bounds the
space-time integral of the defect `R + n / (2 (t + d))` over every parametrised piece.

* `Riemannian.setIntegral_gramDensity_eq`: integrals over a parametrised piece in its parameters.
* `Riemannian.IsRicciFlowOn.setIntegral_defect_le`: the bound on the space-time integral.
* `Riemannian.scal_limit_eq_of_tendsto_setIntegral`: if the space-time integrals tend to zero, the
  limit of the defect vanishes.
-/

open Bundle Set Function MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {W : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → M}
  {S : Set (EuclideanSpace ℝ (Fin n))}

/-- The real square root of the Gram determinant depends continuously on the form. -/
theorem continuous_gramDensity_toReal :
    Continuous fun G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      (gramDensity G).toReal := by
  simp only [gramDensity, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  fun_prop

/-- The integral over a compact parametrised piece, computed in its parameters. -/
theorem setIntegral_gramDensity_eq (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (hW : IsOpen W) (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ W)
    {G : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hG : ∀ y ∈ W, ∀ a b, g.inner (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y a)
      (mfderiv (𝓡 n) (𝓡 n) φ y b) = G y a b)
    (hS : IsCompact S) (hSW : S ⊆ W) (hinj : InjOn φ S) (hGc : ContinuousOn G S)
    {f : M → ℝ} (hf : Continuous f) :
    ∫ y in S, (gramDensity (G y)).toReal * f (φ y) =
      ∫ x in φ '' S, f x ∂(Riemannian.volumeMeasure g) := by
  have hm := hS.measurableSet
  have hc := hφ.continuousOn.mono hSW
  set ν := (volume.withDensity fun y => gramDensity (G y)).restrict S
  have hφm : AEMeasurable φ ν := hc.aemeasurable hm
  have hmap : ν.map φ = (Riemannian.volumeMeasure g).restrict (φ '' S) := by
    refine Measure.ext fun A hA => ?_
    have hAS : MeasurableSet (S ∩ φ ⁻¹' A) := by
      rw [← Subtype.image_preimage_coe]
      exact hm.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hc).measurable hA)
    rw [Measure.map_apply_of_aemeasurable hφm hA, Measure.restrict_apply hA,
      inter_comm A, ← image_inter_preimage,
      volumeMeasure_image_eq_lintegral_gramDensity hW hφ hG hAS (inter_subset_left.trans hSW)
        (hinj.mono inter_subset_left)]
    rw [Measure.restrict_apply' hm, withDensity_apply' _ _, inter_comm]
  rw [← hmap, integral_map hφm hf.aestronglyMeasurable]
  simp only [ν]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (f := fun y => gramDensity (G y)) ?_
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top) _ hm]
  · rfl
  · exact ((ENNReal.continuous_ofReal.comp_continuousOn
      (continuous_gramDensity_toReal.comp_continuousOn hGc)).congr
      fun y _ => (ENNReal.ofReal_toReal ENNReal.ofReal_ne_top).symm).aemeasurable hm

/-- Over a compact parametrised piece the integral of a nonnegative function is at most the
integral over the manifold. -/
theorem setIntegral_gramDensity_le [CompactSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (hW : IsOpen W) (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ W)
    {G : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hG : ∀ y ∈ W, ∀ a b, g.inner (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y a)
      (mfderiv (𝓡 n) (𝓡 n) φ y b) = G y a b)
    (hS : IsCompact S) (hSW : S ⊆ W) (hinj : InjOn φ S) (hGc : ContinuousOn G S)
    {f : M → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫ y in S, (gramDensity (G y)).toReal * f (φ y) ≤ ∫ x, f x ∂(Riemannian.volumeMeasure g) := by
  rw [setIntegral_gramDensity_eq g hW hφ hG hS hSW hinj hGc hf]
  exact setIntegral_le_integral (Global.integrable_of_continuous g hf) (ae_of_all _ hf0)

variable {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x)} {a b d : ℝ}

/-- The decrease of the normalised volume bounds the space-time integral of the defect
`R + n / (2 (t + d))` over a parametrised piece. -/
theorem IsRicciFlowOn.setIntegral_defect_le [CompactSpace M] (h : IsRicciFlowOn g (Icc a b))
    (hn : 0 < n) (hab : a ≤ b) (hd : 0 < a + d)
    (h0 : ∀ x, -(n : ℝ) / (2 * (a + d)) ≤ Global.scal (g a) x)
    (hW : IsOpen W) (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ W)
    {G : ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hG : ∀ t ∈ Icc a b, ∀ y ∈ W, ∀ u v, (g t).inner (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y u)
      (mfderiv (𝓡 n) (𝓡 n) φ y v) = G t y u v)
    (hS : IsCompact S) (hSW : S ⊆ W) (hinj : InjOn φ S)
    (hGc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => G p.1 p.2) (Icc a b ×ˢ S)) :
    ∫ p in Icc a b ×ˢ S, (gramDensity (G p.1 p.2)).toReal *
        (Global.scal (g p.1) (φ p.2) + n / (2 * (p.1 + d))) * (p.1 + d) ^ (-(n : ℝ) / 2) ≤
      (Riemannian.volumeMeasure (g a)).real univ * (a + d) ^ (-(n : ℝ) / 2) -
        (Riemannian.volumeMeasure (g b)).real univ * (b + d) ^ (-(n : ℝ) / 2) := by
  have hpos : ∀ t ∈ Icc a b, 0 < t + d := fun t ht => by linarith [ht.1]
  set F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p => (gramDensity (G p.1 p.2)).toReal *
    (Global.scal (g p.1) (φ p.2) + n / (2 * (p.1 + d))) * (p.1 + d) ^ (-(n : ℝ) / 2)
  have hpos' : ∀ p ∈ Icc a b ×ˢ S, p.1 + d ≠ 0 := fun p hp => (hpos p.1 hp.1).ne'
  have hFc : ContinuousOn F (Icc a b ×ˢ S) := by
    refine ((continuous_gramDensity_toReal.comp_continuousOn hGc).mul (?_)).mul ?_
    · exact (h.continuousOn_scal.comp (continuousOn_fst.prodMk ((hφ.continuousOn.mono hSW).comp
        continuousOn_snd fun p hp => hp.2)) fun p hp => ⟨hp.1, mem_univ _⟩).add
        (continuousOn_const.div (by fun_prop) fun p hp => mul_ne_zero two_ne_zero (hpos' p hp))
    · exact ((continuous_fst.add continuous_const).continuousOn).rpow_const
        fun p hp => Or.inl (hpos' p hp)
  have hint : IntegrableOn F (Icc a b ×ˢ S) (volume.prod volume) :=
    hFc.integrableOn_compact (isCompact_Icc.prod hS)
  have hint1 : IntegrableOn (fun t => ∫ y in S, F (t, y)) (Icc a b) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hint
    exact hint.integral_prod_left
  rw [Measure.volume_eq_prod, setIntegral_prod F hint]
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (g := fun s => (Riemannian.volumeMeasure (g s)).real univ * (s + d) ^ (-(n : ℝ) / 2))
    (g' := fun t => -(∫ x, (Global.scal (g t) x + n / (2 * (t + d)))
      ∂(Riemannian.volumeMeasure (g t))) * (t + d) ^ (-(n : ℝ) / 2))
    (φ := fun t => -∫ y in S, F (t, y))
    (h.continuousOn_volume.mul (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop))
      fun t ht => Or.inl (hpos t ht).ne'))
    (fun t ht => (IsRicciFlowOn.hasDerivAt_normalisedVolume (hpos t (Ioo_subset_Icc_self ht))
      (h.hasDerivAt_volume ht)).hasDerivWithinAt)
    hint1.neg fun t ht => ?_
  · rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc] at key
    linarith
  · have ht' := Ioo_subset_Icc_self ht
    have hw := Real.rpow_nonneg (hpos t ht').le (-(n : ℝ) / 2)
    simp only [F, integral_mul_const, neg_mul]
    refine neg_le_neg (mul_le_mul_of_nonneg_right (setIntegral_gramDensity_le (g t) hW hφ
      (hG t ht') hS hSW hinj (hGc.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => ⟨ht', hy⟩) (f := fun x => Global.scal (g t) x + n / (2 * (t + d)))
      ((Global.contMDiff_scal (g t)).continuous.add continuous_const) fun x => ?_) hw)
    have := h.neg_div_le_scal hn hd h0 ht' x
    rw [neg_div] at this
    linarith

/-- **The defect vanishes in the limit of small space-time integrals.** Let forms `G i` and
functions `r i ≥ -n / (2 (t + d i))`, `d i → 0`, converge locally uniformly to a nondegenerate
`G₀` and to `R` on `[a, b] × S`. If the space-time integrals of the defect tend to zero, then
`R = -n / (2 t)`. -/
theorem scal_limit_eq_of_tendsto_setIntegral (ha : 0 < a) {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ι → ℝ}
    {G : ι → ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {r : ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {G₀ : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {R : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hS : IsCompact S)
    (hcont : ∀ᶠ i in l, ContinuousOn (G i) (Icc a b ×ˢ S) ∧ ContinuousOn (r i) (Icc a b ×ˢ S) ∧
      ∀ p ∈ Icc a b ×ˢ S, -(n : ℝ) / (2 * (p.1 + d i)) ≤ r i p)
    (hd : Tendsto d l (𝓝 0))
    (hint : Tendsto (fun i => ∫ p in Icc a b ×ˢ S, (gramDensity (G i p)).toReal *
      (r i p + n / (2 * (p.1 + d i))) * (p.1 + d i) ^ (-(n : ℝ) / 2)) l (𝓝 0))
    (hG₀ : ContinuousOn G₀ (Icc a b ×ˢ S)) (hR : ContinuousOn R (Icc a b ×ˢ S))
    (hGlim : ∀ p ∈ Icc a b ×ˢ S, Tendsto (fun q : ι × ℝ × EuclideanSpace ℝ (Fin n) => G q.1 q.2)
      (l ×ˢ 𝓝[Icc a b ×ˢ S] p) (𝓝 (G₀ p)))
    (hRlim : ∀ p ∈ Icc a b ×ˢ S, Tendsto (fun q : ι × ℝ × EuclideanSpace ℝ (Fin n) => r q.1 q.2)
      (l ×ˢ 𝓝[Icc a b ×ˢ S] p) (𝓝 (R p)))
    (hpos : ∀ p ∈ Icc a b ×ˢ S, gramDensity (G₀ p) ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo a b) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior S) :
    R (t, y) = -(n : ℝ) / (2 * t) := by
  set K := Icc a b ×ˢ S
  set F : ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun i p => (gramDensity (G i p)).toReal *
    (r i p + n / (2 * (p.1 + d i))) * (p.1 + d i) ^ (-(n : ℝ) / 2)
  set F₀ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p => (gramDensity (G₀ p)).toReal *
    (R p + n / (2 * p.1)) * p.1 ^ (-(n : ℝ) / 2)
  have hp0 : ∀ p ∈ K, p.1 ≠ 0 := fun p hp => (ha.trans_le hp.1.1).ne'
  have hdpos : ∀ᶠ i in l, 0 < a + d i :=
    (tendsto_const_nhds.add hd).eventually_const_lt (by linarith)
  have hF₀ : ContinuousOn F₀ K :=
    ((continuous_gramDensity_toReal.comp_continuousOn hG₀).mul
      (hR.add (continuousOn_const.div (by fun_prop)
        fun p hp => mul_ne_zero two_ne_zero (hp0 p hp)))).mul
      (continuous_fst.continuousOn.rpow_const fun p hp => Or.inl (hp0 p hp))
  have hlim : ∀ p ∈ K, Tendsto (fun q : ι × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2)
      (l ×ˢ 𝓝[K] p) (𝓝 (F₀ p)) := fun p hp => by
    have h1 : Tendsto (fun q : ι × ℝ × EuclideanSpace ℝ (Fin n) => q.2.1 + d q.1)
        (l ×ˢ 𝓝[K] p) (𝓝 p.1) := by
      simpa using ((continuous_fst.tendsto p).mono_left nhdsWithin_le_nhds |>.comp
        tendsto_snd).add (hd.comp tendsto_fst)
    exact (((continuous_gramDensity_toReal.tendsto _).comp (hGlim p hp)).mul
      ((hRlim p hp).add (tendsto_const_nhds.div (h1.const_mul 2)
        (mul_ne_zero two_ne_zero (hp0 p hp))))).mul (h1.rpow_const (Or.inl (hp0 p hp)))
  have hu : TendstoUniformlyOn F F₀ l K := by
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.prod hS)).1 (tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun p hp => ?_)
    exact (((hF₀ p hp).tendsto.comp tendsto_snd).prodMk_nhds (hlim p hp)).mono_right
      (nhds_le_uniformity (F₀ p))
  have hFc : ∀ᶠ i in l, ContinuousOn (F i) K := by
    filter_upwards [hcont, hdpos] with i ⟨hGc, hrc, _⟩ hdi
    have hne : ∀ p ∈ K, p.1 + d i ≠ 0 := fun p hp => by linarith [hp.1.1]
    exact ((continuous_gramDensity_toReal.comp_continuousOn hGc).mul
      (hrc.add (continuousOn_const.div (by fun_prop)
        fun p hp => mul_ne_zero two_ne_zero (hne p hp)))).mul
      (((continuous_fst.add continuous_const).continuousOn).rpow_const
        fun p hp => Or.inl (hne p hp))
  have hnn : ∀ᶠ i in l, ∀ p ∈ K, 0 ≤ F i p := by
    filter_upwards [hcont, hdpos] with i ⟨_, _, hb⟩ hdi p hp
    have h1 := hb p hp
    rw [neg_div] at h1
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by linarith))
      (Real.rpow_nonneg (by linarith [hp.1.1]) _)
  have := Measure.prod.instIsOpenPosMeasure (X := ℝ) (Y := EuclideanSpace ℝ (Fin n))
    (μ := volume) (ν := volume)
  have hzero : F₀ (t, y) = 0 := LongTime.eq_zero_of_tendsto_setIntegral
    (μ := (volume : Measure ℝ).prod volume) (isCompact_Icc.prod hS) hFc hu hnn hint
    (by rw [interior_prod_eq, interior_Icc]; exact ⟨ht, hy⟩)
  have hpK : (t, y) ∈ K := ⟨Ioo_subset_Icc_self ht, interior_subset hy⟩
  have ht0 : 0 < t := ha.trans ht.1
  have hgne : (gramDensity (G₀ (t, y))).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hpos _ hpK) ENNReal.ofReal_ne_top).ne'
  simp only [F₀, mul_eq_zero, hgne, (Real.rpow_pos_of_pos ht0 _).ne', false_or, or_false] at hzero
  rw [neg_div]
  linarith

end Riemannian
