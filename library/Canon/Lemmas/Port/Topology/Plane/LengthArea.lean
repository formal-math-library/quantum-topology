import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Order.ExtendFrom
/-!
# Short crosscuts in the image of the disc

For an injective holomorphic map of the unit disc with bounded image, the area of the image bounds
the squared lengths of the images of the arcs cut out by circles about a boundary point, so some
arc of arbitrarily small radius has an image of arbitrarily small length, with limits at both ends.
-/

noncomputable section

open Complex Set Filter Metric Bornology MeasureTheory
open scoped Topology Real ENNReal

namespace Port

variable {f : ℂ → ℂ}

/-- The integral of the squared derivative is the area of the image. -/
lemma lintegral_sq_norm_deriv_eq_volume_image {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ∫⁻ z in U, ENNReal.ofReal (‖deriv f z‖ ^ 2) = volume (f '' U) := by
  have hdet : ∀ d : ℂ, (d • (1 : ℂ →L[ℝ] ℂ)).det = normSq d := fun d ↦ by
    rw [ContinuousLinearMap.det, ← Algebra.norm_complex_apply, Algebra.norm_apply]
    congr 1
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU.measurableSet
    (fun z hz ↦ (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.complexToReal_fderiv
      |>.hasFDerivWithinAt) hi (fun _ ↦ 1)
  simp only [hdet, Complex.normSq_eq_norm_sq, abs_pow, abs_norm, mul_one, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at key
  exact key.symm

/-- The point of the circle of radius `r` about `1` in direction `θ`, measured inwards. -/
def inwardArc (r θ : ℝ) : ℂ :=
  1 - r * (Real.cos θ + Real.sin θ * I)

/-- The inward arc lies in the open disc. -/
lemma inwardArc_mem_ball {r θ : ℝ} (hr : 0 < r) (hr2 : r < 2)
    (hθ : |θ| < Real.arccos (r / 2)) : inwardArc r θ ∈ ball (0 : ℂ) 1 := by
  have hc : r / 2 < Real.cos θ := by
    rw [← Real.cos_abs θ]
    conv_lhs => rw [← Real.cos_arccos (x := r / 2) (by linarith) (by linarith)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) (Real.arccos_le_pi _) hθ
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
  simp only [inwardArc, normSq_apply]
  simp [-ofReal_cos, -ofReal_sin]
  have h : r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = r ^ 2 := by
    rw [Real.sin_sq_add_cos_sq, mul_one]
  linarith [mul_pos hr (sub_pos.2 hc), h]

/-- A point of the open disc at distance r from one lies on the inward arc. -/
lemma exists_eq_inwardArc {r : ℝ} {z : ℂ} (hr : 0 < r) (hz : ‖z‖ < 1) (hd : dist z 1 = r) :
    ∃ θ : ℝ, |θ| < Real.arccos (r / 2) ∧ inwardArc r θ = z := by
  have hn : ‖1 - z‖ = r := by rw [← hd, dist_eq_norm, norm_sub_rev]
  refine ⟨arg (1 - z), ?_, ?_⟩
  · by_contra! h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (abs_arg_le_pi _) h
    rw [Real.cos_abs, Real.cos_arccos (by linarith)
      (by linarith [norm_sub_le (1 : ℂ) z, norm_one (α := ℂ)]),
      cos_arg (norm_pos_iff.1 (hn ▸ hr)), hn, div_le_iff₀ hr] at this
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have h3 : ‖1 - z‖ ^ 2 = r ^ 2 := by rw [hn]
    rw [Complex.sq_norm, normSq_apply] at h2 h3
    simp at this h3
    nlinarith
  · rw [inwardArc, ← hn, ofReal_cos, ofReal_sin, norm_mul_cos_add_sin_mul_I, sub_sub_cancel]

/-- Some arc of radius between fixed bounds has a short image, uniformly in the maps with images
of bounded area. -/
lemma exists_short_arc {A : ℝ≥0∞} (hA : A ≠ ∞) {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) :
    ∃ ρ > 0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) →
      volume (f '' ball 0 1) ≤ A → ∃ r ∈ Ioo ρ r₀, r < 1 ∧
        ∫⁻ θ in Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)),
          ENNReal.ofReal (r * ‖deriv f (inwardArc r θ)‖) ≤ ENNReal.ofReal ε := by
  set η : ℝ := ε ^ 2 / (4 * π) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (A.toReal / η)
  rw [div_lt_iff₀ hηpos] at hN
  obtain ⟨s, hs, hs₀, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s < r₀ ∧ s < 1 :=
    ⟨min r₀ 1 / 2, by positivity, by linarith [min_le_left r₀ 1, lt_min hr₀ one_pos],
      by linarith [min_le_right r₀ 1]⟩
  set R : ℕ → ℝ := fun k ↦ s / 2 ^ (k + 1) with hRdef
  have hRpos' : ∀ k, 0 < R k := fun k ↦ by positivity
  have hRmono : ∀ j k, j ≤ k → R k ≤ R j := fun j k h ↦ by
    simp only [hRdef]
    gcongr
    norm_num
  have hRtwo : ∀ k, 2 * R (k + 1) = R k := fun k ↦ by
    simp only [hRdef, pow_succ]
    field_simp
  refine ⟨R N / 2, half_pos (hRpos' N), fun f hf hi hvol ↦ ?_⟩
  set F : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2) with hF
  have hFm : Measurable F :=
    (((measurable_deriv f).norm.pow_const 2).ennreal_ofReal).indicator measurableSet_ball
  set G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal p.1 * F (inwardArc p.1 p.2) with hG
  have hGm : Measurable G := measurable_fst.ennreal_ofReal.mul
    (hFm.comp ((by unfold inwardArc; fun_prop : Continuous fun p : ℝ × ℝ ↦
      inwardArc p.1 p.2)).measurable)
  have htotal : ∫⁻ p in polarCoord.target, G p ≤ A := by
    have : ∫⁻ p in polarCoord.target, G p = ∫⁻ z, F (1 - z) := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      simp [G, inwardArc]
    rw [this, lintegral_sub_left_eq_self F 1, hF, lintegral_indicator measurableSet_ball,
      lintegral_sq_norm_deriv_eq_volume_image isOpen_ball hf hi]
    exact hvol
  -- one of `N` dyadic annuli carries little area
  obtain ⟨k, hk, r, hr, hrQ⟩ : ∃ k < N, ∃ r ∈ Ioc (R k) (2 * R k),
      ∫⁻ θ in Ioo (-π) π, G (r, θ) ≤ ENNReal.ofReal (η / R k) := by
    by_contra! h
    set S : ℕ → Set (ℝ × ℝ) := fun k ↦ Ioc (R k) (2 * R k) ×ˢ Ioo (-π) π with hS
    have hlow : ∀ k ∈ Finset.range N, ENNReal.ofReal η ≤ ∫⁻ p in S k, G p := fun k hk ↦ by
      rw [hS, Measure.volume_eq_prod, setLIntegral_prod _ hGm.aemeasurable]
      refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioc fun r hr ↦
        (h k (Finset.mem_range.1 hk) r hr).le)
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (congrArg _ (by field_simp [(hRpos' k).ne']; ring))
    have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint S := by
      intro i hi' j hj' hij
      wlog hlt : i < j generalizing i j
      · exact (this hj' hi' hij.symm ((not_lt.1 hlt).lt_of_ne hij.symm)).symm
      refine disjoint_left.2 fun p hi hj ↦ ?_
      have h1 := (mem_prod.1 hi).1.1
      have h2 := (mem_prod.1 hj).1.2
      linarith [hRmono (i + 1) j hlt, hRtwo i]
    have hsum : ∑ k ∈ Finset.range N, ∫⁻ p in S k, G p ≤ A := by
      rw [← lintegral_biUnion_finset hdisj fun k _ ↦
        (measurableSet_Ioc.prod measurableSet_Ioo)]
      refine (lintegral_mono_set ?_).trans htotal
      exact iUnion₂_subset fun k _ ↦ prod_mono (fun x hx ↦ (hRpos' k).trans hx.1) Subset.rfl
    have := (Finset.card_nsmul_le_sum _ _ _ hlow).trans hsum
    rw [Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul,
      ENNReal.ofReal_le_iff_le_toReal hA] at this
    linarith
  have hRpos := hRpos' k
  have hrpos : 0 < r := hRpos.trans hr.1
  have hR2 : 2 * R k ≤ s := by
    have h0 : 2 * R 0 = s := by simp only [hRdef]; ring
    linarith [hRmono 0 k (Nat.zero_le k)]
  have hρr : R N / 2 < r := by linarith [hRmono k N hk.le, hr.1, hRpos' N]
  have hR1 : 2 * R k < 1 := hR2.trans_lt hs1
  refine ⟨r, ⟨hρr, hr.2.trans_lt (hR2.trans_lt hs₀)⟩, hr.2.trans_lt hR1, ?_⟩
  set t : ℝ := 2 * π / ε with ht
  have htpos : 0 < t := by positivity
  have hpt : ∀ θ ∈ Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)),
      ENNReal.ofReal (r * ‖deriv f (inwardArc r θ)‖) ≤
        ENNReal.ofReal (t / 2 * r) * G (r, θ) + ENNReal.ofReal (1 / (2 * t)) := fun θ hθ ↦ by
    simp only [G, F, indicator_of_mem (inwardArc_mem_ball hrpos (by linarith [hr.2])
      (abs_lt.2 hθ))]
    rw [← ENNReal.ofReal_mul hrpos.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set a := ‖deriv f (inwardArc r θ)‖
    have := two_mul_le_add_sq (t * (r * a)) 1
    rw [show t / 2 * r * (r * a ^ 2) + 1 / (2 * t) = ((t * (r * a)) ^ 2 + 1) / (2 * t) by
      field_simp, le_div_iff₀ (by positivity)]
    linarith
  have hsub : Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)) ⊆ Ioo (-π) π :=
    Ioo_subset_Ioo (neg_le_neg (Real.arccos_le_pi _)) (Real.arccos_le_pi _)
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans
    ((lintegral_mono_set hsub).trans ?_)
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo,
    lintegral_const_mul _ (show Measurable fun θ ↦ G (r, θ) from
      hGm.comp measurable_prodMk_left)]
  refine (add_le_add (mul_le_mul_right hrQ _) le_rfl).trans ?_
  rw [sub_neg_eq_add, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : t / 2 * r * (η / R k) ≤ ε / 2 := by
    calc t / 2 * r * (η / R k) ≤ t / 2 * (2 * R k) * (η / R k) := by gcongr; exact hr.2
      _ = ε / 2 := by rw [ht, hη]; field_simp; ring
  have h2 : 1 / (2 * t) * (π + π) = ε / 2 := by rw [ht]; field_simp; ring
  linarith

/-- An arc of small radius, bounded below for all maps with images in a given ball, whose image lies
in a compact connected set of arbitrarily small size that adds at most the two endpoint limits. -/
theorem exists_crosscut (R : ℝ) {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) :
    ∃ ρ > 0, ∀ {f g : ℂ → ℂ} {Ω : Set ℂ}, DifferentiableOn ℂ f (ball 0 1) →
      MapsTo f (ball 0 1) Ω → Ω ⊆ closedBall 0 R → ContinuousOn g Ω →
      MapsTo g Ω (ball 0 1) → LeftInvOn g f (ball 0 1) →
      ∃ r ∈ Ioo ρ r₀, r < 1 ∧ ∃ (L : Set ℂ) (a b : ℂ), IsCompact L ∧ IsPreconnected L ∧
        a ∈ L ∧ b ∈ L ∧ a ∈ closure Ω \ Ω ∧ b ∈ closure Ω \ Ω ∧ L ⊆ Ω ∪ {a, b} ∧
        L ⊆ closedBall a ε ∧ f '' (ball 0 1 ∩ sphere 1 r) ⊆ L := by
  obtain ⟨ρ, hρ, harc⟩ := exists_short_arc
    (A := volume (closedBall (0 : ℂ) R)) measure_closedBall_lt_top.ne hε hr₀
  refine ⟨ρ, hρ, fun {f g Ω} hf hm hΩR hg hgm hgf ↦ ?_⟩
  obtain ⟨r, hρr, hr1, hlen⟩ := harc f hf hgf.injOn (measure_mono (hm.image_subset.trans hΩR))
  have hr : r ∈ Ioo 0 r₀ := ⟨hρ.trans hρr.1, hρr.2⟩
  refine ⟨r, hρr, hr1, ?_⟩
  set α := Real.arccos (r / 2) with hα
  have hαpos : 0 < α := Real.arccos_pos.2 (by linarith)
  set c : ℝ → ℂ := inwardArc r with hcdef
  have hball : ∀ θ ∈ Ioo (-α) α, c θ ∈ ball (0 : ℂ) 1 := fun θ hθ ↦
    inwardArc_mem_ball hr.1 (by linarith) (abs_lt.2 hθ)
  have hcd : ∀ θ, HasDerivAt c (-((r : ℂ) * (-(Real.sin θ : ℂ) + Real.cos θ * I))) θ := fun θ ↦ by
    have := ((((Real.hasDerivAt_cos θ).ofReal_comp).add
      (((Real.hasDerivAt_sin θ).ofReal_comp).mul_const I)).const_mul (r : ℂ)).const_sub 1
    refine this.congr_deriv ?_
    push_cast
    ring
  have hfd : ∀ θ ∈ Ioo (-α) α, HasDerivAt (f ∘ c)
      (deriv f (c θ) * -((r : ℂ) * (-(Real.sin θ : ℂ) + Real.cos θ * I))) θ := fun θ hθ ↦ by
    have h := (hf.differentiableAt (isOpen_ball.mem_nhds (hball θ hθ))).hasDerivAt
    simpa [Function.comp_def] using HasDerivAt.comp_of_eq θ h (hcd θ) rfl
  set φ := f ∘ c with hφ
  have hφc : ContinuousOn φ (Ioo (-α) α) := fun θ hθ ↦ (hfd θ hθ).continuousAt.continuousWithinAt
  have hcont : Continuous c := by rw [hcdef]; unfold inwardArc; fun_prop
  have hbound : ∀ s t, s ≤ t → Icc s t ⊆ Ioo (-α) α → ENNReal.ofReal (dist (φ t) (φ s)) ≤
      ∫⁻ θ in Ioc s t, ENNReal.ofReal (r * ‖deriv f (c θ)‖) := fun s t hst hsub ↦ by
    have hdc : ContinuousOn (deriv f) (ball 0 1) := (hf.deriv isOpen_ball).continuousOn
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := φ) (a := s) (b := t) (fun θ hθ ↦ hfd θ (hsub (uIcc_of_le hst ▸ hθ)))
      (((hdc.comp hcont.continuousOn fun θ hθ ↦ hball θ (hsub (uIcc_of_le hst ▸ hθ))).mul
        (by fun_prop)).intervalIntegrable)
    rw [intervalIntegral.integral_of_le hst] at hint
    rw [dist_eq_norm, ← hint, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun θ ↦ ?_)
    rw [← ofReal_norm]
    have : ‖(-(Real.sin θ : ℂ) + Real.cos θ * I)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
      simp [normSq_apply, ← sq, -ofReal_cos, -ofReal_sin, Real.sin_sq_add_cos_sq]
    rw [norm_mul, norm_neg, norm_mul, this, norm_real, Real.norm_of_nonneg hr.1.le, mul_one,
      mul_comm]
  have hℓ : ∫⁻ θ in Ioo (-α) α, ENNReal.ofReal (r * ‖deriv f (c θ)‖) ≠ ∞ :=
    (hlen.trans_lt ENNReal.ofReal_lt_top).ne
  have hdist : ∀ s ∈ Ioo (-α) α, ∀ t ∈ Ioo (-α) α, dist (φ t) (φ s) ≤ ε := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm]; exact this t ht s hs (le_of_not_ge hst)
    rw [← ENNReal.ofReal_le_ofReal_iff hε.le]
    exact (hbound s t hst (Icc_subset_Ioo hs.1 ht.2)).trans ((lintegral_mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Ioo hs.1 ht.2))).trans hlen)
  have hcauchy : ∀ (l : Filter ℝ) (J : ℝ → Set ℝ), l.NeBot →
      (∀ d > 0, J d ⊆ Ioo (-α) α ∧ J d ∈ l ∧ (J d).OrdConnected ∧
        volume (J d) ≤ ENNReal.ofReal d) → ∃ a, Tendsto φ l (𝓝 a) := by
    intro l J hl hJ
    refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨hl.map _, fun e he ↦ ?_⟩)
    obtain ⟨d, hd, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hℓ
      (ε := ENNReal.ofReal e) (by simp [he])
    obtain ⟨d', hd', hdd⟩ := ENNReal.lt_iff_exists_real_btwn.1 hd
    have hd'pos : 0 < d' := ENNReal.ofReal_pos.1 hdd.1
    obtain ⟨hJs, hJl, hJo, hJv⟩ := hJ d' hd'pos
    refine ⟨φ '' J d', image_mem_map hJl, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm]; exact this t ht s hs (le_of_not_ge hst)
    rw [dist_comm, ← ENNReal.ofReal_lt_ofReal_iff he]
    refine (hbound s t hst ((hJo.out hs ht).trans hJs)).trans_lt ?_
    have hIJ : Ioc s t ⊆ J d' := Ioc_subset_Icc_self.trans (hJo.out hs ht)
    have := hsmall (Ioc s t) ((Measure.restrict_apply_le _ _).trans_lt
      ((measure_mono hIJ).trans_lt (hJv.trans_lt hdd.2)))
    rwa [Measure.restrict_restrict_of_subset (hIJ.trans hJs)] at this
  obtain ⟨a, ha⟩ := hcauchy (𝓝[>] (-α)) (fun d ↦ Ioo (-α) (min α (-α + d))) inferInstance
    fun d hd ↦ ⟨Ioo_subset_Ioo_right (min_le_left _ _),
      Ioo_mem_nhdsGT (lt_min (by linarith) (by linarith)), ordConnected_Ioo,
      by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by
        linarith [min_le_right α (-α + d)])⟩
  obtain ⟨b, hb⟩ := hcauchy (𝓝[<] α) (fun d ↦ Ioo (max (-α) (α - d)) α) inferInstance
    fun d hd ↦ ⟨Ioo_subset_Ioo_left (le_max_left _ _),
      Ioo_mem_nhdsLT (max_lt (by linarith) (by linarith)), ordConnected_Ioo,
      by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by
        linarith [le_max_right (-α) (α - d)])⟩
  set ψ := extendFrom (Ioo (-α) α) φ with hψ
  have hψc : ContinuousOn ψ (Icc (-α) α) := continuousOn_Icc_extendFrom_Ioo hφc ha hb
  have hψeq : ∀ θ ∈ Ioo (-α) α, ψ θ = φ θ := extendFrom_extends hφc
  have hab : -α < α := by linarith
  have hψa : ψ (-α) = a := eq_lim_at_left_extendFrom_Ioo hab ha
  have hψb : ψ α = b := eq_lim_at_right_extendFrom_Ioo hab hb
  -- an endpoint limit is not in `Ω`, as its preimage would be on the unit circle
  have hbd : ∀ (l : Filter ℝ) [l.NeBot] (e : ℝ) (w : ℂ), l ≤ 𝓝 e → Ioo (-α) α ∈ l →
      ‖c e‖ = 1 → Tendsto φ l (𝓝 w) → w ∈ closure Ω \ Ω := by
    intro l _ e w hl hmem he hw
    refine ⟨mem_closure_of_tendsto hw (eventually_of_mem hmem fun θ hθ ↦ hm (hball θ hθ)),
      fun hwΩ ↦ ?_⟩
    have h1 : Tendsto (fun θ ↦ g (φ θ)) l (𝓝 (g w)) :=
      (hg w hwΩ).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hw, eventually_of_mem hmem fun θ hθ ↦ hm (hball θ hθ)⟩)
    have h2 : c e = g w := tendsto_nhds_unique ((hcont.tendsto e).mono_left hl)
      (h1.congr' (eventually_of_mem hmem fun θ hθ ↦ hgf (hball θ hθ)))
    rw [h2] at he
    exact (mem_ball_zero_iff.1 (hgm hwΩ)).ne he
  have hend : ∀ e, |e| = α → ‖c e‖ = 1 := fun e he ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
    simp [c, inwardArc, normSq_apply, -ofReal_cos, -ofReal_sin]
    have hcos : Real.cos e = r / 2 := by
      rw [← Real.cos_abs, he, hα, Real.cos_arccos (by linarith [hr.1]) (by linarith)]
    rw [hcos]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq e - r ^ 2 * (Real.cos e + r / 2) * hcos
  have himage : ψ '' Icc (-α) α = φ '' Ioo (-α) α ∪ {a, b} := by
    rw [← Ioo_union_both hab.le, image_union, image_pair, image_congr hψeq, hψa, hψb]
  refine ⟨ψ '' Icc (-α) α, a, b, isCompact_Icc.image_of_continuousOn hψc,
    isPreconnected_Icc.image _ hψc, ⟨-α, left_mem_Icc.2 hab.le, hψa⟩,
    ⟨α, right_mem_Icc.2 hab.le, hψb⟩,
    hbd _ (-α) a nhdsWithin_le_nhds (Ioo_mem_nhdsGT hab) (hend _ (by simp [abs_of_pos hαpos])) ha,
    hbd _ α b nhdsWithin_le_nhds (Ioo_mem_nhdsLT hab) (hend _ (abs_of_pos hαpos)) hb,
    ?_, ?_, ?_⟩
  · rw [himage]
    exact union_subset_union_left _ (image_subset_iff.2 fun θ hθ ↦ hm (hball θ hθ))
  · have hnear : ∀ s ∈ Ioo (-α) α, dist (φ s) a ≤ ε := fun s hs ↦
      le_of_tendsto (tendsto_const_nhds.dist ha)
        (eventually_of_mem (Ioo_mem_nhdsGT hab) fun t ht ↦ hdist t ht s hs)
    rw [himage]
    refine union_subset (image_subset_iff.2 fun θ hθ ↦ hnear θ hθ) (insert_subset_iff.2
      ⟨mem_closedBall_self hε.le, singleton_subset_iff.2 ?_⟩)
    exact le_of_tendsto (hb.dist tendsto_const_nhds)
      (eventually_of_mem (Ioo_mem_nhdsLT hab) hnear)
  · rintro _ ⟨z, ⟨hz, hzr⟩, rfl⟩
    obtain ⟨θ, hθ, rfl⟩ := exists_eq_inwardArc hr.1 (mem_ball_zero_iff.1 hz) hzr
    exact ⟨θ, Ioo_subset_Icc_self (abs_lt.1 hθ), hψeq θ (abs_lt.1 hθ)⟩

end Port

end
