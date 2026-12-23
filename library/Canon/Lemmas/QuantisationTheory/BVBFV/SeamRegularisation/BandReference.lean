/-
The reference primitive in windows.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandSquashed
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerExtension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The reference primitive in a window

At the fixed heights the squashed form does not see the window.  The integral of the differential
along the segments from them is stable: away from the ends the segments keep off the seam, where
the differential is continuous down to width zero, and near them it is bounded by the inverse root
of the distance to the end plus the width, when it is a squashed reading of half orders.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.segmentIntegrand`: the form along the segment.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.continuousOn_chartReading`
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_segmentIntegral_bound`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.isTameStable_referencePrimitive`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold Metric MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {s s' : S}

/-- The reading of a form smooth over a set of heights is continuous over it. -/
theorem continuousOn_chartReading {D : Set (ℝ × ℝ × ℝ)}
    {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ}
    (hΦ : IsSmoothFormOn (cornerModel k) {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ D} Φ) :
    ContinuousOn (chartReading s s' Φ)
      (((extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target) ×ˢ D) := by
  rintro ⟨v, h⟩ ⟨hv, hh⟩
  set θ := extChartAt (cornerModel k) ((s, s'), h)
  have hθ : θ = ((extChartAt (𝓡 k) s).prod (extChartAt (𝓡 k) s')).prod
      (PartialEquiv.refl (ℝ × ℝ × ℝ)) := by
    rw [show θ = extChartAt (cornerModel k) ((s, s'), h) from rfl, extChartAt_prod, extChartAt_prod,
      extChartAt_model_space_eq_id]
  have ht : (v, h) ∈ θ.target := by rw [hθ]; exact ⟨hv, mem_univ h⟩
  have hmem : θ.symm (v, h) ∈ {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ D} := by rw [hθ]; exact hh
  have hc := (contDiffWithinAt_formInChart _ ht (hΦ _ hmem)).continuousWithinAt
  rw [ModelWithCorners.range_eq_univ] at hc
  refine ((continuousWithinAt_univ _ _).1 hc).continuousWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun x hx => ?_) ?_
  · exact (formInChartB_eq_chartReading h hx.1 Φ).symm
  · exact (formInChartB_eq_chartReading h hv Φ).symm

/-- The velocity of the segments from the fixed heights. -/
theorem fderiv_referenceSegment_apply (δ : ℝ) (h : ℝ × ℝ × ℝ) (τ : ℝ) (a : ℝ × ℝ × ℝ) (ρ : ℝ) :
    fderiv ℝ (referenceSegment δ) (h, τ) (a, ρ) =
      (a.1 * Real.smoothTransition τ + (h.1 + δ / 4) * (deriv Real.smoothTransition τ * ρ),
        a.2.1 * Real.smoothTransition τ + (h.2.1 - δ / 4) * (deriv Real.smoothTransition τ * ρ),
        a.2.2) := by
  set π₁ : (ℝ × ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  set π₂ : (ℝ × ℝ × ℝ) × ℝ →L[ℝ] ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  set π₃ : (ℝ × ℝ × ℝ) × ℝ →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  have hs : HasFDerivAt (fun x : (ℝ × ℝ × ℝ) × ℝ => Real.smoothTransition x.2)
      (deriv Real.smoothTransition τ • ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ) (h, τ) :=
    HasDerivAt.comp_hasFDerivAt (h, τ)
      (h₂ := Real.smoothTransition) (f := fun x : (ℝ × ℝ × ℝ) × ℝ => x.2)
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) τ).hasDerivAt
      hasFDerivAt_snd
  have h' : HasFDerivAt (referenceSegment δ)
      (((h.1 - -(δ / 4)) • (deriv Real.smoothTransition τ • ContinuousLinearMap.snd ℝ _ ℝ) +
          Real.smoothTransition τ • π₁).prod
        (((h.2.1 - δ / 4) • (deriv Real.smoothTransition τ • ContinuousLinearMap.snd ℝ _ ℝ) +
          Real.smoothTransition τ • π₂).prod π₃)) (h, τ) :=
    (((π₁.hasFDerivAt.sub_const _).mul hs).const_add _).prodMk
      ((((π₂.hasFDerivAt.sub_const _).mul hs).const_add _).prodMk π₃.hasFDerivAt)
  rw [h'.fderiv]
  simp [π₁, π₂, π₃]
  constructor <;> ring

/-- The integral of the velocity of the transition over the root of the distance to its end plus
a width. -/
theorem integral_transition_div_sqrt_le {w τ : ℝ} (hw : 0 < w) :
    IntervalIntegrable (fun x => deriv Real.smoothTransition x /
        √(w + (1 - Real.smoothTransition x))) volume τ 1 ∧
      ∫ x in τ..1, deriv Real.smoothTransition x / √(w + (1 - Real.smoothTransition x)) ≤
        2 * √(w + (1 - Real.smoothTransition τ)) := by
  have hpos : ∀ x, 0 < w + (1 - Real.smoothTransition x) := fun x =>
    add_pos_of_pos_of_nonneg hw (sub_nonneg.2 (Real.smoothTransition.le_one x))
  have hsd : ∀ x, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := fun x =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  have hd : ∀ x, HasDerivAt (fun y => -2 * √(w + (1 - Real.smoothTransition y)))
      (deriv Real.smoothTransition x / √(w + (1 - Real.smoothTransition x))) x := fun x => by
    refine (((((hsd x).const_sub 1).const_add w).sqrt (hpos x).ne').const_mul (-2)).congr_deriv ?_
    field_simp
  have hi : IntervalIntegrable (fun x => deriv Real.smoothTransition x /
      √(w + (1 - Real.smoothTransition x))) volume τ 1 :=
    (Continuous.div ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl)
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.sub
        Real.smoothTransition.continuous))) fun x => (Real.sqrt_pos.2 (hpos
            x)).ne').intervalIntegrable
      τ 1
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi,
    Real.smoothTransition.one, sub_self, add_zero]
  linarith [Real.sqrt_nonneg w, Real.sqrt_nonneg (w + (1 - Real.smoothTransition τ))]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n : ℕ}
  {O U : Set X} {δ r : ℝ}
  {G : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin (n + 1)]→L[ℝ] ℝ}

/-- A form along the segment from the fixed heights, its first velocity that of the segment. -/
def segmentIntegrand (δ : ℝ) (G : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (v : X) (h : ℝ × ℝ × ℝ) (u : Fin n → X × (ℝ × ℝ × ℝ)) (τ : ℝ) : ℝ :=
  G (v, referenceSegment δ (h, τ)) (Fin.cons (0, fderiv ℝ (referenceSegment δ) (h, τ) (0, 1))
    fun i => ((u i).1, fderiv ℝ (referenceSegment δ) (h, τ) ((u i).2, 0)))

omit [FiniteDimensional ℝ X] in
/-- The integrand is continuous where the form is. -/
theorem continuous_segmentIntegrand (hG : ContinuousOn G (U ×ˢ heightDomain δ)) {v : X}
    (hv : v ∈ U) {h : ℝ × ℝ × ℝ} (hh : h ∈ heightDomain δ) (u : Fin n → X × (ℝ × ℝ × ℝ)) :
    Continuous (segmentIntegrand δ G v h u) := by
  have hs := (contDiff_referenceSegment δ).continuous
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  refine continuous_eval.comp (Continuous.prodMk (hG.comp_continuous (by fun_prop)
    fun τ => ⟨hv, referenceSegment_mem hh τ⟩) (Continuous.finCons ?_ ?_))
  · simp only [fderiv_referenceSegment_apply]
    fun_prop
  · simp only [fderiv_referenceSegment_apply]
    fun_prop

/-- A point of a window at a small width is in the height domain. -/
theorem windowHeights_subset_heightDomain {C w : ℝ} (hw : 0 < w) (hwδ : w < δ / 8)
    (hC : C * w < δ) : windowHeights C w ⊆ heightDomain δ := fun _ hh =>
  ⟨hh.1.trans_lt hC, hh.2.1.trans_lt hC, hh.2.2.symm ▸ ⟨hw, hwδ⟩⟩

/-- Away from the end the segment keeps off the seam by a multiple of `1 - smoothTransition`. -/
theorem le_abs_referenceSegment {η a e σ : ℝ} (hδ : 0 < δ) (hη : η ≤ 1 - σ) (h0 : 0 ≤ σ)
    (ha : |a| ≤ δ * η / 16) (he : e = 1 ∨ e = -1) :
    δ * η / 8 ≤ |e * (δ / 4) + (a - e * (δ / 4)) * σ| := by
  have h1 : |a * σ| ≤ δ * η / 16 := by
    rw [abs_mul, abs_of_nonneg h0]
    have hη0 : 0 ≤ η := by nlinarith [abs_nonneg a]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans ha
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have h2 : δ * η ≤ δ * (1 - σ) := mul_le_mul_of_nonneg_left hη hδ.le
  rcases he with rfl | rfl
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

/-- A continuous function on a compact set is uniformly near its value without heights. -/
theorem exists_uniform_near {f : (X × (ℝ × ℝ)) × (ℝ × (Fin n → X × (ℝ × ℝ))) → ℝ} {T : Set ℝ}
    (hO : IsCompact O) (hT : IsCompact T) (R C : ℝ)
    (hf : ContinuousOn f ((O ×ˢ closedBall 0 R) ×ˢ univ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ v ∈ O, ∀ τ ∈ T, ∀ (p : ℝ × ℝ) (a : Fin n → X) (b : Fin n → ℝ × ℝ),
      ‖p‖ ≤ R → ‖p‖ < ρ → (∀ i, ‖a i‖ ≤ C) → (∀ i, ‖b i‖ ≤ C ∧ ‖b i‖ < ρ) →
        |f ((v, p), (τ, fun i => (a i, b i))) - f ((v, 0), (τ, fun i => (a i, 0)))| ≤ ε := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have hK := (hO.prod (isCompact_closedBall (0 : ℝ × ℝ) R)).prod
    (hT.prod (isCompact_closedBall (0 : Fin n → X × (ℝ × ℝ)) |C|))
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hf.mono (prod_mono Subset.rfl (subset_univ _)))) ε hε
  refine ⟨ρ, hρ, fun v hv τ hτ p a b hpR hp ha hb => ?_⟩
  have hR : (0 : ℝ) ≤ R := (norm_nonneg p).trans hpR
  have h' := h ((v, p), (τ, fun i => (a i, b i)))
    ⟨⟨hv, mem_closedBall_zero_iff.2 hpR⟩, hτ, mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => norm_prod_le_iff.2
        ⟨(ha i).trans (le_abs_self C), (hb i).1.trans (le_abs_self C)⟩)⟩
    ((v, 0), (τ, fun i => (a i, 0)))
    ⟨⟨hv, mem_closedBall_self hR⟩, hτ, mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => norm_prod_le_iff.2
        ⟨(ha i).trans (le_abs_self C), by simp⟩)⟩
    (max_lt (max_lt (by rwa [dist_self]) (by rwa [dist_zero_right]))
      (max_lt (by rwa [dist_self]) ((dist_pi_lt_iff hρ).2 fun i =>
        max_lt (by rwa [dist_self]) (by rw [dist_zero_right]; exact (hb i).2))))
  rw [Real.dist_eq] at h'
  exact h'.le

/-- **Away from the end** the integral along the segment depends on the feet alone up to any given
error, if the form is continuous and, off the seam, does not see the width. -/
theorem exists_middleSegment_bound (hδ : 0 < δ) (hO : IsCompact O) (hOU : O ⊆ U)
    (hG : ContinuousOn G (U ×ˢ heightDomain δ))
    (hfro : ∀ v ∈ U, ∀ h ∈ heightDomain δ, h.2.2 < |h.1| → h.2.2 < |h.2.1| →
      ∀ w₀ ∈ Ioo 0 (δ / 8), w₀ < |h.1| → w₀ < |h.2.1| → ∀ u, G (v, h) u =
        G (v, (h.1, h.2.1, w₀)) fun i => ((u i).1, ((u i).2.1, (u i).2.2.1, 0)))
    {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Ico (0 : ℝ) 1) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > (0 : ℝ), ∀ v ∈ O, ∀ w ∈ Ioc 0 σ, ∀ h ∈ windowHeights C w, ∀ h' ∈ windowHeights C w,
      ∀ u u' : Fin n → X × (ℝ × ℝ × ℝ), IsTame C w u → IsTame C w u' →
        (∀ i, (u' i).1 = (u i).1) →
          |(∫ τ in (0 : ℝ)..τ₁, segmentIntegrand δ G v h u τ) -
            ∫ τ in (0 : ℝ)..τ₁, segmentIntegrand δ G v h' u' τ| ≤ ε := by
  obtain ⟨hτ0, hτ1⟩ := hτ₁
  set η := 1 - Real.smoothTransition τ₁
  have hη : 0 < η := sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one hτ1)
  have hη1 : η ≤ 1 := by linarith [Real.smoothTransition.nonneg τ₁]
  set w₀ := δ * η / 32
  have hδη : δ * η ≤ δ := mul_le_of_le_one_right hδ.le hη1
  have hw₀ : w₀ ∈ Ioo 0 (δ / 8) := ⟨by positivity, by simp only [w₀]; linarith⟩
  set 𝓕 : (X × (ℝ × ℝ)) × (ℝ × (Fin n → X × (ℝ × ℝ))) → ℝ := fun z =>
    G (z.1.1, (-(δ / 4) + (z.1.2.1 + δ / 4) * Real.smoothTransition z.2.1,
        δ / 4 + (z.1.2.2 - δ / 4) * Real.smoothTransition z.2.1, w₀))
      (Fin.cons (α := fun _ => X × (ℝ × ℝ × ℝ))
        (0, ((z.1.2.1 + δ / 4) * deriv Real.smoothTransition z.2.1,
          (z.1.2.2 - δ / 4) * deriv Real.smoothTransition z.2.1, 0))
        fun i => ((z.2.2 i).1, ((z.2.2 i).2.1 * Real.smoothTransition z.2.1,
          (z.2.2 i).2.2 * Real.smoothTransition z.2.1, 0))) with h𝓕def
  have h𝓕 : ContinuousOn 𝓕 ((O ×ˢ closedBall 0 (δ * η / 16)) ×ˢ univ) := by
    have hd : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    refine continuous_eval.comp_continuousOn (ContinuousOn.prodMk (hG.comp ?_ fun z hz => ?_) ?_)
    · exact Continuous.continuousOn (by fun_prop)
    · obtain ⟨⟨hv, hp⟩, -⟩ := hz
      rw [mem_closedBall_zero_iff, norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
      have hh : (z.1.2.1, z.1.2.2, w₀) ∈ heightDomain δ :=
        ⟨hp.1.trans_lt (by linarith), hp.2.trans_lt (by linarith), hw₀⟩
      have := referenceSegment_mem hh z.2.1
      simp only [referenceSegment, sub_neg_eq_add] at this
      exact ⟨hOU hv, this⟩
    · exact (Continuous.finCons (by fun_prop) (by fun_prop)).continuousOn
  set C₁ := |C| + 1
  have hC₁ : 0 < C₁ := by positivity
  obtain ⟨ρ, hρ, hunif⟩ := exists_uniform_near hO (isCompact_Icc (a := (0 : ℝ)) (b := τ₁))
    (δ * η / 16) C₁ h𝓕 (half_pos hε)
  set σ := min (min (δ * η / (32 * C₁)) 1) (min (ρ / (2 * C₁)) ((ρ / (2 * C₁)) ^ 2))
  refine ⟨σ, by positivity, fun v hv w ⟨hw0, hwσ⟩ h hh h' hh' u u' hu hu' he => ?_⟩
  simp only [σ, le_min_iff] at hwσ
  obtain ⟨⟨hwδ, hw1⟩, hwρ, hwρ2⟩ := hwσ
  rw [le_div_iff₀ (by positivity)] at hwδ hwρ
  have hCC : C ≤ C₁ := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  have hCw : C₁ * w ≤ δ * η / 32 := by linarith
  have hwC : w ≤ C₁ * w := le_mul_of_one_le_left hw0.le (le_add_of_nonneg_left (abs_nonneg C))
  have hsw : C₁ * √w ≤ ρ / 2 := by
    refine (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hwρ2).trans_eq
      (Real.sqrt_sq (by positivity))) hC₁.le).trans_eq ?_
    field_simp
  have hsw1 : √w ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by rwa [one_pow])
  have key : ∀ h ∈ windowHeights C₁ w, ∀ u : Fin n → X × (ℝ × ℝ × ℝ), IsTame C₁ w u →
      ∀ τ ∈ Icc 0 τ₁,
        |segmentIntegrand δ G v h u τ - 𝓕 ((v, 0), (τ, fun i => ((u i).1, 0)))| ≤ ε / 2 := by
    intro h hh u hu τ hτ
    have hhD := windowHeights_subset_heightDomain (δ := δ) hw0 (by linarith) (by linarith) hh
    obtain ⟨k1, k2, k3⟩ := hh
    have hσ : η ≤ 1 - Real.smoothTransition τ :=
      sub_le_sub_left (Real.smoothTransition.monotone hτ.2) 1
    have hA := le_abs_referenceSegment hδ hσ (Real.smoothTransition.nonneg τ)
      (k1.trans (by linarith)) (Or.inr rfl : (-1 : ℝ) = 1 ∨ _)
    have hB := le_abs_referenceSegment hδ hσ (Real.smoothTransition.nonneg τ)
      (k2.trans (by linarith)) (Or.inl rfl : (1 : ℝ) = 1 ∨ _)
    simp only [neg_one_mul, one_mul] at hA hB
    have hδη' : 0 < δ * η := mul_pos hδ hη
    have e : segmentIntegrand δ G v h u τ =
        𝓕 ((v, (h.1, h.2.1)), (τ, fun i => ((u i).1, ((u i).2.1, (u i).2.2.1)))) := by
      refine (hfro v (hOU hv) _ (referenceSegment_mem hhD τ) (show h.2.2 < _ from ?_)
        (show h.2.2 < _ from ?_) w₀ hw₀ (show w₀ < _ from ?_) (show w₀ < _ from ?_) _).trans ?_
      · exact lt_of_lt_of_le (by rw [k3]; linarith) hA
      · exact lt_of_lt_of_le (by rw [k3]; linarith) hB
      · exact lt_of_lt_of_le (by simp only [w₀]; linarith) hA
      · exact lt_of_lt_of_le (by simp only [w₀]; linarith) hB
      · simp only [h𝓕def, referenceSegment, sub_neg_eq_add]
        refine congrArg _ (funext (Fin.cases ?_ fun i => ?_))
        · simp [fderiv_referenceSegment_apply]
        · simp [fderiv_referenceSegment_apply]
    rw [e]
    have hvel : ∀ i, ‖((u i).2.1, (u i).2.2.1)‖ ≤ C₁ * √w := fun i =>
      norm_prod_le_iff.2 ⟨(norm_prod_le_iff.1 (hu i).2).1,
        (norm_prod_le_iff.1 (norm_prod_le_iff.1 (hu i).2).2).1⟩
    exact hunif v hv τ hτ _ (fun i => (u i).1) (fun i => ((u i).2.1, (u i).2.2.1))
      ((norm_prod_le_iff.2 ⟨k1, k2⟩).trans (by linarith))
      ((norm_prod_le_iff.2 ⟨k1, k2⟩).trans_lt (by linarith)) (fun i => (hu i).1)
      fun i => ⟨(hvel i).trans (mul_le_of_le_one_right hC₁.le hsw1),
        (hvel i).trans_lt (by linarith)⟩
  have hh₁ := windowHeights_mono hw0.le hCC hh
  have hh₁' := windowHeights_mono hw0.le hCC hh'
  have hI : ∀ h ∈ windowHeights C₁ w, ∀ u : Fin n → X × (ℝ × ℝ × ℝ),
      IntervalIntegrable (segmentIntegrand δ G v h u) volume 0 τ₁ := fun h hh u =>
    (continuous_segmentIntegrand hG (hOU hv)
      (windowHeights_subset_heightDomain (δ := δ) hw0 (by linarith) (by linarith) hh)
          u).intervalIntegrable
      0 τ₁
  rw [← intervalIntegral.integral_sub (hI h hh₁ u) (hI h' hh₁' u')]
  refine (Real.norm_eq_abs _).symm.le.trans ((intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε) fun τ hτ => ?_).trans ?_)
  · rw [uIoc_of_le hτ0] at hτ
    have e := key h hh₁ u (hu.mono hCC) τ ⟨hτ.1.le, hτ.2⟩
    have e' := key h' hh₁' u' (hu'.mono hCC) τ ⟨hτ.1.le, hτ.2⟩
    simp only [he] at e'
    rw [Real.norm_eq_abs]
    rw [abs_le] at e e' ⊢
    exact ⟨by linarith, by linarith⟩
  · rw [sub_zero, abs_of_nonneg hτ0]
    exact mul_le_of_le_one_right hε.le hτ1.le

/-- The segment near its end, and its distance to the end in terms of its heights. -/
theorem abs_referenceSegment_le {a e σ w C₁ η₀ : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (hσ : 1 - σ ≤ η₀) (ha : |a| ≤ C₁ * w) (he : |e| = 1) (hC₁ : 0 ≤ C₁) :
    |e * (δ / 4) + (a - e * (δ / 4)) * σ| ≤ δ / 4 * η₀ + C₁ * w ∧
      w + (1 - σ) ≤ (1 + 4 / δ * (1 + C₁)) * max w |e * (δ / 4) + (a - e * (δ / 4)) * σ| := by
  set b := e * (δ / 4) + (a - e * (δ / 4)) * σ with hb
  have hid : b = e * (δ / 4 * (1 - σ)) + a * σ := by rw [hb]; ring
  have hn : 0 ≤ 1 - σ := by linarith
  have k1 : |e * (δ / 4 * (1 - σ))| = δ / 4 * (1 - σ) := by
    rw [abs_mul, he, one_mul, abs_of_nonneg (mul_nonneg (by positivity) hn)]
  have k2 : |a * σ| ≤ C₁ * w := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans ha
  constructor
  · rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [k1]
    linarith [mul_le_mul_of_nonneg_left hσ (show 0 ≤ δ / 4 by positivity)]
  · have h3 : δ / 4 * (1 - σ) ≤ |b| + C₁ * w := by
      have := abs_sub b (a * σ)
      rw [show b - a * σ = e * (δ / 4 * (1 - σ)) by rw [hid]; ring, k1] at this
      linarith
    set m := max w |b|
    have h4 : δ / 4 * (1 - σ) ≤ (1 + C₁) * m := by
      nlinarith [le_max_left w |b|, le_max_right w |b|]
    have h5 : 1 - σ ≤ 4 / δ * (1 + C₁) * m := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    linarith [le_max_left w |b|]

omit [FiniteDimensional ℝ X] in
/-- A multiple of the first velocity multiplies the value. -/
theorem apply_cons_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y [⋀^Fin (n + 1)]→L[ℝ] ℝ) (c : ℝ) (a : Y) (f : Fin n → Y) :
    L (Fin.cons (c • a) f) = c * L (Fin.cons a f) := by
  have h := L.map_update_smul (Fin.cons a f) 0 c a
  simpa [Fin.update_cons_zero] using h

omit [FiniteDimensional ℝ X] in
/-- The velocity of the segment is, rescaled by the root of a positive number, a multiple of that
of the transition. -/
theorem segmentIntegrand_eq {v : X} {h : ℝ × ℝ × ℝ} {u : Fin n → X × (ℝ × ℝ × ℝ)} {τ ρ : ℝ}
    (hρ : 0 < ρ) :
    segmentIntegrand δ G v h u τ = deriv Real.smoothTransition τ / √ρ *
      G (v, referenceSegment δ (h, τ))
        (Fin.cons (0, (√ρ * (h.1 + δ / 4), √ρ * (h.2.1 - δ / 4), 0)) fun i =>
          ((u i).1, ((u i).2.1 * Real.smoothTransition τ,
            (u i).2.2.1 * Real.smoothTransition τ, (u i).2.2.2))) := by
  have hs := (Real.sqrt_pos.2 hρ).ne'
  rw [← apply_cons_smul]
  refine congrArg _ (funext (Fin.cases ?_ fun i => ?_))
  · simp [fderiv_referenceSegment_apply]
    constructor <;> field_simp
  · simp [fderiv_referenceSegment_apply]

/-- **Near the end** the integral along the segment is at most a multiple of the root of the width
and the distance to the end, for a squashed reading. -/
theorem exists_tailSegment_bound (hδ : 0 < δ) (hr : 0 < r) (hO : IsCompact O)
    (hread : HasSquashedReading O r G) (C : ℝ) :
    ∃ K η₀ σ : ℝ, 0 ≤ K ∧ 0 < η₀ ∧ 0 < σ ∧ ∀ v ∈ O, ∀ w ∈ Ioc 0 σ, ∀ h ∈ windowHeights C w,
      ∀ u : Fin n → X × (ℝ × ℝ × ℝ), IsTame C w u → ∀ τ₁ ≤ (1 : ℝ),
        1 - Real.smoothTransition τ₁ ≤ η₀ →
          |∫ τ in τ₁..1, segmentIntegrand δ G v h u τ| ≤
            K * √(w + (1 - Real.smoothTransition τ₁)) := by
  set C₁ := |C| + 1
  have hC₁ : 0 < C₁ := by positivity
  set A := C₁ + δ * √(1 + 4 / δ * (1 + C₁))
  obtain ⟨M, r₀, hr₀, hM⟩ := hread.exists_bound hr hO A
  refine ⟨2 * (|M| + 1), 2 * r₀ / δ, min r₀ (min (r₀ / (2 * C₁)) (δ / (2 * C₁))), by positivity,
    by positivity, by positivity, fun v hv w ⟨hw0, hwσ⟩ h hh u hu τ₁ hτ1 hη => ?_⟩
  simp only [le_min_iff] at hwσ
  obtain ⟨hwr₀, hwr, hwδ⟩ := hwσ
  rw [le_div_iff₀ (by positivity)] at hwr hwδ
  have hCC : C ≤ C₁ := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨k1, k2, k3⟩ := windowHeights_mono hw0.le hCC hh
  have hu' := hu.mono hCC
  obtain ⟨hint, hbd⟩ := integral_transition_div_sqrt_le (τ := τ₁) hw0
  refine (Real.norm_eq_abs _).symm.le.trans ((intervalIntegral.norm_integral_le_of_norm_le
    hτ1 (Eventually.of_forall fun τ hτ => ?_) (hint.const_mul (|M| + 1))).trans ?_)
  swap
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans (le_of_eq (by ring))
  set σ := Real.smoothTransition τ
  have hs0 : 0 ≤ σ := Real.smoothTransition.nonneg τ
  have hs' : σ ≤ 1 := Real.smoothTransition.le_one τ
  have hσ : 1 - σ ≤ 2 * r₀ / δ :=
    (sub_le_sub_left (Real.smoothTransition.monotone hτ.1.le) 1).trans hη
  set ρ := w + (1 - σ)
  have hρ : 0 < ρ := add_pos_of_pos_of_nonneg hw0 (sub_nonneg.2 hs')
  obtain ⟨hA1, hA2⟩ := abs_referenceSegment_le (e := -1) hδ hs0 hs' hσ k1 (by norm_num) hC₁.le
  obtain ⟨hB1, hB2⟩ := abs_referenceSegment_le (e := 1) hδ hs0 hs' hσ k2 abs_one hC₁.le
  simp only [neg_one_mul, one_mul, sub_neg_eq_add] at hA1 hA2 hB1 hB2
  have he : δ / 4 * (2 * r₀ / δ) = r₀ / 2 := by field_simp; ring
  have hcδ : |h.1 + δ / 4| ≤ δ ∧ |h.2.1 - δ / 4| ≤ δ := by
    obtain ⟨a1, a2⟩ := abs_le.1 k1
    obtain ⟨b1, b2⟩ := abs_le.1 k2
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hvel : ∀ {x c : ℝ}, ρ ≤ (1 + 4 / δ * (1 + C₁)) * max w |x| → |c| ≤ δ →
      |√ρ * c| ≤ A * √(max w |x|) := fun {x c} hx hc => by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul (Real.sqrt_le_sqrt hx) hc (abs_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul (by positivity), mul_comm _ δ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (Real.sqrt_nonneg _)
  have hup : ∀ x : ℝ, C₁ * √w ≤ A * √(max w |x|) := fun x =>
    mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.sqrt_le_sqrt (le_max_left _ _)) (Real.sqrt_nonneg _) (by positivity)
  have hb : |G (v, referenceSegment δ (h, τ))
      (Fin.cons (0, (√ρ * (h.1 + δ / 4), √ρ * (h.2.1 - δ / 4), 0)) fun i =>
        ((u i).1, ((u i).2.1 * σ, (u i).2.2.1 * σ, (u i).2.2.2)))| ≤ |M| + 1 := by
    refine (hM v hv _ ?_ ?_ ?_ _ (Fin.cases ?_ fun i => ?_)).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
    · simpa [referenceSegment] using hA1.trans (by linarith)
    · simpa [referenceSegment] using hB1.trans (by linarith)
    · show h.2.2 ∈ Ioc 0 r₀
      rw [k3]
      exact ⟨hw0, hwr₀⟩
    · simp only [Fin.cons_zero, referenceSegment, sub_neg_eq_add, norm_zero, abs_zero, k3]
      exact ⟨by positivity, hvel hA2 hcδ.1, hvel hB2 hcδ.2, by positivity⟩
    · simp only [Fin.cons_succ, referenceSegment, sub_neg_eq_add, k3, abs_mul, abs_of_nonneg hs0]
      obtain ⟨a1, a2⟩ := norm_prod_le_iff.1 (hu' i).2
      obtain ⟨a3, a4⟩ := norm_prod_le_iff.1 a2
      exact ⟨(hu' i).1.trans (le_add_of_nonneg_right (by positivity)),
        (mul_le_of_le_one_right (abs_nonneg _) hs').trans (a1.trans (hup _)),
        (mul_le_of_le_one_right (abs_nonneg _) hs').trans (a3.trans (hup _)),
        a4.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (Real.sqrt_nonneg _))⟩
  rw [Real.norm_eq_abs, segmentIntegrand_eq hρ, abs_mul, abs_div,
    abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (|M| + 1)]
  exact mul_le_mul_of_nonneg_left hb
    (div_nonneg Real.smoothTransition.monotone.deriv_nonneg (Real.sqrt_nonneg _))

/-- **The integral along the segments is stable**: continuous off the seam, blind there to the
width, and a squashed reading near it. -/
theorem exists_segmentIntegral_bound (hδ : 0 < δ) (hr : 0 < r) (hO : IsCompact O) (hOU : O ⊆ U)
    (hG : ContinuousOn G (U ×ˢ heightDomain δ))
    (hfro : ∀ v ∈ U, ∀ h ∈ heightDomain δ, h.2.2 < |h.1| → h.2.2 < |h.2.1| →
      ∀ w₀ ∈ Ioo 0 (δ / 8), w₀ < |h.1| → w₀ < |h.2.1| → ∀ u, G (v, h) u =
        G (v, (h.1, h.2.1, w₀)) fun i => ((u i).1, ((u i).2.1, (u i).2.2.1, 0)))
    (hread : HasSquashedReading O r G) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > (0 : ℝ), σ < δ / 8 ∧ |C| * σ < δ ∧
      ∀ v ∈ O, ∀ w ∈ Ioc 0 σ, ∀ h ∈ windowHeights C w, ∀ h' ∈ windowHeights C w,
        ∀ u u' : Fin n → X × (ℝ × ℝ × ℝ), IsTame C w u → IsTame C w u' →
          (∀ i, (u' i).1 = (u i).1) →
            |(∫ τ in (0 : ℝ)..1, segmentIntegrand δ G v h u τ) -
              ∫ τ in (0 : ℝ)..1, segmentIntegrand δ G v h' u' τ| ≤ ε := by
  obtain ⟨K, η₀, σ₁, hK, hη₀, hσ₁, htail⟩ := exists_tailSegment_bound hδ hr hO hread C
  set η := min η₀ ((ε / (4 * (K + 1))) ^ 2 / 2)
  have hη : 0 < η := lt_min hη₀ (by positivity)
  obtain ⟨τ₁, hτ₁0, hτ₁1, hτ₁⟩ : ∃ τ₁ : ℝ, 0 ≤ τ₁ ∧ τ₁ < 1 ∧
      1 - Real.smoothTransition τ₁ ≤ η := by
    have h1 : ∀ᶠ x in 𝓝[<] (1 : ℝ), 1 - η < Real.smoothTransition x ∧ 0 ≤ x := by
      refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ (eventually_ge_nhds one_pos))
      exact Real.smoothTransition.continuous.continuousAt.eventually (lt_mem_nhds (by
        rw [Real.smoothTransition.one]; linarith))
    obtain ⟨x, ⟨hx, hx0⟩, hx1⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨x, hx0, hx1, by linarith⟩
  obtain ⟨σ₂, hσ₂, hmid⟩ :=
    exists_middleSegment_bound hδ hO hOU hG hfro ⟨hτ₁0, hτ₁1⟩ C (half_pos hε)
  set σ := min (min σ₁ σ₂) (min η (δ / (16 * (|C| + 1))))
  have hσ : σ * (16 * (|C| + 1)) ≤ δ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hσ0 : 0 < σ := by positivity
  have hσC : |C| * σ < δ := by nlinarith [abs_nonneg C]
  have hσδ : σ < δ / 8 := by nlinarith [abs_nonneg C]
  refine ⟨σ, hσ0, hσδ, hσC, fun v hv w hw h hh h' hh' u u' hu hu' he => ?_⟩
  have hwη : w ≤ η := hw.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hI : ∀ h ∈ windowHeights C w, ∀ u : Fin n → X × (ℝ × ℝ × ℝ), ∀ a b : ℝ,
      IntervalIntegrable (segmentIntegrand δ G v h u) volume a b := fun h hh u a b =>
    (continuous_segmentIntegrand hG (hOU hv) (windowHeights_subset_heightDomain (δ := δ) hw.1
      (hw.2.trans_lt hσδ) (((mul_le_mul_of_nonneg_right (le_abs_self C) hw.1.le).trans
        (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg C))).trans_lt hσC) hh) u).intervalIntegrable
      a b
  have hsmall : ∀ h ∈ windowHeights C w, ∀ u : Fin n → X × (ℝ × ℝ × ℝ), IsTame C w u →
      |∫ τ in τ₁..1, segmentIntegrand δ G v h u τ| ≤ ε / 4 := fun h hh u hu => by
    refine (htail v hv w ⟨hw.1, hw.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ h hh u hu
      τ₁ hτ₁1.le (hτ₁.trans (min_le_left _ _))).trans ?_
    refine (mul_le_mul (le_add_of_nonneg_right (zero_le_one' ℝ)) (Real.sqrt_le_sqrt
      (show w + (1 - Real.smoothTransition τ₁) ≤ (ε / (4 * (K + 1))) ^ 2 from ?_))
        (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    · linarith [min_le_right η₀ ((ε / (4 * (K + 1))) ^ 2 / 2)]
    · rw [Real.sqrt_sq (by positivity)]
      field_simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI h hh u 0 τ₁) (hI h hh u τ₁ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hI h' hh' u' 0 τ₁) (hI h' hh' u' τ₁ 1)]
  have e := hmid v hv w ⟨hw.1, hw.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    h hh h' hh' u u' hu hu' he
  have e1 := hsmall h hh u hu
  have e2 := hsmall h' hh' u' hu'
  rw [abs_le] at e e1 e2 ⊢
  exact ⟨by linarith, by linarith⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S}
  {t : M → ℝ}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}
  {P : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- **The reference primitive is stable in windows**, when its differential is a squashed reading
of half orders. -/
theorem IsSeamCollar.isTameStable_referencePrimitive
    (hC : IsSeamCollar (k := k) seam V B p t δ) (hO : IsCompact P)
    (hOt : P ⊆ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target)
    (hΘ : IsSmoothFormOn (cornerModel k) {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
      (Manifold.pullback _ _ (collarPoint B) R'))
    (hread : HasSquashedReading P r (chartReading s s'
      (Manifold.pullback (cornerModel k) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R')))
    (hr : 0 < r) :
    IsTameStable P (chartReading s s'
      (referencePrimitive δ (Manifold.pullback (cornerModel k) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
        (collarPoint B) R) (Manifold.pullback _ _ (collarPoint B) R'))) := by
  have hδ := hC.pos
  rw [referencePrimitive, chartReading_add]
  intro C ε hε
  obtain ⟨σ, hσ, hσδ, hσC, hb⟩ := exists_segmentIntegral_bound hδ hr hO hOt
    (continuousOn_chartReading hΘ)
    (fun v hv h hh ha hb' w₀ hw₀ ha₀ hb₀ u =>
      hC.chartReading_frozenWidth hv hh ha hb' hw₀ ha₀ hb₀ u)
    hread C hε
  refine ⟨σ, hσ, fun v hv w hw h hh h' hh' u u' hu hu' he => ?_⟩
  have hvt := hOt hv
  have hD : windowHeights C w ⊆ heightDomain δ := windowHeights_subset_heightDomain hw.1
    (hw.2.trans_lt hσδ) (((mul_le_mul_of_nonneg_right (le_abs_self C) hw.1.le).trans
      (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg C))).trans_lt hσC)
  have hd4 : |δ / 4| = δ / 4 := abs_of_pos (by linarith)
  have href : ∀ h ∈ windowHeights C w, ∀ u : Fin (q + 1) → CornerCoordinates k,
      chartReading s s' (Manifold.pullback (cornerModel k) (cornerModel k)
          (Prod.map id (referenceHeights δ))
          (Manifold.pullback (cornerModel k) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R))
          (v, h) u =
        chartReading s s' (Manifold.pullback (cornerModel k) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
          (collarPoint B) R) (v, (-(δ / 4), δ / 4, δ / 16)) (fun i => ((u i).1, 0)) := by
    intro h hh u
    have hhD := hD hh
    have hd : HasFDerivAt (referenceHeights δ) ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod
        ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) h :=
      (hasFDerivAt_const _ h).prodMk ((hasFDerivAt_const _ h).prodMk
        (hasFDerivAt_snd.comp h hasFDerivAt_snd))
    rw [chartReading_pullback_heights hvt hd.differentiableAt, hd.fderiv]
    have hlt := referenceHeights_mem hhD
    refine (hC.chartReading_frozenWidth hvt hlt.1 hlt.2 ?_ (w₀ := δ / 16)
      ⟨by linarith, by linarith⟩ ?_ ?_ _).trans ?_
    · show h.2.2 < |δ / 4|
      rw [hd4]
      linarith [hhD.2.2.2]
    · show δ / 16 < |-(δ / 4)|
      rw [abs_neg, hd4]
      linarith
    · show δ / 16 < |δ / 4|
      rw [hd4]
      linarith
    · rfl
  have hint : ∀ h ∈ windowHeights C w, ∀ u : Fin (q + 1) → CornerCoordinates k,
      chartReading s s' (stageIntegral
        (Manifold.pullback (cornerModel k) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R')
        (referenceSegment δ)) (v, h) u =
      ∫ τ in (0 : ℝ)..1, segmentIntegrand δ (chartReading s s'
        (Manifold.pullback (cornerModel k) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R'))
        v h u τ := fun h hh u =>
    chartReading_stageIntegral hvt hΘ (Eventually.of_forall fun y τ =>
      (contDiff_referenceSegment δ).contDiffAt) (fun τ => referenceSegment_mem (hD hh) τ) u
  have hf : (fun i => ((u' i).1, (0 : ℝ × ℝ × ℝ))) = fun i => ((u i).1, 0) :=
    funext fun i => by rw [he i]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, href h hh, href h' hh',
    hint h hh, hint h' hh', hf, add_sub_add_left_eq_sub]
  exact hb v hv w hw h hh h' hh' u u' hu hu' he

end QuantisationTheory.BVBFV.SeamRegularisation

end
