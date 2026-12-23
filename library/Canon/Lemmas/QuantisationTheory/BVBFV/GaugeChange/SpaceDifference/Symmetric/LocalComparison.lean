/-
The slice primitive near an interior pair against a primitive up to a smooth form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Symmetric.ChartPrimitive

/-!
# The slice primitive near an interior point of the diagonal

Where a form of degree one is smooth plus the derivative of a function smooth on the blown-up
pairs, its slice primitive is this function plus a smooth one: the directional part at `ρ = 0` is
exact, and the integral of the smooth form along the segment of the two points is smooth.

## Main definitions

* `QuantisationTheory.BVBFV.sliceReading`: a form in the coordinates of a slice.

## Main results

* `QuantisationTheory.BVBFV.contDiffOn_sliceReading`
* `QuantisationTheory.BVBFV.exists_smooth_chartPrimitive_sub`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BV

variable {n : ℕ}

/-- A form of degree one in the coordinates of a slice, as a linear form. -/
def sliceReading (F : NearbyPair n → NearbyPair n [⋀^Fin 1]→L[ℝ] ℝ) (c : SlicePoint n) :
    SlicePoint n →L[ℝ] ℝ :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm (F (sliceNearby c))).comp
    (fderiv ℝ sliceNearby c)

theorem sliceReading_apply (F : NearbyPair n → NearbyPair n [⋀^Fin 1]→L[ℝ] ℝ)
    (c d : SlicePoint n) :
    sliceReading F c d = F (sliceNearby c) fun _ => fderiv ℝ sliceNearby c d :=
  rfl

/-- The derivative of the pair in the separation and in the direction. -/
theorem fderiv_slicePair_apply (c : SlicePoint n) (a : ℝ) (d : Coord n) :
    fderiv ℝ slicePair c (0, a, d) = (0, (c.1 0 * a) • c.2.2 + (c.1 0 * c.2.1) • d) := by
  have h := (contDiff_slicePair.differentiable (by simp) c).hasFDerivAt.hasLineDerivAt
    (((0 : Coord n), a, d) : SlicePoint n)
  refine HasDerivAt.unique (f := fun s : ℝ => slicePair (c + s • ((0 : Coord n), a, d))) h ?_
  have h1 : HasDerivAt (fun s : ℝ => c.1 0 * (c.2.1 + s * a)) (c.1 0 * a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_add c.2.1).const_mul (c.1 0)
  have h2 : HasDerivAt (fun s : ℝ => c.2.2 + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add c.2.2
  have h3 := (hasDerivAt_const (0 : ℝ) c.1).prodMk ((h1.smul h2).const_add c.1)
  simpa [slicePair, add_comm] using h3

theorem uniqueDiffOn_sliceSet {B : Set (Coord n)} (hB : IsOpen B) (ε : ℝ) :
    UniqueDiffOn ℝ (sliceSet B ε) := by
  have hU : IsOpen {c : SlicePoint n | c.1 ∈ B ∧ c.2.2 ≠ 0 ∧ c.2.1 * ‖c.2.2‖ < ε} :=
    (hB.preimage continuous_fst).inter ((isOpen_ne_fun continuous_snd.snd continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun c : SlicePoint n => c.2.1 * ‖c.2.2‖)
        continuous_const))
  have he : sliceSet B ε = (univ ×ˢ (Ici (0 : ℝ) ×ˢ (univ : Set (Coord n)))) ∩
      {c : SlicePoint n | c.1 ∈ B ∧ c.2.2 ≠ 0 ∧ c.2.1 * ‖c.2.2‖ < ε} := by
    ext c
    simp only [sliceSet, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, mem_Ici, true_and,
      and_true]
    tauto
  rw [he]
  exact (uniqueDiffOn_univ.prod ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)).inter hU

/-- **The slice primitive of a derivative plus a form from the pairs.** -/
theorem slicePrimitive_eq {b : Coord n} {δ : ℝ} {L : SlicePoint n → SlicePoint n →L[ℝ] ℝ}
    {H : SlicePoint n → ℝ} {R : Coord n × Coord n → Coord n × Coord n →L[ℝ] ℝ} {u₀ v : Coord n}
    (hu : ‖u₀‖ = 1) (hv : ⟪v, u₀⟫_ℝ = 0) (hv0 : v ≠ 0)
    (hH : ContDiffOn ℝ ∞ H (sliceSet (ball b δ) δ))
    (hL : ContinuousOn L (sliceSet (ball b δ) δ))
    (hR : ContinuousOn (fun c => R (slicePair c)) (sliceSet (ball b δ) δ))
    (heq : ∀ c ∈ sliceSet (ball b δ) δ, 0 < c.2.1 → L c =
      fderivWithin ℝ H (sliceSet (ball b δ) δ) c + (R (slicePair c)).comp (fderiv ℝ slicePair c))
    {c : SlicePoint n} (hc : c ∈ sliceSet (ball b δ) δ) :
    slicePrimitive L u₀ v c = H c - H (c.1, 0, u₀) +
      ∫ t in (0 : ℝ)..1, R (c.1, c.1 + t • (c.1 0 * c.2.1) • c.2.2)
        (0, (c.1 0 * c.2.1) • c.2.2) := by
  set Ω := sliceSet (ball b δ) δ with hΩ
  have hu' : UniqueDiffOn ℝ Ω := uniqueDiffOn_sliceSet isOpen_ball δ
  have hδ : 0 < δ := dist_nonneg.trans_lt (mem_ball.1 hc.1)
  have hall : EqOn L (fun c => fderivWithin ℝ H Ω c +
      (R (slicePair c)).comp (fderiv ℝ slicePair c)) Ω := by
    refine EqOn.of_subset_closure (s := Ω ∩ {c | 0 < c.2.1}) (fun c h => heq c h.1 h.2) hL
      ((hH.continuousOn_fderivWithin hu' (by simp)).add (hR.clm_comp
        ((contDiff_slicePair.continuous_fderiv (by simp)).continuousOn))) inter_subset_left ?_
    intro c hc
    have hcont : Continuous fun a : ℝ => ((c.1, c.2.1 + a, c.2.2) : SlicePoint n) := by fun_prop
    refine mem_closure_of_tendsto ((hcont.tendsto' 0 c (by simp)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (((by fun_prop : Continuous fun a : ℝ => (c.2.1 + a) * ‖c.2.2‖).tendsto' 0 _
        (by simp)).eventually (eventually_lt_nhds hc.2.2.2))] with a ha hlt
    exact ⟨⟨hc.1, by have := hc.2.1; have : (0 : ℝ) < a := ha; simp only; linarith, hc.2.2.1,
      hlt⟩, show 0 < c.2.1 + a by have := hc.2.1; have : (0 : ℝ) < a := ha; linarith⟩
  have hHd : ∀ p ∈ Ω, HasFDerivWithinAt H (fderivWithin ℝ H Ω p) Ω p := fun p hp =>
    ((hH p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  obtain ⟨X, ρ, w⟩ := c
  obtain ⟨hX, hρ, hw, hsmall⟩ := hc
  have hdir : ∀ y : Coord n, y ≠ 0 → ((X, (0 : ℝ), y) : SlicePoint n) ∈ Ω := fun y hy =>
    ⟨hX, le_rfl, hy, by simpa using hδ⟩
  have hsphere : spherePrimitive L u₀ v (X, w) = H (X, 0, w) - H (X, 0, u₀) := by
    refine spherePrimitive_eq hu hv hv0 (H := fun y => H (X, 0, y)) (fun y hy d => ?_)
      (hL.comp (Continuous.continuousOn (by fun_prop)) hdir) hw
    have hline : HasDerivAt (fun s : ℝ => ((X, (0 : ℝ), y + s • d) : SlicePoint n)) (0, 0, d) 0 :=
      (hasDerivAt_const (0 : ℝ) X).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y))
    have hev : ∀ᶠ s : ℝ in 𝓝 0, y + s • d ≠ 0 :=
      ((by fun_prop : Continuous fun s : ℝ => y + s • d).tendsto' 0 y (by simp)).eventually
        (isOpen_ne.mem_nhds hy)
    have h := ((hHd _ (hdir y hy)).comp_hasDerivWithinAt_of_eq (x := (0 : ℝ))
      (s := {s | y + s • d ≠ 0}) hline.hasDerivWithinAt (fun s hs => hdir _ hs) (by simp))
      |>.hasDerivAt hev
    rw [hall (hdir y hy), _root_.add_apply, ContinuousLinearMap.comp_apply,
      fderiv_slicePair_apply]
    simpa [Function.comp_def, Prod.mk_zero_zero] using h
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ((X, t * ρ, w) : SlicePoint n) ∈ Ω := fun t ht =>
    ⟨hX, mul_nonneg ht.1 hρ, hw, lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hρ ht.2) (norm_nonneg w)) hsmall⟩
  have hγc : Continuous fun t : ℝ => ((X, t * ρ, w) : SlicePoint n) := by fun_prop
  set g : ℝ → ℝ := fun t => R (X, X + t • (X 0 * ρ) • w) (0, (X 0 * ρ) • w)
  have hg : ∀ t, g t = (R (slicePair (X, t * ρ, w))).comp
      (fderiv ℝ slicePair (X, t * ρ, w)) (0, ρ, 0) := fun t => by
    rw [ContinuousLinearMap.comp_apply, fderiv_slicePair_apply]
    simp [g, slicePair, smul_smul, mul_assoc, mul_comm, mul_left_comm]
  have hgc : ContinuousOn g (Icc 0 1) :=
    (((hR.comp hγc.continuousOn hseg).clm_comp ((contDiff_slicePair.continuous_fderiv
      (by simp)).comp hγc).continuousOn).clm_apply continuousOn_const).congr fun t _ => hg t
  have hfc : ContinuousOn (fun t => L (X, t * ρ, w) (0, ρ, 0)) (Icc 0 1) :=
    (hL.comp hγc.continuousOn hseg).clm_apply continuousOn_const
  have hftc : ∫ t in (0 : ℝ)..1, (L (X, t * ρ, w) (0, ρ, 0) - g t) =
      H (X, ρ, w) - H (X, 0, w) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun t => H (X, t * ρ, w)) (f' := fun t => L (X, t * ρ, w) (0, ρ, 0) - g t)
      (hH.continuousOn.comp hγc.continuousOn hseg) (fun t ht => ?_)
      ((hfc.sub hgc).intervalIntegrable_of_Icc zero_le_one)).trans (by simp)
    have hline : HasDerivAt (fun s : ℝ => ((X, s * ρ, w) : SlicePoint n)) (0, ρ, 0) t :=
      (hasDerivAt_const t X).prodMk ((by simpa using (hasDerivAt_id t).mul_const ρ :
        HasDerivAt (fun s : ℝ => s * ρ) ρ t).prodMk (hasDerivAt_const t w))
    have htI := Ioo_subset_Icc_self ht
    have h := ((hHd _ (hseg t htI)).comp_hasDerivWithinAt_of_eq (x := t) hline.hasDerivWithinAt
      hseg rfl).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [hg t, hall (hseg t htI), _root_.add_apply, add_sub_cancel_right]
    exact h
  rw [intervalIntegral.integral_sub (hfc.intervalIntegrable_of_Icc zero_le_one)
    (hgc.intervalIntegrable_of_Icc zero_le_one)] at hftc
  show spherePrimitive L u₀ v (X, w) + radialTerm L (X, ρ, w) = _
  rw [hsphere, radialTerm]
  simp only [g] at hftc
  linarith

variable {P : PolarisedManifold n} {x₀ : P.M}

/-- A slice point with both points in the chart gives coordinates of nearby pairs in the region. -/
theorem sliceNearby_mem_regionDomain {O : Set (P.M × P.M)} {c : SlicePoint n} (h0 : 0 ≤ c.1 0)
    (hρ : 0 ≤ c.2.1) (hw : c.2.2 ≠ 0) (hle : c.2.1 * ‖c.2.2‖ ≤ 1)
    (ht : slicePair c ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).target)
    (hO : (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm (slicePair c) ∈ O) :
    sliceNearby c ∈ regionDomain P O x₀ := by
  rw [← nearbyPairMap_sliceNearby] at ht hO
  rw [extChartAt_prod_symm_nearbyPairMap] at hO
  rw [extChartAt_prod] at ht
  refine ⟨⟨h0, hρ, hw, ?_, ?_, Or.inl ?_, ht.1, ht.2⟩, hO⟩
  · simp [sliceNearby]
  · have h1 : -(c.2.1 * ‖c.2.2‖) ≤ c.2.1 * c.2.2 0 := by
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hρ
      have h := PiLp.norm_apply_le c.2.2 0
      rw [Real.norm_eq_abs] at h
      linarith [neg_abs_le (c.2.2 0)]
    simp [sliceNearby]
    linarith
  · simp [sliceNearby]

/-- **The reading of a form on blown-up pairs is smooth up to `ρ = 0` and to the boundary.** -/
theorem contDiffOn_sliceReading {r r₁ ε : ℝ} (hε1 : ε ≤ 1)
    (htarget : ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r₁ ∩ range (𝓡∂ (n + 1)) ⊆
      (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hfit : r + (‖extChartAt (𝓡∂ (n + 1)) x₀ x₀‖ + r) * ε ≤ r₁)
    {F : NearbyPair n → NearbyPair n [⋀^Fin 1]→L[ℝ] ℝ}
    (hF : ContDiffOn ℝ ∞ F (regionDomain P univ x₀)) :
    ContDiffOn ℝ ∞ (sliceReading F) (sliceSet (boxBase P x₀ r) ε) := by
  suffices hmaps : MapsTo sliceNearby (sliceSet (boxBase P x₀ r) ε) (regionDomain P univ x₀) by
    have h1 : ContDiffOn ℝ ∞ (fun c => F (sliceNearby c)) (sliceSet (boxBase P x₀ r) ε) :=
      hF.comp contDiff_sliceNearby.contDiffOn hmaps
    have h2 : ContDiffOn ℝ ∞ (fun c => fderiv ℝ (sliceNearby (n := n)) c)
        (sliceSet (boxBase P x₀ r) ε) :=
      (contDiff_sliceNearby.fderiv_right (by simp)).contDiffOn
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := NearbyPair n) (F := ℝ)
      (0 : Fin 1)).symm.contDiff.comp_contDiffOn h1).clm_comp h2
  rintro ⟨X, ρ, w⟩ ⟨hX, hρ, hw, hsmall⟩
  have h0 : 0 ≤ X 0 := boxBase_nonneg hX
  refine sliceNearby_mem_regionDomain h0 hρ hw (hsmall.le.trans hε1) ?_ (mem_univ _)
  set q := extChartAt (𝓡∂ (n + 1)) x₀ x₀
  have hXq : ‖X - q‖ < r := mem_ball_iff_norm.1 hX.1
  have hd : ‖(X 0 * ρ) • w‖ ≤ (‖q‖ + r) * ε := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg h0 hρ), mul_assoc]
    refine mul_le_mul ?_ hsmall.le (mul_nonneg hρ (norm_nonneg _)) (by
      linarith [norm_nonneg q, norm_nonneg (X - q)])
    have h := PiLp.norm_apply_le X 0
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self (X 0), norm_le_norm_add_norm_sub q X, norm_sub_rev q X]
  rw [extChartAt_prod]
  refine ⟨htarget ⟨mem_ball_iff_norm.2 ?_, hX.2⟩, htarget ⟨mem_ball_iff_norm.2 ?_, ?_⟩⟩
  · show ‖X - q‖ < r₁
    linarith [norm_nonneg ((X 0 * ρ) • w)]
  · show ‖X + (X 0 * ρ) • w - q‖ < r₁
    rw [add_sub_right_comm]
    linarith [norm_add_le (X - q) ((X 0 * ρ) • w)]
  · rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (X + (X 0 * ρ) • w) 0
    have h := PiLp.norm_apply_le w 0
    rw [Real.norm_eq_abs] at h
    have h1 : ρ * (-w 0) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left
      (by linarith [neg_abs_le (w 0)]) hρ) (hsmall.le.trans hε1)
    simp
    nlinarith

/-- **Near an interior pair the slice primitive is a primitive up to a smooth function.** -/
theorem exists_smooth_chartPrimitive_sub {r ε : ℝ} (hε : 0 < ε) {u₀ v : Coord n}
    (hu : ‖u₀‖ = 1) (hv : ⟪v, u₀⟫_ℝ = 0) (hv0 : v ≠ 0) {y : P.M} (hy : y ∈ chartBox P x₀ r)
    (hint : (𝓡∂ (n + 1)).IsInteriorPoint y) {O : Set (P.M × P.M)} (hO : IsOpen O)
    (hyO : (y, y) ∈ O) {δ σ : P.PairForm 1} {β : P.PairForm 0}
    (hσ : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O σ)
    (hβ : IsSmoothOnTwoPointsIn P O β)
    (hδ : ∀ p ∈ O, p.1 ≠ p.2 →
      δ p = σ p + Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) β p)
    {F : NearbyPair n → NearbyPair n [⋀^Fin 1]→L[ℝ] ℝ}
    (hF : ContDiffOn ℝ ∞ F (regionDomain P univ x₀))
    (hFe : ∀ c ∈ regionDomain P univ x₀, 0 < c.2.1 → 0 < c.2.2.2.1 →
      F c = nearbyReading P x₀ δ c) :
    ∃ O', IsOpen O' ∧ (y, y) ∈ O' ∧ ∃ s : P.PairForm 0,
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O' s ∧
      ∀ p ∈ O', p.1 ≠ p.2 → chartPrimitive ε (sliceReading F) u₀ v P x₀ p = β p + s p := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)) with hII
  set Φ := extChartAt II (x₀, x₀) with hΦ
  set φ := extChartAt (𝓡∂ (n + 1)) x₀ with hφ
  have hΦe : Φ = φ.prod φ := by rw [hΦ, extChartAt_prod]
  set b := φ y with hb
  have hyΦ : (y, y) ∈ Φ.source := by rw [hΦe]; exact ⟨hy.1, hy.1⟩
  have hΦy : Φ (y, y) = (b, b) := by rw [hΦe]; rfl
  have hb0 : 0 < b 0 := by
    have h := extChartAt_target_subset_range x₀ (φ.map_source hy.1)
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    refine lt_of_le_of_ne h fun h0 => ?_
    exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint y).1 hint
      ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hy.1).2 h0.symm)
  -- a ball in the chart over `O`
  have hnhds : ∀ᶠ z in 𝓝 (b, b), z ∈ Φ.target ∧ Φ.symm z ∈ O ∧ 0 < z.1 0 ∧
      range II ∈ 𝓝 z := by
    have hpos : IsOpen {z : Coord n × Coord n | 0 < z.1 0 ∧ 0 < z.2 0} :=
      (isOpen_lt continuous_const (contDiff_apply_zero.continuous.comp continuous_fst)).inter
        (isOpen_lt continuous_const (contDiff_apply_zero.continuous.comp continuous_snd))
    have hsub : ∀ z ∈ {z : Coord n × Coord n | 0 < z.1 0 ∧ 0 < z.2 0}, range II ∈ 𝓝 z := by
      intro z hz
      refine mem_of_superset (hpos.mem_nhds hz) fun w hw => ?_
      rw [hII, ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
      exact ⟨hw.1.le, hw.2.le⟩
    have hn : 𝓝[range II] (b, b) = 𝓝 (b, b) :=
      nhdsWithin_eq_nhds.2 (hsub _ ⟨hb0, hb0⟩)
    have ht : Φ.target ∈ 𝓝 (b, b) := by
      rw [← hn, ← hΦy]
      exact extChartAt_target_mem_nhdsWithin' hyΦ
    have hs : ∀ᶠ z in 𝓝 (b, b), Φ.symm z ∈ O := by
      rw [← hΦy]
      exact (continuousAt_extChartAt_symm' hyΦ).eventually
        (hO.mem_nhds (by rw [Φ.left_inv hyΦ]; exact hyO))
    filter_upwards [ht, hs, hpos.mem_nhds ⟨hb0, hb0⟩] with z h1 h2 h3
    exact ⟨h1, h2, h3.1, hsub z h3⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnhds
  set d := min (min (ε / 4) 1) (η / (2 * (‖b‖ + 2)))
  have hd : 0 < d := lt_min (lt_min (by linarith) one_pos) (by positivity)
  have hdη : d * (2 * (‖b‖ + 2)) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hd1 : d ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  set Ω := sliceSet (ball b d) d
  have hmap : ∀ c ∈ Ω, slicePair c ∈ ball ((b, b) : Coord n × Coord n) η ∧ 0 < c.1 0 := by
    rintro ⟨X, ρ, w⟩ ⟨hX, hρ, hw, hsmall⟩
    have hXb : ‖X - b‖ < d := mem_ball_iff_norm.1 hX
    have hin1 : ‖X - b‖ < η := by nlinarith [norm_nonneg b]
    have hpos : 0 < X 0 :=
      (hball (X, b) (mem_ball_iff_norm.2 (by simpa [Prod.norm_def, hη] using hin1))).2.2.1
    refine ⟨mem_ball_iff_norm.2 ?_, hpos⟩
    have hX0 : X 0 ≤ ‖b‖ + 1 := by
      have h := PiLp.norm_apply_le X 0
      rw [Real.norm_eq_abs] at h
      linarith [le_abs_self (X 0), norm_le_norm_add_norm_sub b X, norm_sub_rev b X]
    have h2 : ‖(X 0 * ρ) • w‖ ≤ (‖b‖ + 1) * d := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hpos.le hρ), mul_assoc]
      exact mul_le_mul hX0 hsmall.le (mul_nonneg hρ (norm_nonneg _)) (by positivity)
    simp only [slicePair, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff]
    refine ⟨hin1, ?_⟩
    rw [add_sub_right_comm]
    nlinarith [norm_add_le (X - b) ((X 0 * ρ) • w), norm_nonneg b]
  have hdom : ∀ c ∈ Ω, sliceNearby c ∈ regionDomain P O x₀ := fun c hc => by
    obtain ⟨h1, h2⟩ := hmap c hc
    exact sliceNearby_mem_regionDomain h2.le hc.2.1 hc.2.2.1 (hc.2.2.2.le.trans hd1)
      (hball _ h1).1 (hball _ h1).2.1
  have hdom' : ∀ c ∈ Ω, sliceNearby c ∈ regionDomain P univ x₀ := fun c hc =>
    ⟨(hdom c hc).1, mem_univ _⟩
  obtain ⟨Fβ, hFβ, hFβe⟩ := hβ.2 x₀
  set u : Fin 0 → Coord n × Coord n := 0
  set βc : Coord n × Coord n → ℝ := fun z => Manifold.formInChartB II (x₀, x₀) β z u
  set σc : Coord n × Coord n → Coord n × Coord n →L[ℝ] ℝ := fun z =>
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm
      (Manifold.formInChartB II (x₀, x₀) σ z)
  set H : SlicePoint n → ℝ := fun c => Fβ (sliceNearby c) 0
  have hσc : ContDiffOn ℝ ∞ σc (ball (b, b) η) := by
    intro z hz
    obtain ⟨h1, h2, -, h4⟩ := hball z hz
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm.contDiff.contDiffAt.comp
      z ((Manifold.contDiffWithinAt_formInChart (x₀, x₀) h1 (hσ _ h2)).contDiffAt h4)
      ).contDiffWithinAt
  have hH : ContDiffOn ℝ ∞ H Ω :=
    ((ContinuousAlternatingMap.apply ℝ (NearbyPair n) ℝ
      (0 : Fin 0 → NearbyPair n)).contDiff.comp_contDiffOn
        (hFβ.comp contDiff_sliceNearby.contDiffOn hdom))
  have hLc : ContinuousOn (sliceReading F) Ω :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm.continuous.comp_continuousOn
      (hF.continuousOn.comp contDiff_sliceNearby.continuous.continuousOn hdom')).clm_comp
        (contDiff_sliceNearby.continuous_fderiv (by simp)).continuousOn
  have hHβ : ∀ c ∈ Ω, 0 < c.2.1 → H c = βc (slicePair c) := fun c hc hρ => by
    show Fβ (sliceNearby c) 0 = _
    rw [hFβe _ (hdom c hc) (hmap c hc).2 hρ, nearbyReading,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, nearbyPairMap_sliceNearby]
    exact congrArg _ (Subsingleton.elim _ _)
  have heq : ∀ c ∈ Ω, 0 < c.2.1 → sliceReading F c =
      fderivWithin ℝ H Ω c + (σc (slicePair c)).comp (fderiv ℝ slicePair c) := by
    intro c hc hρ
    obtain ⟨hcb, hc0⟩ := hmap c hc
    obtain ⟨hzt, hzO, -, hznhds⟩ := hball _ hcb
    have hmemO : Φ.symm (slicePair c) ∈ O ∩ {z | z.1 ≠ z.2} := by
      refine ⟨hzO, ?_⟩
      rw [← nearbyPairMap_sliceNearby, hΦ, extChartAt_prod_symm_nearbyPairMap]
      exact nearbyPoints_fst_ne_snd (hdom c hc).1 hc0 hρ
    have hβd : DifferentiableAt ℝ (Manifold.formInChartB II (x₀, x₀) β) (slicePair c) :=
      ((Manifold.contDiffWithinAt_formInChart (x₀, x₀) hzt (hβ.1 _ hmemO)).contDiffAt
        hznhds).differentiableAt (by simp)
    have hβc : DifferentiableAt ℝ βc (slicePair c) :=
      ((ContinuousAlternatingMap.apply ℝ (Coord n × Coord n) ℝ u).differentiableAt).comp _ hβd
    have hev : H =ᶠ[𝓝[Ω] c] βc ∘ slicePair := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        ((isOpen_lt continuous_const continuous_snd.fst).mem_nhds (x := c) hρ)] with p hp hp'
      exact hHβ p hp hp'
    have hs := contDiff_slicePair.differentiable (by simp) c
    rw [hev.fderivWithin_eq (hHβ c hc hρ), (hβc.comp c hs).fderivWithin
      ((uniqueDiffOn_sliceSet isOpen_ball d) c hc)]
    refine ContinuousLinearMap.ext fun q => ?_
    rw [sliceReading_apply, hFe _ (hdom' c hc) hc0 hρ, nearbyReading,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_comp c hβc hs,
      _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hq : fderiv ℝ nearbyPairMap (sliceNearby c) (fderiv ℝ sliceNearby c q) =
        fderiv ℝ slicePair c q := by
      rw [← show nearbyPairMap ∘ sliceNearby = slicePair from funext nearbyPairMap_sliceNearby,
        fderiv_comp c (contDiff_nearbyPairMap.differentiable (by simp) _)
          (contDiff_sliceNearby.differentiable (by simp) c)]
      rfl
    rw [nearbyPairMap_sliceNearby]
    simp only [Function.comp_def, hq]
    generalize fderiv ℝ slicePair c q = a
    have hval : Manifold.formInChartB II (x₀, x₀) δ (slicePair c) (fun _ => a) =
        Manifold.formInChartB II (x₀, x₀) σ (slicePair c) (fun _ => a) +
          Manifold.formInChartB II (x₀, x₀) (Manifold.extDeriv II β) (slicePair c) fun _ => a := by
      rw [Manifold.formInChart_apply, Manifold.formInChart_apply, Manifold.formInChart_apply,
        hδ _ hmemO.1 hmemO.2]
      rfl
    rw [hval, Manifold.formInChart_extDeriv_of_differentiableWithinAt (x₀, x₀) hzt
        ((hβ.1 _ hmemO).differentiableWithinAt (by simp)),
      show extDerivWithin (Manifold.formInChartB II (x₀, x₀) β) (range II) (slicePair c) =
          extDeriv (Manifold.formInChartB II (x₀, x₀) β) (slicePair c) by
        rw [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds hznhds],
      show Manifold.formInChartB II (x₀, x₀) β = fun z => ContinuousAlternatingMap.constOfIsEmpty
          ℝ (Coord n × Coord n) (Fin 0) (βc z) from
        funext fun z => ContinuousAlternatingMap.ext fun w => congrArg _ (Subsingleton.elim w u),
      extDeriv_constOfIsEmpty, add_comm]
    rfl
  -- the smooth correction
  set g : Coord n × Coord n → ℝ := fun z =>
    (∫ t in (0 : ℝ)..1, σc (z.1, z.1 + t • (z.2 - z.1)) (0, z.2 - z.1)) - H (z.1, 0, u₀)
  set U : Set (Coord n × Coord n) := ball (b, b) η ∩
    {z | z.1 ∈ ball b d ∧ ‖z.2 - z.1‖ < d * z.1 0}
  have hU : IsOpen U := isOpen_ball.inter ((isOpen_ball.preimage continuous_fst).inter
    (isOpen_lt (continuous_snd.sub continuous_fst).norm
      (continuous_const.mul (contDiff_apply_zero.continuous.comp continuous_fst))))
  have hu0 : u₀ ≠ 0 := fun h => by simp [h] at hu
  have hg : ∀ z ∈ U, ContDiffWithinAt ℝ ∞ g (range II) z := by
    intro z hz
    have hsegS : ∀ q ∈ ball ((b, b) : Coord n × Coord n) η ×ˢ Icc (0 : ℝ) 1,
        (q.1.1, q.1.1 + q.2 • (q.1.2 - q.1.1)) ∈ ball ((b, b) : Coord n × Coord n) η := by
      rintro ⟨⟨X, Y⟩, t⟩ ⟨hq, ht⟩
      rw [← ball_prod_same] at hq ⊢
      exact ⟨hq.1, (convex_ball b η).add_smul_sub_mem hq.1 hq.2 ht⟩
    have h1 := ConvexPrimitive.contDiffOn_parametric_integral (S := ball (b, b) η)
      (convex_ball _ _) isOpen_ball.uniqueDiffOn
      (f := fun q => σc (q.1.1, q.1.1 + q.2 • (q.1.2 - q.1.1)) (0, q.1.2 - q.1.1))
      ((hσc.comp (ContDiff.contDiffOn (by fun_prop)) hsegS).clm_apply
        (ContDiff.contDiffOn (by fun_prop)))
    have h2 : ContDiffOn ℝ ∞ (fun z : Coord n × Coord n => H (z.1, 0, u₀)) U :=
      hH.comp (ContDiff.contDiffOn (by fun_prop)) fun p hp =>
        ⟨hp.2.1, le_rfl, hu0, by simpa using hd⟩
    exact ((h1.contDiffAt (isOpen_ball.mem_nhds hz.1)).sub
      (h2.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hkey : ∀ z ∈ U, z.1 ≠ z.2 →
      chartValue ε (sliceReading F) u₀ v z = βc z + g z := by
    rintro ⟨X, Y⟩ ⟨hzb, hX, hYX⟩ hne
    have h0 : 0 < X 0 := (hball _ hzb).2.2.1
    have hs : 0 < ‖Y - X‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have hdiff : (X 0 * (‖Y - X‖ / X 0)) • NormedSpace.normalize (Y - X) = Y - X := by
      rw [mul_div_cancel₀ _ h0.ne', NormedSpace.norm_smul_normalize]
    have hc : pairSlice (X, Y) ∈ Ω := ⟨hX, div_nonneg hs.le h0.le,
      fun h0' => norm_pos_iff.1 hs ((NormedSpace.normalize_eq_zero_iff _).1 h0'), by
        show ‖Y - X‖ / X 0 * ‖NormedSpace.normalize (Y - X)‖ < d
        rw [NormedSpace.norm_normalize (norm_pos_iff.1 hs), mul_one, div_lt_iff₀ h0]
        exact hYX⟩
    have hpair : slicePair (pairSlice (X, Y)) = (X, Y) := by
      simp only [slicePair, pairSlice, hdiff, add_sub_cancel]
    rw [chartValue, if_pos h0, separationCutoff_eq_one hε, one_mul,
      slicePrimitive_eq hu hv hv0 hH hLc (hσc.continuousOn.comp
        contDiff_slicePair.continuous.continuousOn fun p hp => (hmap p hp).1) heq hc,
      hHβ _ hc (div_pos hs h0), hpair]
    · simp only [g, pairSlice, hdiff]
      ring
    · show ‖Y - X‖ / X 0 ≤ ε / 4
      rw [div_le_iff₀ h0]
      have : d ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
      nlinarith [hYX]
  have hbU : (b, b) ∈ U := ⟨mem_ball_self hη, mem_ball_self hd, by
    simpa using mul_pos hd hb0⟩
  refine ⟨Φ.source ∩ Φ ⁻¹' U, isOpen_extChartAt_preimage' (x₀, x₀) hU,
    ⟨hyΦ, show Φ (y, y) ∈ U by rw [hΦy]; exact hbU⟩,
    Manifold.LocalCohomology.chartForm II (x₀, x₀) (fun z =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord n × Coord n) (Fin 0) (g z)),
    fun p hp => Manifold.LocalCohomology.contDiffWithinAt_chartForm hp.1
      (contDiffWithinAt_constForm (hg _ hp.2)), fun p hp hne => ?_⟩
  refine ContinuousAlternatingMap.ext fun w => ?_
  show chartValue ε (sliceReading F) u₀ v (Φ p) = β p w + g (Φ p)
  have hne' : (Φ p).1 ≠ (Φ p).2 := by
    have hps := hp.1
    rw [hΦe] at hps ⊢
    exact fun h => hne (φ.injOn hps.1 hps.2 h)
  rw [hkey _ hp.2 hne', ← Manifold.LocalCohomology.chartForm_formInChartB (I := II) (x₀, x₀) β hp.1]
  exact congrArg (· + g (Φ p)) (congrArg (Manifold.formInChartB II (x₀, x₀) β (Φ p))
    (Subsingleton.elim _ _))

end QuantisationTheory.BVBFV

end
