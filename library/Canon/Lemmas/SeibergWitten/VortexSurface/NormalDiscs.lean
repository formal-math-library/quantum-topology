/-
Integrals over the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscDensity

/-!
# Integrals over normal discs

Let `σ` be a coordinate on the normal discs of a holomorphic curve. The integrals of functions that
are constant on the discs are comparable to those over the discs of radius `ρ⁻¹`, up to `ρ ^ 2`,
with constants for the whole curve.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.mem_regularSet`: the points of the curve are regular.
* `SeibergWitten.VortexSurface.exists_integral_spread_le`: the integrals.
* `SeibergWitten.VortexSurface.IsRetraction.mono`: smaller tubes.
* `SeibergWitten.VortexSurface.IsRetraction.exists_coordinate`: on a smaller tube the section is a
  coordinate.
-/

open AngularForm Filter Manifold MeasureTheory Module MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The normal vector is the adjoint of the derivative. -/
theorem inner_normalVector (p : ℝ × Y) (w h : ℍ[ℝ]) :
    ⟪normalVector e σ p.1 p.2 w, h⟫ = ⟪w, derivMap e σ p h⟫ := by
  rw [derivMap_apply, pathDeriv_eq_sum, normalVector, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm w, mul_comm]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Points where the normal vectors are independent are regular. -/
theorem mem_regularSet_of_normalVector {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {p : ℝ × Y} (h : ∀ w : ℍ[ℝ], imQ v * w = w * imQ n → normalVector e σ p.1 p.2 w = 0 → w = 0) :
    p ∈ regularSet e σ := by
  have h1 : Disjoint (lineSpace v n)
      (LinearMap.range (derivMap e σ p : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]))ᗮ := by
    refine Submodule.disjoint_def.2 fun w hw hw' => h w hw (ext_inner_right ℝ fun h => ?_)
    rw [inner_normalVector, inner_zero_left, real_inner_comm]
    exact hw' _ ⟨h, rfl⟩
  have h2 := Submodule.finrank_add_finrank_le_of_disjoint h1
  rw [finrank_lineSpace hv hn] at h2
  have h3 := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.range (derivMap e σ p : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]))
  have h4 : 2 ≤ finrank ℝ (LinearMap.range (derivMap e σ p : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) := by omega
  show ((2 : ℕ) : Cardinal) ≤ Module.rank ℝ (LinearMap.range (derivMap e σ p : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]))
  rw [← finrank_eq_rank]
  exact_mod_cast h4

/-- The points of the curve are regular. -/
theorem IsNormalSection.mem_regularSet (hσ : IsNormalSection he u v Ω σ P B)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    {p : ℝ × Y} (hp : p ∈ Ω) (h0 : σ p.1 p.2 = 0) : p ∈ regularSet e σ := by
  obtain ⟨C, hC⟩ := hσ.exists_normalVector_le
  refine mem_regularSet_of_normalVector (hv1 p.1 p.2) (hn1 p.2) fun w hw h1 => ?_
  have h2 := hC p.1 p.2 hp w hw
  rw [h0, norm_zero, h1] at h2
  simpa using h2

/-- The values of a density. -/
theorem integral_withDensity_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : X → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (F : X → ℝ) :
    ∫ x, F x ∂(μ.withDensity fun x => ENNReal.ofReal (W x)) = ∫ x, W x * F x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hW.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hW0 x), smul_eq_mul]

theorem measureReal_withDensity_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : X → ℝ}
    (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {S : Set X} (hS : MeasurableSet S) :
    (μ.withDensity fun x => ENNReal.ofReal (W x)).real S = ∫ x in S, W x ∂μ := by
  rw [← integral_indicator_one hS, integral_withDensity_ofReal hW hW0, ← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ S <;> simp [hx]

section Main

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hn1 hv1 hσ in
omit [MeasurableSpace Y] [BorelSpace Y] in
/-- A function on the curve has the same values as one that is supported at regular points. -/
theorem exists_tsupport_subset_regularSet {f : ℝ × Y → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hf0 : ∀ p, 0 ≤ f p)
    (hfΩ : closure ({p | σ p.1 p.2 = 0} ∩ Function.support f) ⊆ Ω) :
    ∃ g : ℝ × Y → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ p, 0 ≤ g p) ∧
      tsupport g ⊆ regularSet e σ ∧ ∀ p : ℝ × Y, σ p.1 p.2 = 0 → g p = f p := by
  have hZ : IsClosed {p : ℝ × Y | σ p.1 p.2 = 0} :=
    isClosed_eq hσ.contMDiff.continuous continuous_const
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (hfc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right))
    (isOpen_regularSet (he := he) hσ.contMDiff) fun p hp => hσ.mem_regularSet hn1 hv1 (hfΩ hp)
      (closure_minimal inter_subset_left hZ hp)
  refine ⟨fun p => θ p * f p, θ.continuous.mul hf, hfc.mul_left,
    fun p => mul_nonneg (h4 p).1 (hf0 p),
    (closure_mono fun p hp => left_ne_zero_of_mul hp).trans h3, fun p hp => ?_⟩
  show θ p * f p = f p
  by_cases hfp : f p = 0
  · rw [hfp, mul_zero]
  · rw [h1 (subset_closure ⟨hp, hfp⟩), Pi.one_apply, one_mul]

include hn hn1 hv hv1 hσ hd hc

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Products of a function of the distance and a function of the centre. -/
theorem continuous_disc {g : ℝ × Y → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgr : tsupport g ⊆ regularSet e σ) {w : ℝ → ℝ} (hw : Continuous w) {r : ℝ} (hr : r < d)
    (hwr : ∀ x, r ≤ x → w x = 0) : Continuous (fun p : ℝ × Y => w ‖σ p.1 p.2‖ * g (foot p)) ∧
      HasCompactSupport (fun p : ℝ × Y => w ‖σ p.1 p.2‖ * g (foot p)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} :=
    isOpen_lt hσ.contMDiff.continuous.norm continuous_const
  have hS := isCompact_disc hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hgc hgr hr
  have h0 (p : ℝ × Y) (hp : p ∉ {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ r ∧ foot p ∈ tsupport g}) :
      w ‖σ p.1 p.2‖ * g (foot p) = 0 := by
    rcases not_and_or.1 hp with hp | hp
    · rw [hwr _ (le_of_lt (not_le.1 hp)), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  refine ⟨continuous_of_continuousOn_of_compl hU hS (fun p hp => lt_of_le_of_lt hp.1 hr) ?_ h0,
    HasCompactSupport.intro hS h0⟩
  exact (hw.comp hσ.contMDiff.continuous.norm).continuousOn.mul
    (hg.comp_continuousOn hd.contMDiffOn.continuousOn)

include hvl

/-- **Integrals over the normal discs** of radius `ρ⁻¹`. -/
theorem exists_integral_spread_le {c : ℝ} (hc0 : 0 < c) : ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
    ∀ f : ℝ → Y → ℝ, Continuous (fun p : ℝ × Y => f p.1 p.2) →
    HasCompactSupport (fun p : ℝ × Y => f p.1 p.2) → (∀ t y, 0 ≤ f t y) →
    tsupport (fun p : ℝ × Y => spread σ d foot f p.1 p.2) ⊆ Ω →
    ∫ p : ℝ × Y, Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) * spread σ d foot f p.1 p.2
        ∂(volume.prod (frameVolume e)) ≤
      C / ρ ^ 2 * ∫ p : ℝ × Y, spread σ d foot f p.1 p.2 ∂(volume.prod (frameVolume e)) ∧
    ∫ p : ℝ × Y, spread σ d foot f p.1 p.2 ∂(volume.prod (frameVolume e)) ≤
      C * ρ ^ 2 * ∫ p in {p : ℝ × Y | ρ * ‖σ p.1 p.2‖ ≤ 1}, spread σ d foot f p.1 p.2
        ∂(volume.prod (frameVolume e)) := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  obtain ⟨D, hD0, hD⟩ := exists_abs_discDivergence_le hσ.contMDiff
    (fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).1)
    hσ.imQ_mul hn hn1 hv hvl hv1 hd hc
  have hd0 := hd.pos
  have hδ {b : ℝ} (hb : b < d ^ 2) (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ ^ 2 < b) :
      |(foot ⁻¹' regularSet e σ).piecewise (discDivergence he u v σ R) (fun _ => 2) p - 2| ≤
        D * ‖σ p.1 p.2‖ := by
    by_cases hfp : p ∈ foot ⁻¹' regularSet e σ
    · rw [piecewise_eq_of_mem _ _ _ hfp]
      exact hD p (lt_of_pow_lt_pow_left₀ 2 hd0.le (hp.trans hb)) hfp
    · rw [piecewise_eq_of_notMem _ _ _ hfp, sub_self, abs_zero]
      positivity
  have hm : Measurable fun p : ℝ × Y => ‖σ p.1 p.2‖ := hσ.contMDiff.continuous.norm.measurable
  have hb1 : (d / 3) ^ 2 < d ^ 2 := by nlinarith
  have hb2 : (5 * d / 6) ^ 2 < d ^ 2 := by nlinarith
  obtain ⟨K, hK0, hK⟩ := IsDiscMeasure.exists_integral_exp_le (b := (d / 3) ^ 2) hD0 (by positivity)
    hc0 hm (fun p => norm_nonneg _) (hδ hb1)
  obtain ⟨K', hK0', hK'⟩ := IsDiscMeasure.exists_measureReal_le (b := (5 * d / 6) ^ 2)
    (a := (2 * d / 3) ^ 2) hD0 (by positivity) (by nlinarith) hm (fun p => norm_nonneg _) (hδ hb2)
  refine ⟨max K K', max 1 (3 / d), fun ρ hρ f hf hfc hf0 hfΩ => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρd : 3 / d ≤ ρ := (le_max_right _ _).trans hρ
  obtain ⟨g, hg, hgc, hg0, hgr, hgf⟩ := exists_tsupport_subset_regularSet hn1 hv1 hσ hf hfc
    (fun p => hf0 p.1 p.2) ((closure_mono fun p hp => by
      show spread σ d foot f p.1 p.2 ≠ 0
      rw [spread, show foot (p.1, p.2) = p from hd.eq_self p hp.1, tubeCutoff,
        show σ p.1 p.2 = 0 from hp.1, norm_zero, mul_zero, zero_div, sub_zero,
        Real.smoothTransition.one_of_one_le one_le_two, one_smul]
      exact hp.2).trans hfΩ)
  let w₁ : ℝ → ℝ := fun r => Real.smoothTransition (2 - 3 * r / d)
  let w₂ : ℝ → ℝ := fun r => Real.smoothTransition (11 - 12 * r / d)
  have hw1 : Continuous w₁ := Real.smoothTransition.continuous.comp (by fun_prop)
  have hw2 : Continuous w₂ := Real.smoothTransition.continuous.comp (by fun_prop)
  have hw10 (r : ℝ) (hr : 2 * d / 3 ≤ r) : w₁ r = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((le_div_iff₀ hd0).2 ?_))
    linarith
  have hw20 (r : ℝ) (hr : 11 * d / 12 ≤ r) : w₂ r = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((le_div_iff₀ hd0).2 ?_))
    linarith
  have hw11 (r : ℝ) (hr : r ≤ d / 3) : w₁ r = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 3 * r / d ≤ 1 := (div_le_iff₀ hd0).2 (by linarith)
    linarith
  have hw21 (r : ℝ) (hr : r ≤ 5 * d / 6) : w₂ r = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 12 * r / d ≤ 10 := (div_le_iff₀ hd0).2 (by linarith)
    linarith
  have hs : (fun p : ℝ × Y => spread σ d foot f p.1 p.2) =
      fun p => w₁ ‖σ p.1 p.2‖ * g (foot p) := by
    funext p
    show w₁ ‖σ p.1 p.2‖ • f (foot p).1 (foot p).2 = w₁ ‖σ p.1 p.2‖ * g (foot p)
    by_cases hp : ‖σ p.1 p.2‖ < d
    · rw [hgf _ (hd.eq_zero p hp), smul_eq_mul]
    · rw [hw10 _ (by linarith [not_lt.1 hp]), zero_smul, zero_mul]
  obtain ⟨h1, h2⟩ := continuous_disc hn hn1 hv hv1 hσ hd hc hg hgc hgr hw1 (r := 2 * d / 3)
    (by linarith) hw10
  obtain ⟨h3, h4⟩ := continuous_disc hn hn1 hv hv1 hσ hd hc hg hgc hgr hw2 (r := 11 * d / 12)
    (by linarith) hw20
  have h10 (p : ℝ × Y) : 0 ≤ w₁ ‖σ p.1 p.2‖ * g (foot p) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (hg0 _)
  have h20 (p : ℝ × Y) : 0 ≤ w₂ ‖σ p.1 p.2‖ * g (foot p) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (hg0 _)
  have i1 := h1.integrable_of_hasCompactSupport h2 (μ := volume.prod (frameVolume e))
  have i2 := h3.integrable_of_hasCompactSupport h4 (μ := volume.prod (frameVolume e))
  have d1 := isDiscMeasure_withDensity (W := fun p : ℝ × Y => w₁ ‖σ p.1 p.2‖ * g (foot p))
    hσ.contMDiff
    hσ.imQ_mul hn1 hv1 hd hn hv hC0 hC hg hgc hgr hb1 h1.measurable h10 fun p hp => by
      rw [hw11 _ (le_of_sq_le_sq hp (by positivity)), one_mul]
  have d2 := isDiscMeasure_withDensity (W := fun p : ℝ × Y => w₂ ‖σ p.1 p.2‖ * g (foot p))
    hσ.contMDiff
    hσ.imQ_mul hn1 hv1 hd hn hv hC0 hC hg hgc hgr hb2 h3.measurable h20 fun p hp => by
      rw [hw21 _ (le_of_sq_le_sq hp (by positivity)), one_mul]
  have f1 := isFiniteMeasure_withDensity_ofReal i1.2
  have f2 := isFiniteMeasure_withDensity_ofReal i2.2
  have k1 := hK ρ hρ1 _ f1 d1
  have k2 := hK' ρ hρ1 _ f2 d2
  have m1 : MeasurableSet {p : ℝ × Y | ‖σ p.1 p.2‖ ^ 2 ≤ (2 * d / 3) ^ 2} :=
    measurableSet_le (hm.pow_const 2) measurable_const
  have m2 : MeasurableSet {p : ℝ × Y | ρ * ‖σ p.1 p.2‖ ≤ 1} :=
    measurableSet_le (hm.const_mul ρ) measurable_const
  rw [integral_withDensity_ofReal h1.measurable h10,
    measureReal_withDensity_ofReal h1.measurable h10 MeasurableSet.univ, setIntegral_univ] at k1
  rw [measureReal_withDensity_ofReal h3.measurable h20 m1,
    measureReal_withDensity_ofReal h3.measurable h20 m2] at k2
  have hs' (p : ℝ × Y) : spread σ d foot f p.1 p.2 = w₁ ‖σ p.1 p.2‖ * g (foot p) := congrFun hs p
  simp only [hs']
  constructor
  · refine (integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)).trans_le (k1.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg h10)
    exact div_le_div_of_nonneg_right (le_max_left K K') (sq_nonneg ρ)
  · have e1 : ∫ p in {p : ℝ × Y | ρ * ‖σ p.1 p.2‖ ≤ 1}, w₂ ‖σ p.1 p.2‖ * g (foot p)
          ∂(volume.prod (frameVolume e)) =
        ∫ p in {p : ℝ × Y | ρ * ‖σ p.1 p.2‖ ≤ 1}, w₁ ‖σ p.1 p.2‖ * g (foot p)
          ∂(volume.prod (frameVolume e)) := by
      refine setIntegral_congr_fun m2 fun p hp => ?_
      have h5 : ‖σ p.1 p.2‖ ≤ d / 3 := by
        have h6 : 3 / d * ‖σ p.1 p.2‖ ≤ 1 :=
          (mul_le_mul_of_nonneg_right hρd (norm_nonneg _)).trans hp
        rw [div_mul_eq_mul_div, div_le_one hd0] at h6
        linarith
      simp only [hw11 _ h5, hw21 _ (h5.trans (by linarith))]
    rw [e1] at k2
    refine le_trans ?_ (k2.trans ?_)
    · rw [← integral_indicator m1]
      refine integral_mono i1 (i2.indicator m1) fun p => ?_
      by_cases hp : ‖σ p.1 p.2‖ ≤ 2 * d / 3
      · rw [indicator_of_mem (show p ∈ {p : ℝ × Y | ‖σ p.1 p.2‖ ^ 2 ≤ (2 * d / 3) ^ 2} from
          pow_le_pow_left₀ (norm_nonneg _) hp 2)]
        refine mul_le_mul_of_nonneg_right ?_ (hg0 _)
        rw [hw21 _ (hp.trans (by linarith))]
        exact Real.smoothTransition.le_one _
      · refine le_of_eq_of_le ?_ (indicator_nonneg (fun p _ => h20 p) p)
        show w₁ ‖σ p.1 p.2‖ * g (foot p) = 0
        rw [hw10 _ (le_of_lt (not_le.1 hp)), zero_mul]
    · refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg h10)
      exact mul_le_mul_of_nonneg_right (le_max_right K K') (sq_nonneg ρ)

end Main

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A smaller tube has the same retraction. -/
theorem IsRetraction.mono (hd : IsRetraction e σ d foot R) {d' : ℝ} (h0 : 0 < d') (h : d' ≤ d) :
    IsRetraction e σ d' foot R where
  pos := h0
  contMDiffOn := hd.contMDiffOn.mono fun _ hp => hp.trans_le h
  eq_zero p hp := hd.eq_zero p (hp.trans_le h)
  eq_self := hd.eq_self
  mfderiv_apply p hp := hd.mfderiv_apply p (hp.trans_le h)
  apply_normalVector := hd.apply_normalVector
  exists_le l := (hd.exists_le l).imp fun _ hC t y hp => hC t y (hp.trans_le h)
  exists_norm_le := hd.exists_norm_le.imp fun _ hC t y hp => hC t y (hp.trans_le h)

/-- **The section is a coordinate** of the normal discs in a smaller tube. -/
theorem IsRetraction.exists_coordinate [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e σ l t y‖ ≤ C)
    (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hd : IsRetraction e σ d foot R) : ∃ d' ≤ d, IsRetraction e σ d' foot R ∧
      ∃ C, ∀ t y, ‖σ t y‖ < d' → ∀ h : ℍ[ℝ], ‖h‖ ≤ C * (‖R t y h‖ +
        ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖) := by
  have hb := isBoundedOn_discMap (he := he) hσ hσl hn hv hvl hd
  choose B hB using fun k => (hb k).1.2
  obtain ⟨C, hC⟩ := hd.exists_norm_le
  set A := ∑ k, |B k| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => abs_nonneg _
  have h1 (t : ℝ) (y : Y) (hp : ‖σ t y‖ < d) (h : ℍ[ℝ]) : ‖pathDeriv e σ t y h‖ ≤
      A * ‖σ t y‖ * ‖h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖ := by
    let α : ℝ × Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun p => alphaMap (v p.1 p.2) (direction he u p.2)
    have hs := hσ.mdifferentiable (by simp) (t, y)
    have h2 (k : Fin 4) : pathDeriv e σ t y (unit k) =
        frameDeriv (cylinderFrame e) k α (t, y) (σ t y) +
          α (t, y) (pathDeriv e σ t y (unit k)) := by
      have h3 := frameDeriv_fun_bilin (cylinderFrame e) k
        (ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
        ((hb k).1.1 (t, y) hp) hs
      rw [pathDeriv_unit_eq_frameDeriv hs]
      refine Eq.trans ?_ h3
      exact congrArg (fun g : ℝ × Y → ℍ[ℝ] => frameDeriv (cylinderFrame e) k g (t, y))
        (funext fun q => ((isProj_alphaMap (hv1 q.1 q.2) (hn1 q.2)).map_id _ (hσm q.1 q.2)).symm)
    have h3 : pathDeriv e σ t y h = (∑ k, ⟪unit k, h⟫ •
        frameDeriv (cylinderFrame e) k α (t, y) (σ t y)) + α (t, y) (pathDeriv e σ t y h) := by
      conv_lhs => rw [pathDeriv_eq_sum]
      conv_rhs => rw [pathDeriv_eq_sum, map_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, ← smul_add, ← h2 k]
    refine (congrArg norm h3).trans_le ((norm_add_le _ _).trans (add_le_add ?_ le_rfl))
    rw [hA, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, mul_comm]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hB k (t, y) hp).2.trans (le_abs_self _)) (norm_nonneg _))
    · refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [← unitBasis_apply, unitBasis.norm_eq_one, one_mul]
  refine ⟨min d (1 / (2 * (|C| * A + 1))), min_le_left _ _,
    hd.mono (lt_min hd.pos (by positivity)) (min_le_left _ _), 2 * |C|, fun t y hp h => ?_⟩
  have h2 := hp.trans_le (min_le_right _ _)
  have h3 := hC t y (hp.trans_le (min_le_left _ _)) h
  have h4 := h1 t y (hp.trans_le (min_le_left _ _)) h
  set a := ‖R t y h‖
  set b := ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖
  have h5 : |C| * A * ‖σ t y‖ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg (σ t y), mul_nonneg (abs_nonneg C) hA0]
  have h6 : ‖h‖ ≤ |C| * (a + (A * ‖σ t y‖ * ‖h‖ + b)) := h3.trans (mul_le_mul (le_abs_self C)
    (add_le_add_right h4 a) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg C))
  have h7 := mul_le_mul_of_nonneg_right h5 (norm_nonneg h)
  linarith

end SeibergWitten.VortexSurface
