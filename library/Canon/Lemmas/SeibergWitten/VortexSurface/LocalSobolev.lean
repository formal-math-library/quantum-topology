/-
Inequalities of Sobolev in small boxes give one on the product of a line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartBox
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms

/-!
# Local inequalities of Sobolev

The norm `pathFour` is a sum over intervals of the time. It can be bounded by the derivatives along
given vectors, times all derivatives, if this holds for functions with support in small boxes, with
a constant that does not depend on the time.

## Main definition

* `SeibergWitten.VortexSurface.energyAlong`: a function and its derivatives along given vectors.

## Main result

* `SeibergWitten.VortexSurface.exists_pathFour_sq_le_of_chartBox`: from boxes to the product.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open scoped ContDiff ENNReal Manifold NNReal Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Integrals over intervals of the time, integrated over the intervals. -/
theorem lintegral_lintegral_Icc {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) (a b : ℝ) :
    Measurable (fun s : ℝ => ∫⁻ p in Icc (s - a) (s + b) ×ˢ univ, f p ∂(volume.prod μ)) ∧
      ∫⁻ s : ℝ, ∫⁻ p in Icc (s - a) (s + b) ×ˢ univ, f p ∂(volume.prod μ) =
        ENNReal.ofReal (a + b) * ∫⁻ p, f p ∂(volume.prod μ) := by
  set K : ℝ → ℝ≥0∞ := (Icc (-b) a).indicator 1
  have hK : Measurable K := measurable_one.indicator measurableSet_Icc
  have h1 (s : ℝ) (p : ℝ × Y) :
      (Icc (s - a) (s + b) ×ˢ univ).indicator f p = f p * K (s - p.1) := by
    have h2 : s - p.1 ∈ Icc (-b) a ↔ p ∈ Icc (s - a) (s + b) ×ˢ (univ : Set Y) :=
      ⟨fun h => ⟨⟨by linarith [h.2], by linarith [h.1]⟩, trivial⟩,
        fun h => ⟨by linarith [h.1.2], by linarith [h.1.1]⟩⟩
    simp only [K, indicator_apply, h2, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have h2 : Measurable fun x : ℝ × ℝ × Y => f x.2 * K (x.1 - x.2.1) :=
    (hf.comp measurable_snd).mul (hK.comp (measurable_fst.sub measurable_snd.fst))
  simp only [← lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ), h1]
  refine ⟨h2.lintegral_prod_right', ?_⟩
  rw [lintegral_lintegral_swap h2.aemeasurable, ← lintegral_const_mul _ hf]
  refine lintegral_congr fun p => ?_
  have h3 : Measurable fun s => K (s - p.1) := hK.comp (measurable_id.sub_const _)
  rw [lintegral_const_mul _ h3, lintegral_sub_right_eq_self K,
    lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, mul_comm, sub_neg_eq_add]

section Energy

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι : Type*} [Fintype ι] {b : ι → ℝ → Y → ℍ[ℝ]} {w : ℝ → Y → W}

/-- The sum of the squares of a function and of its derivatives along given vectors. -/
def energyAlong (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (b : ι → ℝ → Y → ℍ[ℝ])
    (w : ℝ → Y → W) (p : ℝ × Y) : ℝ :=
  ‖w p.1 p.2‖ ^ 2 + ∑ i, ‖pathDeriv e w p.1 p.2 (b i p.1 p.2)‖ ^ 2

/-- It is not negative. -/
theorem energyAlong_nonneg (p : ℝ × Y) : 0 ≤ energyAlong e b w p := by
  unfold energyAlong
  positivity

/-- It is continuous. -/
theorem continuous_energyAlong [IsManifold (𝓡 3) ∞ Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hb : ∀ i, Continuous fun p : ℝ × Y => b i p.1 p.2)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => w p.1 p.2) :
    Continuous (energyAlong e b w) := by
  refine (hw.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ => ?_)
  have h1 (p : ℝ × Y) := pathDeriv_eq_sum (e := e) w p.1 p.2 (b i p.1 p.2)
  simp only [h1]
  exact (continuous_finsetSum _ fun k _ => (continuous_const.inner (hb i)).smul
    (contMDiff_pathDeriv he hw (unit k)).continuous).norm.pow 2

/-- It is zero outside the support. -/
theorem energyAlong_eq_zero {p : ℝ × Y} (hp : p ∉ tsupport fun p : ℝ × Y => w p.1 p.2) :
    energyAlong e b w p = 0 := by
  have h1 := pathDeriv_congr (e := e) (g := fun _ _ => 0) (notMem_tsupport_iff_eventuallyEq.1 hp)
  have h2 : w p.1 p.2 = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => w p.1 p.2) hp
  simp [energyAlong, h1, h2, pathDeriv_const]

/-- The energy of a product with a cut-off. -/
theorem energyAlong_smul_le {χ : ℝ → Y → ℝ} {p : ℝ × Y} {D B : ℝ}
    (hχ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => χ p.1 p.2) p)
    (hw : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => w p.1 p.2) p)
    (h1 : |χ p.1 p.2| ≤ 1) (hD0 : 0 ≤ D) (hD : ∀ h, ‖pathDeriv e χ p.1 p.2 h‖ ≤ D * ‖h‖)
    (hB : ∀ i, ‖b i p.1 p.2‖ ≤ B) : energyAlong e b (fun t y => χ t y • w t y) p ≤
      (2 + 2 * Fintype.card ι * (D * B) ^ 2) * energyAlong e b w p := by
  have h2 (i : ι) : ‖pathDeriv e (fun t y => χ t y • w t y) p.1 p.2 (b i p.1 p.2)‖ ^ 2 ≤
      2 * (D * B) ^ 2 * ‖w p.1 p.2‖ ^ 2 + 2 * ‖pathDeriv e w p.1 p.2 (b i p.1 p.2)‖ ^ 2 := by
    have h3 := pathDeriv_bilin (e := e) (ContinuousLinearMap.lsmul ℝ ℝ) hχ hw (b i p.1 p.2)
    have h4 : ‖pathDeriv e (fun t y => χ t y • w t y) p.1 p.2 (b i p.1 p.2)‖ ≤
        D * B * ‖w p.1 p.2‖ + ‖pathDeriv e w p.1 p.2 (b i p.1 p.2)‖ := by
      refine (congrArg norm h3).trans_le ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      · rw [ContinuousLinearMap.lsmul_apply, norm_smul]
        exact mul_le_mul_of_nonneg_right ((hD _).trans (mul_le_mul_of_nonneg_left (hB i) hD0))
          (norm_nonneg _)
      · rw [ContinuousLinearMap.lsmul_apply, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) h1
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (add_sq_le.trans_eq ?_)
    ring
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h3
  have h4 : 0 ≤ ∑ i, ‖pathDeriv e w p.1 p.2 (b i p.1 p.2)‖ ^ 2 := by positivity
  have h5 : ‖χ p.1 p.2 • w p.1 p.2‖ ^ 2 ≤ ‖w p.1 p.2‖ ^ 2 := by
    rw [norm_smul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h1) 2
  have h6 : 0 ≤ (Fintype.card ι : ℝ) * (D * B) ^ 2 := by positivity
  unfold energyAlong
  nlinarith [mul_nonneg h6 h4, mul_nonneg h6 (sq_nonneg ‖w p.1 p.2‖), sq_nonneg ‖w p.1 p.2‖]

end Energy

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι : Type} [Fintype ι] {b : ι → ℝ → Y → ℍ[ℝ]} {Ω : Set (ℝ × Y)}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A smooth function that is one near a point, with support in a box. -/
theorem exists_cutOff (c : ℝ) (x₀ : Y) {r : ℝ} (hr : 0 < r) {U : Set (ℝ × Y)}
    (hU : U ∈ 𝓝 (c, x₀)) : ∃ χ : ℝ → Y → ℝ, IsTestField (U ∩ chartBox x₀ c r) χ ∧
      (∀ t y, |χ t y| ≤ 1) ∧ (∀ᶠ p : ℝ × Y in 𝓝 (c, x₀), χ p.1 p.2 = 1) ∧
      ∃ D, 0 ≤ D ∧ ∀ t y h, ‖pathDeriv e χ t y h‖ ≤ D * ‖h‖ := by
  have hbox : chartBox x₀ c r ∈ 𝓝 (c, x₀) := by
    have h1 : ContinuousAt (fun p : ℝ × Y => (p.1, extChartAt (𝓡 3) x₀ p.2)) (c, x₀) :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt x₀).comp_of_eq continuousAt_snd rfl)
    exact inter_mem (continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds x₀))
      (h1.preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (c, x₀)).mem_iff.1 (inter_mem hU hbox)
  have h1 : IsTestField (U ∩ chartBox x₀ c r) fun t y => f (t, y) :=
    ⟨f.contMDiff, f.hasCompactSupport, hf⟩
  refine ⟨fun t y => f (t, y), h1, fun t y => ?_, f.eventuallyEq_one, ?_⟩
  · rw [abs_of_nonneg f.nonneg]
    exact f.le_one
  · choose D hD using fun k : Fin 4 =>
      (h1.pathDeriv he (unit k)).1.continuous.bounded_above_of_compact_support
        (h1.pathDeriv he (unit k)).2.1
    refine ⟨4 * ∑ k, |D k|, by positivity, fun t y => norm_pathDeriv_le fun k => ?_⟩
    exact (hD k (t, y)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (D i)) (Finset.mem_univ k)))

omit [T2Space Y] in
/-- The integral of the energy is bounded by the norms in mean square. -/
theorem lintegral_energyAlong_le (hb : ∀ i, Continuous fun p : ℝ × Y => b i p.1 p.2) {V : ℝ → Y → W}
    (hV : IsTestField Ω V) :
    ∫⁻ p, ENNReal.ofReal (energyAlong e b V p) ∂(volume.prod (frameVolume e)) ≤
      ENNReal.ofReal
        ((pathMean e V + ∑ i, pathMean e fun t y => pathDeriv e V t y (b i t y)) ^ 2) := by
  have := isFiniteMeasure_frameVolume he
  have h1 {f : ℝ → Y → W} (hf : IsCompactPath f) :
      Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) :=
    (hf.1.norm.pow 2).integrable_of_hasCompactSupport (hf.2.mono fun p hp h0 => hp (by simp [h0]))
  have h2 (i : ι) : IsCompactPath fun t y => pathDeriv e V t y (b i t y) := by
    have h3 (p : ℝ × Y) := pathDeriv_eq_sum (e := e) V p.1 p.2 (b i p.1 p.2)
    refine ⟨?_, hV.2.1.mono' fun p hp => ?_⟩
    · simp only [h3]
      exact continuous_finsetSum _ fun k _ => (continuous_const.inner (hb i)).smul
        (contMDiff_pathDeriv he hV.1 (unit k)).continuous
    · by_contra h4
      refine hp ((congrFun (pathDeriv_congr (e := e) (g := fun _ _ => 0)
        (notMem_tsupport_iff_eventuallyEq.1 h4)) _).trans (pathDeriv_const _ _))
  have h3 (f : ℝ → Y → W) : ∫ p : ℝ × Y, ‖f p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) =
      pathMean e f ^ 2 := (Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _)).symm
  have h4 (f : ℝ → Y → W) : 0 ≤ pathMean e f := Real.sqrt_nonneg _
  have h5 : Integrable (energyAlong e b V) (volume.prod (frameVolume e)) :=
    (h1 hV.isCompactPath).add (integrable_finsetSum _ fun i _ => h1 (h2 i))
  rw [← ofReal_integral_eq_lintegral_ofReal h5 (.of_forall fun p => energyAlong_nonneg p)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold energyAlong
  rw [integral_add (h1 hV.isCompactPath) (integrable_finsetSum _ fun i _ => h1 (h2 i)),
    integral_finsetSum _ fun i _ => h1 (h2 i), h3,
    Finset.sum_congr rfl fun i _ => h3 fun t y => pathDeriv e V t y (b i t y)]
  have h6 := Finset.univ.sum_sq_le_sq_sum_of_nonneg
    fun i _ => h4 fun t y => pathDeriv e V t y (b i t y)
  nlinarith [mul_nonneg (h4 V) (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    h4 fun t y => pathDeriv e V t y (b i t y))]

/-- **The inequality of Sobolev in small boxes** gives one on the product. -/
theorem exists_pathFour_sq_le_of_chartBox
    (hb : ∀ i, Continuous fun p : ℝ × Y => b i p.1 p.2) {B : ℝ} (hB : ∀ i t y, ‖b i t y‖ ≤ B)
    (h : ∀ x₀ : Y, ∃ r > 0, ∃ C : ℝ≥0, ∀ (t : ℝ) (w : ℝ → Y → W),
      IsTestField (Ω ∩ chartBox x₀ t r) w →
        ∫⁻ p : ℝ × Y, ‖w p.1 p.2‖ₑ ^ 4 ∂(volume.prod (frameVolume e)) ≤
          C * (∫⁻ p, ENNReal.ofReal (energyAlong e b w p) ∂(volume.prod (frameVolume e))) *
            ∫⁻ p, ENNReal.ofReal (energyAlong e (fun k _ _ => unit k) w p)
              ∂(volume.prod (frameVolume e))) :
    ∃ C : ℝ, ∀ V : ℝ → Y → W, IsTestField Ω V → pathFour e V ^ 2 ≤
      C * (pathMean e V + ∑ i, pathMean e fun t y => pathDeriv e V t y (b i t y)) *
        pathMeanOne e V := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isFiniteMeasure_frameVolume he
  set μ := (volume : Measure ℝ).prod (frameVolume e)
  set J : ℝ → Set (ℝ × Y) := fun s => Icc (s - 1) (s + 2) ×ˢ univ
  have hJ (s : ℝ) : MeasurableSet (J s) := measurableSet_Icc.prod MeasurableSet.univ
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ V : ℝ → Y → W, IsTestField Ω V → ∀ s,
      ∫⁻ p in {p : ℝ × Y | (p.1 - s, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ univ}, ‖V p.1 p.2‖ₑ ^ 4 ∂μ ≤
        C * (∫⁻ p in J s, ENNReal.ofReal (energyAlong e b V p) ∂μ) *
          ∫⁻ p in J s, ENNReal.ofReal (energyAlong e (fun k _ _ => unit k) V p) ∂μ := by
    refine IsCompact.induction_on (isCompact_Icc.prod isCompact_univ)
      (p := fun S : Set (ℝ × Y) => ∃ C : ℝ≥0, ∀ V : ℝ → Y → W, IsTestField Ω V → ∀ s,
        ∫⁻ p in {p : ℝ × Y | (p.1 - s, p.2) ∈ S}, ‖V p.1 p.2‖ₑ ^ 4 ∂μ ≤
          C * (∫⁻ p in J s, ENNReal.ofReal (energyAlong e b V p) ∂μ) *
            ∫⁻ p in J s, ENNReal.ofReal (energyAlong e (fun k _ _ => unit k) V p) ∂μ)
      ⟨0, fun V hV s => by simp⟩ ?_ ?_ ?_
    · rintro S T hST ⟨C, hC⟩
      exact ⟨C, fun V hV s => (lintegral_mono_set (preimage_mono
        (f := fun p : ℝ × Y => (p.1 - s, p.2)) hST)).trans (hC V hV s)⟩
    · rintro S T ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨C + C', fun V hV s => (lintegral_union_le _ _ _).trans
        ((add_le_add (hC V hV s) (hC' V hV s)).trans_eq ?_)⟩
      push_cast
      ring
    · rintro ⟨c, x₀⟩ hc
      obtain ⟨r, hr, C₀, hC₀⟩ := h x₀
      obtain ⟨χ, hχ, hχ1, hχ2, D, hD0, hD⟩ := exists_cutOff he c x₀ hr
        (prod_mem_nhds (Ioo_mem_nhds (show -1 < c by linarith [hc.1.1])
          (show c < 2 by linarith [hc.1.2])) univ_mem)
      obtain ⟨O, hO1, hO, hcO⟩ := eventually_nhds_iff.1 hχ2
      refine ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hcO),
        C₀ * (2 + 2 * Fintype.card ι * (D * B) ^ 2).toNNReal *
          (2 + 2 * Fintype.card (Fin 4) * (D * 1) ^ 2).toNNReal, fun V hV s => ?_⟩
      have hs : Continuous fun p : ℝ × Y => (p.1 - s, p.2) := by fun_prop
      set θ : ℝ → Y → ℝ := fun t y => χ (t - s) y
      have hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2 :=
        hχ.1.comp (((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd)
      have hθD (t : ℝ) (y : Y) (h : ℍ[ℝ]) : ‖pathDeriv e θ t y h‖ ≤ D * ‖h‖ := by
        have h1 : pathDeriv e θ t y h = pathDeriv e χ (t - s) y h := by
          simp only [pathDeriv, θ, deriv_comp_sub_const (f := fun t => χ t y)]
        rw [h1]
        exact hD _ _ _
      have hθs : tsupport (fun p : ℝ × Y => θ p.1 p.2) ⊆ J s ∩ chartBox x₀ (c + s) r := by
        have h0 : tsupport (fun p : ℝ × Y => θ p.1 p.2) ⊆ (fun p : ℝ × Y => (p.1 - s, p.2)) ⁻¹'
            tsupport (fun p : ℝ × Y => χ p.1 p.2) :=
          closure_minimal (fun p hp => subset_tsupport (fun p : ℝ × Y => χ p.1 p.2) hp)
            ((isClosed_tsupport _).preimage hs)
        refine h0.trans fun p hp => ?_
        obtain ⟨⟨h1, -⟩, h2, h3⟩ := hχ.2.2 hp
        refine ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, trivial⟩, h2, ?_⟩
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] at h3 ⊢
        simpa only [sub_sub, add_comm s c] using h3
      set w : ℝ → Y → W := fun t y => θ t y • V t y
      have hw : IsTestField (Ω ∩ chartBox x₀ (c + s) r) w := by
        refine ⟨hθ.smul hV.1, hV.2.1.smul_left, fun p hp => ⟨hV.2.2 ?_, (hθs ?_).2⟩⟩
        · exact closure_mono (fun p hp => right_ne_zero_of_smul hp) hp
        · exact closure_mono (fun p hp => left_ne_zero_of_smul hp) hp
      have hE {κ : Type} [Fintype κ] {a : κ → ℝ → Y → ℍ[ℝ]} {A : ℝ} (hA : ∀ i t y, ‖a i t y‖ ≤ A) :
          ∫⁻ p, ENNReal.ofReal (energyAlong e a w p) ∂μ ≤
            (2 + 2 * Fintype.card κ * (D * A) ^ 2).toNNReal *
              ∫⁻ p in J s, ENNReal.ofReal (energyAlong e a V p) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← lintegral_indicator (hJ s)]
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ J s
        · rw [indicator_of_mem hp, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (energyAlong_smul_le (hθ.mdifferentiableAt (by simp))
            (hV.1.mdifferentiableAt (by simp)) (hχ1 _ _) hD0 (hθD _ _) fun i => hA i _ _)
        · rw [indicator_of_notMem hp, energyAlong_eq_zero, ENNReal.ofReal_zero]
          exact fun h => hp (hθs (closure_mono (fun p hp => left_ne_zero_of_smul hp) h)).1
      refine LE.le.trans ?_ ((hC₀ (c + s) w hw).trans ((mul_le_mul' (mul_le_mul' le_rfl (hE hB))
        (hE fun k _ _ => (norm_unit k).le)).trans_eq (by push_cast; ring)))
      refine (setLIntegral_mono' (hO.preimage hs).measurableSet fun p hp => ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [show w p.1 p.2 = V p.1 p.2 from
        (congrArg (· • V p.1 p.2) (hO1 _ hp)).trans (one_smul _ _)]
  refine ⟨3 * √C, fun V hV => ?_⟩
  have hu : ∀ k : Fin 4, Continuous fun _ : ℝ × Y => unit k := fun k => continuous_const
  obtain ⟨m1, e1⟩ := lintegral_lintegral_Icc (μ := frameVolume e)
    (continuous_energyAlong he hb hV.1).measurable.ennreal_ofReal 1 2
  obtain ⟨m2, e2⟩ := lintegral_lintegral_Icc (μ := frameVolume e) (continuous_energyAlong he
    (b := fun k _ _ => unit k) hu hV.1).measurable.ennreal_ofReal 1 2
  have h1 (s : ℝ) : ‖windowFour e V s ^ 2‖ₑ ≤ (C : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      ((∫⁻ p in J s, ENNReal.ofReal (energyAlong e b V p) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ p in J s, ENNReal.ofReal (energyAlong e (fun k _ _ => unit k) V p) ∂μ) ^
          (1 / 2 : ℝ)) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), one_div,
      ENNReal.le_rpow_inv_iff (by norm_num), ENNReal.rpow_ofNat, ← mul_assoc]
    refine LE.le.trans ?_ (hC V hV s)
    have h2 : {p : ℝ × Y | (p.1 - s, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ univ} = Icc s (s + 1) ×ˢ univ := by
      ext p
      simp [sub_nonneg, add_comm s]
    rw [h2, ← enorm_pow, windowFour, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun p => by positivity)]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun p => ?_)
    rw [enorm_pow, enorm_norm]
  have h2 := (enorm_integral_le_lintegral_enorm (μ := volume) fun s => windowFour e V s ^ 2).trans
    (lintegral_mono h1)
  rw [lintegral_const_mul' _ _ (by finiteness)] at h2
  have h3 := h2.trans (mul_le_mul' le_rfl (ENNReal.lintegral_mul_norm_pow_le m1.aemeasurable
    m2.aemeasurable (by norm_num) (by norm_num) (by norm_num)))
  rw [e1, e2] at h3
  have h4 {x : ℝ} (hx : 0 ≤ x) : (ENNReal.ofReal (1 + 2) * ENNReal.ofReal (x ^ 2)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (√3 * x) := by
    rw [show (1 + 2 : ℝ) = 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hx]
  have h5 (f : ℝ → Y → W) : 0 ≤ pathMean e f := Real.sqrt_nonneg _
  have h6 : 0 ≤ pathMean e V + ∑ i, pathMean e fun t y => pathDeriv e V t y (b i t y) :=
    add_nonneg (h5 V) (Finset.sum_nonneg fun i _ => h5 _)
  have h7 : 0 ≤ pathMeanOne e V := add_nonneg (h5 V) (Finset.sum_nonneg fun i _ => h5 _)
  have h8 := h3.trans (mul_le_mul' le_rfl (mul_le_mul'
    (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lintegral_energyAlong_le he hb hV)) (by norm_num))
    (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lintegral_energyAlong_le he hu hV)) (by norm_num))))
  change _ ≤ _ * (_ * (_ * ENNReal.ofReal (pathMeanOne e V ^ 2)) ^ (1 / 2 : ℝ)) at h8
  rw [h4 h6, h4 h7, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg (by norm_num), ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.enorm_of_nonneg (integral_nonneg fun s => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h8
  rw [pathFour, Real.sq_sqrt (integral_nonneg fun s => sq_nonneg _)]
  refine h8.trans_eq ?_
  linear_combination √C * (pathMean e V + ∑ i, pathMean e fun t y => pathDeriv e V t y (b i t y)) *
    pathMeanOne e V * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

end SeibergWitten.VortexSurface
