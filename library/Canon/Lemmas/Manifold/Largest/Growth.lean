/-
Growth of Lipschitz functions in different coordinates.
-/
import Canon.Lemmas.Manifold.Largest.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Growth of Lipschitz functions

A Lipschitz function that grows along a vector in one chart grows along its image in every other
chart.

## Main definitions

* `Manifold.HasRateAt`: the rate at which the functions of a sequence grow along a vector.

## Main results

* `eventually_le_sub_comp`: growth in coordinates that depend on a parameter.
* `Manifold.exists_growsAt`: growth in different charts.
-/

open Set Filter Topology
open scoped Manifold ContDiff NNReal

section Coordinates

variable {P E E' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Change of coordinates with a parameter**: a Lipschitz function that grows along the image of a
vector grows along the vector at almost the same rate, for all parameters near the given one. -/
theorem eventually_le_sub_comp {g : E' → ℝ} {Φ : P × E → E'} {A : P × E →L[ℝ] E'} {p₀ : P}
    {z₀ u : E} {κ κ' : ℝ} (h : ∀ᶠ q : E' × ℝ in 𝓝 (Φ (p₀, z₀)) ×ˢ 𝓝[>] 0,
      κ * q.2 ≤ g (q.1 + q.2 • A (0, u)) - g q.1) (hκ : κ' < κ)
    (hΦ : HasStrictFDerivAt Φ A (p₀, z₀)) {C : ℝ≥0} {t : Set E'} (ht : t ∈ 𝓝 (Φ (p₀, z₀)))
    (hg : LipschitzOnWith C g t) :
    ∀ᶠ q : P × E × ℝ in 𝓝 p₀ ×ˢ 𝓝 z₀ ×ˢ 𝓝[>] 0,
      κ' * q.2.2 ≤ g (Φ (q.1, q.2.1 + q.2.2 • u)) - g (Φ (q.1, q.2.1)) := by
  have hpos : 0 < (κ - κ') / (C * ‖u‖ + 1) := div_pos (sub_pos.2 hκ) (by positivity)
  have hle : 𝓝 p₀ ×ˢ 𝓝 z₀ ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (p₀, z₀, 0) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact prod_mono_right _ (prod_mono_right _ nhdsWithin_le_nhds)
  have h1 : Tendsto (fun q : P × E × ℝ => (q.1, q.2.1 + q.2.2 • u)) (𝓝 p₀ ×ˢ 𝓝 z₀ ×ˢ 𝓝[>] 0)
      (𝓝 (p₀, z₀)) := by
    have : Continuous fun q : P × E × ℝ => (q.1, q.2.1 + q.2.2 • u) := by fun_prop
    simpa using (this.tendsto (p₀, z₀, 0)).mono_left hle
  have h2 : Tendsto (fun q : P × E × ℝ => (q.1, q.2.1)) (𝓝 p₀ ×ˢ 𝓝 z₀ ×ˢ 𝓝[>] 0)
      (𝓝 (p₀, z₀)) := by
    have : Continuous fun q : P × E × ℝ => (q.1, q.2.1) := by fun_prop
    exact (this.tendsto (p₀, z₀, 0)).mono_left hle
  have hc := hΦ.continuousAt
  have h3 : Tendsto (fun q : P × E × ℝ => (Φ (q.1, q.2.1), q.2.2)) (𝓝 p₀ ×ˢ 𝓝 z₀ ×ˢ 𝓝[>] 0)
      (𝓝 (Φ (p₀, z₀)) ×ˢ 𝓝[>] 0) :=
    (hc.tendsto.comp h2).prodMk (tendsto_snd.comp tendsto_snd)
  have h4 : Tendsto (fun q : P × E × ℝ => Φ (q.1, q.2.1) + q.2.2 • A (0, u))
      (𝓝 p₀ ×ˢ 𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 (Φ (p₀, z₀))) := by
    simpa using (hc.tendsto.comp h2).add
      (((tendsto_snd.comp tendsto_snd).mono_right nhdsWithin_le_nhds).smul_const (A (0, u)))
  filter_upwards [(h1.prodMk_nhds h2).eventually (hΦ.isLittleO.def hpos), h3.eventually h,
    (hc.tendsto.comp h1).eventually_mem ht, h4.eventually_mem ht,
    (tendsto_snd.comp tendsto_snd).eventually (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))]
    with q hq hr ht1 ht2 (h0 : 0 < q.2.2)
  have hd : (q.1, q.2.1 + q.2.2 • u) - (q.1, q.2.1) = q.2.2 • ((0, u) : P × E) := by
    ext <;> simp
  rw [hd, map_smul, norm_smul, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
    Real.norm_of_nonneg h0.le] at hq
  have hL := (abs_le.1 (hg.dist_le_mul _ ht1 _ ht2)).1
  rw [dist_eq_norm, ← sub_sub] at hL
  have hC : C * ((κ - κ') / (C * ‖u‖ + 1) * (q.2.2 * ‖u‖)) ≤ (κ - κ') * q.2.2 := by
    rw [show C * ((κ - κ') / (C * ‖u‖ + 1) * (q.2.2 * ‖u‖)) =
      (κ - κ') * q.2.2 * ((C * ‖u‖) / (C * ‖u‖ + 1)) by ring]
    refine mul_le_of_le_one_right (mul_nonneg (sub_pos.2 hκ).le h0.le) ?_
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have := mul_le_mul_of_nonneg_left hq C.2
  simp only [Function.comp_apply, NNReal.val_eq_coe] at *
  linarith

end Coordinates

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x y : M}

theorem tendsto_add_smul (z u : E) :
    Tendsto (fun p : E × ℝ => p.1 + p.2 • u) (𝓝 z ×ˢ 𝓝[>] 0) (𝓝 z) := by
  simpa using (tendsto_fst (f := 𝓝 z) (g := 𝓝[>] (0 : ℝ))).add
    ((tendsto_snd.mono_right nhdsWithin_le_nhds).smul_const u)

theorem tendsto_symm_add_smul (x : M) (u : E) :
    Tendsto (fun p : E × ℝ => (extChartAt I x).symm (p.1 + p.2 • u))
      (𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0) (𝓝 x) := by
  simpa [Function.comp_def] using
    (continuousAt_extChartAt_symm (I := I) x).tendsto.comp (tendsto_add_smul _ u)

theorem GrowsAt.congr {f g : M → ℝ} {u : E} (h : GrowsAt I f x u) (hfg : f =ᶠ[𝓝 x] g) :
    GrowsAt I g x u := by
  obtain ⟨κ, hκ, h⟩ := h
  refine ⟨κ, hκ, ?_⟩
  have h0 := tendsto_symm_add_smul (I := I) x 0
  simp only [smul_zero, add_zero] at h0
  filter_upwards [h, (tendsto_symm_add_smul x u).eventually hfg, h0.eventually hfg]
    with p hp h1 h2
  rwa [← h1, ← h2]

theorem IsIndependentAt.congr {N : ℕ} {F F' : M → Fin N → ℝ} (h : IsIndependentAt I F x)
    (hF : F =ᶠ[𝓝 x] F') : IsIndependentAt I F' x := fun c hc hc0 hm => by
  obtain ⟨u, hu⟩ := h c hc hc0 (by rwa [hF.self_of_nhds])
  exact ⟨u, hu.congr (hF.mono fun y hy => by simp only [hy])⟩

theorem IsLipschitzAt.congr {G : Type*} [PseudoEMetricSpace G] {F F' : M → G}
    (h : IsLipschitzAt I F x) (hF : F =ᶠ[𝓝 x] F') : IsLipschitzAt I F' x := by
  obtain ⟨C, s, hs, h⟩ := h
  have h1 : ContinuousAt (extChartAt I x).symm (extChartAt I x x) := continuousAt_extChartAt_symm x
  refine ⟨C, _, inter_mem hs (h1.eventually (p := fun y => F y = F' y) (by
    rwa [extChartAt_to_inv])), fun y hy z hz => ?_⟩
  have := h hy.1 hz.1
  simp only [Function.comp_apply] at this ⊢
  rwa [← hy.2, ← hz.2]

theorem IsLipschitzAt.continuousAt {G : Type*} [PseudoEMetricSpace G] {F : M → G}
    (h : IsLipschitzAt I F x) : ContinuousAt F x := by
  obtain ⟨C, s, hs, h⟩ := h
  refine ((h.continuousOn.continuousAt hs).comp (continuousAt_extChartAt x)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  simp only [Function.comp_apply, (extChartAt I x).left_inv hy]

variable (I) in
/-- In the chart at `x` the functions `f n` with large `n` grow along the vector `u`, from all
points near `x` and at least at the rate `κ`. -/
def HasRateAt (f : ℕ → M → ℝ) (x : M) (u : E) (κ : ℝ) : Prop :=
  ∀ᶠ q : ℕ × E × ℝ in atTop ×ˢ 𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0, κ * q.2.2 ≤
    f q.1 ((extChartAt I x).symm (q.2.1 + q.2.2 • u)) - f q.1 ((extChartAt I x).symm q.2.1)

theorem growsAt_iff_exists_hasRateAt {f : M → ℝ} {x : M} {u : E} :
    GrowsAt I f x u ↔ ∃ κ > 0, HasRateAt I (fun _ => f) x u κ :=
  exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h => tendsto_snd.eventually h, fun h => h.curry.exists.choose_spec⟩

theorem GrowsAt.const_mul {f : M → ℝ} {x : M} {u : E} (h : GrowsAt I f x u) {a : ℝ} (ha : 0 < a) :
    GrowsAt I (fun y => a * f y) x u := by
  obtain ⟨κ, hκ, h⟩ := h
  refine ⟨a * κ, mul_pos ha hκ, h.mono fun p hp => ?_⟩
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hp ha.le

theorem IsLipschitzAt.exists_hasRateAt {f : M → ℝ} {x : M} (hf : IsLipschitzAt I f x) (u : E) :
    ∃ κ, HasRateAt I (fun _ => f) x u κ := by
  obtain ⟨C, s, hs, hC⟩ := hf
  refine ⟨-(C * ‖u‖), ?_⟩
  filter_upwards [tendsto_snd.eventually ((tendsto_add_smul _ u).eventually_mem hs),
    tendsto_snd.eventually (tendsto_fst.eventually_mem hs), tendsto_snd.eventually
    (tendsto_snd.eventually self_mem_nhdsWithin)] with p h1 h2 (h0 : 0 < p.2.2)
  have := (abs_le.1 (hC.dist_le_mul _ h1 _ h2)).1
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0.le] at this
  simp only [Function.comp_apply] at this
  linarith

theorem HasRateAt.mono {f : ℕ → M → ℝ} {x : M} {u : E} {κ κ' : ℝ} (h : HasRateAt I f x u κ)
    (hκ : κ' ≤ κ) : HasRateAt I f x u κ' := by
  filter_upwards [h, tendsto_snd.eventually (tendsto_snd.eventually self_mem_nhdsWithin)] with
    q hq (h0 : 0 < q.2.2)
  exact (mul_le_mul_of_nonneg_right hκ h0.le).trans hq

theorem IsLipschitzAt.sum_mul {N : ℕ} {F F' : M → Fin N → ℝ} (h : IsLipschitzAt I F x)
    (h' : IsLipschitzAt I F' x) (s : ℝ) (c : Fin N → ℝ) :
    IsLipschitzAt I (fun y => ∑ i, c i * ((1 - s) • F + s • F') y i) x := by
  obtain ⟨C, t, ht, h⟩ := h
  obtain ⟨C', t', ht', h'⟩ := h'
  let L : (Fin N → ℝ) × (Fin N → ℝ) →L[ℝ] ℝ := ∑ i, c i •
    ((1 - s) • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _) +
      s • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))
  refine ⟨‖L‖₊ * max C C', t ∩ t', inter_mem ht ht', ?_⟩
  rw [show (fun y => ∑ i, c i * ((1 - s) • F + s • F') y i) ∘ (extChartAt I x).symm =
    L ∘ fun z => ((F ∘ (extChartAt I x).symm) z, (F' ∘ (extChartAt I x).symm) z) from
      funext fun z => by simp [L, mul_add]]
  exact L.lipschitz.comp_lipschitzOnWith
    ((h.mono inter_subset_left).prodMk (h'.mono inter_subset_right))

section Charts

variable [IsManifold I ∞ M] {z : M}

/-- Interior points have neighbourhoods in the images of the charts. -/
theorem target_mem_nhds (hz : z ∈ I.interior M) (hx : z ∈ (extChartAt I x).source) :
    (extChartAt I x).target ∈ 𝓝 (extChartAt I x z) := by
  rw [extChartAt_source] at hx
  exact mem_interior_iff_mem_nhds.1
    ((I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hx).1 hz)

/-- The changes of charts are smooth at interior points. -/
theorem contDiffAt_coord_change (hz : z ∈ I.interior M) (hx : z ∈ (extChartAt I x).source)
    (hy : z ∈ (extChartAt I y).source) :
    ContDiffAt ℝ ∞ (extChartAt I y ∘ (extChartAt I x).symm) (extChartAt I x z) :=
  (contDiffWithinAt_ext_coord_change y x ⟨(extChartAt I x).map_source hx, by
    rwa [← (extChartAt I x).left_inv hx] at hy⟩).contDiffAt
      (mem_of_superset (target_mem_nhds hz hx) (extChartAt_target_subset_range x))

/-- The derivatives of the changes of charts are inverse to each other. -/
theorem fderiv_coord_change (hz : z ∈ I.interior M) (hx : z ∈ (extChartAt I x).source)
    (hy : z ∈ (extChartAt I y).source) (u : E) :
    fderiv ℝ (extChartAt I x ∘ (extChartAt I y).symm) (extChartAt I y z)
      (fderiv ℝ (extChartAt I y ∘ (extChartAt I x).symm) (extChartAt I x z) u) = u := by
  have hs : (extChartAt I x).symm (extChartAt I x z) = z := (extChartAt I x).left_inv hx
  have hc : ContinuousAt (extChartAt I x).symm (extChartAt I x z) :=
    continuousAt_extChartAt_symm' hx
  have hid : (extChartAt I x ∘ (extChartAt I y).symm) ∘ extChartAt I y ∘ (extChartAt I x).symm
      =ᶠ[𝓝 (extChartAt I x z)] id := by
    filter_upwards [target_mem_nhds hz hx, hc.eventually
      (hs.symm ▸ extChartAt_source_mem_nhds' hy)] with w hw hw'
    exact (congrArg (extChartAt I x) ((extChartAt I y).left_inv hw')).trans
      ((extChartAt I x).right_inv hw)
  have hz' : (extChartAt I y ∘ (extChartAt I x).symm) (extChartAt I x z) = extChartAt I y z :=
    congrArg _ hs
  have := (hid.fderiv_eq (𝕜 := ℝ)).symm.trans (fderiv_comp (𝕜 := ℝ) _
    (hz' ▸ (contDiffAt_coord_change hz hy hx).differentiableAt (by simp))
    ((contDiffAt_coord_change hz hx hy).differentiableAt (by simp)))
  rw [fderiv_id, hz'] at this
  exact (DFunLike.congr_fun this u).symm

/-- A Lipschitz function is Lipschitz in every chart. -/
theorem IsLipschitzAt.exists_lipschitzOnWith {G : Type*} [PseudoEMetricSpace G] {F : M → G}
    (hF : IsLipschitzAt I F z) (hz : z ∈ I.interior M) (hx : z ∈ (extChartAt I x).source) :
    ∃ C, ∃ s ∈ 𝓝 (extChartAt I x z), LipschitzOnWith C (F ∘ (extChartAt I x).symm) s := by
  obtain ⟨C, s, hs, hC⟩ := hF
  have hφ := contDiffAt_coord_change hz hx (mem_extChartAt_source z)
  obtain ⟨B, t, ht, hB⟩ := (hφ.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  have hzs : (extChartAt I x).symm (extChartAt I x z) = z := (extChartAt I x).left_inv hx
  have hc : ContinuousAt (extChartAt I x).symm (extChartAt I x z) :=
    continuousAt_extChartAt_symm' hx
  refine ⟨C * B, t ∩ (extChartAt I z ∘ (extChartAt I x).symm) ⁻¹' s ∩
    (extChartAt I x).symm ⁻¹' (extChartAt I z).source, inter_mem (inter_mem ht
      (hφ.continuousAt.preimage_mem_nhds (by rwa [Function.comp_apply, hzs])))
      (hc.preimage_mem_nhds (by rw [hzs]; exact extChartAt_source_mem_nhds z)), ?_⟩
  have h := hC.comp (hB.mono inter_subset_left) fun w hw => hw.2
  intro w hw w' hw'
  have := h hw.1 hw'.1
  simpa only [Function.comp_apply, (extChartAt I z).left_inv hw.2,
    (extChartAt I z).left_inv hw'.2] using this

/-- A function that grows in the chart at `x` from all points near `z` grows in the chart at `z`,
if it is Lipschitz there. -/
theorem exists_growsAt {f : M → ℝ} (hz : z ∈ I.interior M) (hx : z ∈ (extChartAt I x).source)
    (hf : IsLipschitzAt I f z) {u : E} {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ p : E × ℝ in 𝓝 (extChartAt I x z) ×ˢ 𝓝[>] 0,
      κ * p.2 ≤ f ((extChartAt I x).symm (p.1 + p.2 • u)) - f ((extChartAt I x).symm p.1)) :
    ∃ v, GrowsAt I f z v := by
  obtain ⟨C, t, ht, hC⟩ := hf.exists_lipschitzOnWith hz hx
  have hzz := mem_extChartAt_source (I := I) z
  let φ := extChartAt I x ∘ (extChartAt I z).symm
  have hφz : φ (extChartAt I z z) = extChartAt I x z :=
    congrArg (extChartAt I x) ((extChartAt I z).left_inv hzz)
  refine ⟨fderiv ℝ (extChartAt I z ∘ (extChartAt I x).symm) (extChartAt I x z) u, κ / 2,
    half_pos hκ, ?_⟩
  have := eventually_le_sub_comp (p₀ := (0 : ℝ)) (z₀ := extChartAt I z z)
    (u := fderiv ℝ (extChartAt I z ∘ (extChartAt I x).symm) (extChartAt I x z) u)
    (g := f ∘ (extChartAt I x).symm) (Φ := fun p : ℝ × E => φ p.2)
    (A := (fderiv ℝ φ (extChartAt I z z)).comp (ContinuousLinearMap.snd ℝ ℝ E))
    (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hφz]
      rwa [fderiv_coord_change hz hx hzz]) (half_lt_self hκ)
    (((contDiffAt_coord_change hz hzz hx).hasStrictFDerivAt (by simp)).comp (f := Prod.snd)
      ((0 : ℝ), extChartAt I z z) hasStrictFDerivAt_snd) (by rwa [hφz]) hC
  have hs : ∀ᶠ w in 𝓝 (extChartAt I z z),
      (extChartAt I x).symm (φ w) = (extChartAt I z).symm w := by
    have hc := (continuousAt_extChartAt_symm (I := I) z).eventually
      (p := fun y => y ∈ (extChartAt I x).source)
      (by rw [extChartAt_to_inv]; exact extChartAt_source_mem_nhds' hx)
    exact hc.mono fun w hw => (extChartAt I x).left_inv hw
  filter_upwards [this.curry.self_of_nhds, (tendsto_add_smul _ _).eventually hs,
    tendsto_fst.eventually hs] with p hp h1 h2
  rwa [Function.comp_apply, Function.comp_apply, h1, h2] at hp

end Charts

end Manifold
