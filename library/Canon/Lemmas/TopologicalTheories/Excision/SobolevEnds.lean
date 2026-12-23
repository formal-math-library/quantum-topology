/-
Smooth forms that decay on the ends of a cobordism lie in its weighted Sobolev spaces.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.TopologicalTheories.Excision.CollarEmbedding
import Canon.Lemmas.TopologicalTheories.Excision.HalfCylinders
import Canon.Lemmas.TopologicalTheories.Excision.WeightedSections
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.Decay

/-!
# Smooth forms in the weighted Sobolev spaces of a cobordism

The weighted Sobolev spaces of a cobordism with cylindrical ends are completions of the smooth forms
with compact support.  A smooth form that decays exponentially with all derivatives at both ends,
after multiplication by the weight, lies in them: it is the limit of its products with functions
that cut the ends off at later and later times.

## Main definitions

* `FarTopology.Excision.endCut`: the functions that cut the ends off.
* `FarTopology.Excision.CylindricalEnd.Decays`: exponential decay in a weight on an end.

## Main results

* `FarTopology.Excision.mem_weightedForms_of_decays`,
  `FarTopology.Excision.mem_weightedValues_of_decays`: forms that decay lie in the spaces.
-/

noncomputable section

namespace FarTopology.Excision

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb
open InstantonFloer.Admissible (timeCut timeCut_eq_one timeCut_eq_zero contDiff_timeCut)

/-- An exponentially decaying function of the time has a finite integral over the half cylinders on
a compact set. -/
theorem lintegral_exp_lt_top {δ : ℝ} (hδ : 0 < δ) {C : Set (Coord 3)} (hC : IsCompact C) :
    ∫⁻ z in {z : Coord 4 | spacePart z ∈ C}, ENNReal.ofReal (Real.exp (-δ * |z 0|)) < ⊤ := by
  have hi : Integrable fun t : ℝ => Real.exp (-δ * |t|) :=
    AndersenKashaev.integrable_exp_neg_mul_norm (E := ℝ) volume hδ
  have hm : Measurable fun p : ℝ × Coord 3 =>
      ENNReal.ofReal (Real.exp (-δ * |p.1|)) * C.indicator 1 p.2 := by
    refine Measurable.mul (by fun_prop) ?_
    exact (measurable_const.indicator hC.measurableSet).comp measurable_snd
  have e : ∀ z : Coord 4, {z : Coord 4 | spacePart z ∈ C}.indicator
      (fun z => ENNReal.ofReal (Real.exp (-δ * |z 0|))) z =
        ENNReal.ofReal (Real.exp (-δ * |z 0|)) * C.indicator 1 (spacePart z) := fun z => by
    by_cases hz : spacePart z ∈ C <;> simp [indicator, hz]
  have hS : MeasurableSet {z : Coord 4 | spacePart z ∈ C} :=
    measurePreserving_timeSpace.measurable.snd hC.measurableSet
  rw [← lintegral_indicator hS]
  simp only [e]
  rw [measurePreserving_timeSpace.lintegral_comp hm]
  refine (lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Coord 3)))
    (f := fun t => ENNReal.ofReal (Real.exp (-δ * |t|))) (g := C.indicator 1) (by fun_prop)
    (measurable_const.indicator hC.measurableSet).aemeasurable).trans_lt ?_
  rw [lintegral_indicator_one hC.measurableSet]
  exact ENNReal.mul_lt_top hi.lintegral_lt_top hC.measure_lt_top

variable {F : Type*} [NormedAddCommGroup F]

/-- Functions on a half cylinder that are bounded by a decaying exponential and vanish before later
and later times tend to zero in square mean. -/
theorem tendsto_lintegral_of_norm_le {ι : Type*} {l : Filter ι} {δ c : ℝ} (hδ : 0 < δ)
    {Z : Set (Coord 4)} {C : Set (Coord 3)} (hC : IsCompact C) (hZ : ∀ z ∈ Z, spacePart z ∈ C)
    {w : ι → Coord 4 → F} {N : ι → ℝ} (hN : Tendsto N l atTop)
    (h : ∀ n, ∀ z ∈ Z, ‖w n z‖ ≤ c * Real.exp (-δ * |z 0|))
    (h0 : ∀ n, ∀ z ∈ Z, |z 0| < N n → w n z = 0) :
    Tendsto (fun n => ∫⁻ z in Z, ‖w n z‖ₑ ^ 2) l (𝓝 0) := by
  set I := ∫⁻ z in {z : Coord 4 | spacePart z ∈ C}, ENNReal.ofReal (Real.exp (-δ * |z 0|)) with hI
  have hI' : I ≠ ⊤ := (lintegral_exp_lt_top hδ hC).ne
  have hb : ∀ n, ∫⁻ z in Z, ‖w n z‖ₑ ^ 2 ≤ ENNReal.ofReal (c ^ 2 * Real.exp (-δ * N n)) * I := by
    intro n
    rw [hI, ← lintegral_const_mul _ (by fun_prop)]
    refine (setLIntegral_mono (by fun_prop) fun z hz => ?_).trans (lintegral_mono_set hZ)
    rcases lt_or_ge |z 0| (N n) with hlt | hle
    · rw [h0 n z hz hlt]
      simp
    · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (h n z hz) 2).trans ?_)
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (sq_nonneg c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
  have h1 : Tendsto (fun n => ENNReal.ofReal (c ^ 2 * Real.exp (-δ * N n))) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero, ← mul_zero (c ^ 2)]
    refine ENNReal.tendsto_ofReal (Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_))
    exact (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hδ)).2 hN
  simpa using ENNReal.Tendsto.mul_const h1 (b := I) (Or.inr hI')

variable [NormedSpace ℝ F]

theorem timeCons_spacePart (z : Coord 4) : timeCons (z 0) (spacePart z) = z :=
  PiLp.ext fun k => by cases k using Fin.cases <;> rfl

theorem spacePart_timeCons (t : ℝ) (x : Coord 3) : spacePart (timeCons t x) = x :=
  PiLp.ext fun _ => rfl

/-- The time and the place of a point, as a linear map. -/
def timeSpaceCLM : Coord 4 →L[ℝ] ℝ × Coord 3 :=
  LinearMap.mkContinuous
    { toFun := fun z => (z 0, spacePart z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun z => by
    rw [one_mul]
    refine norm_prod_le_iff.2 ⟨PiLp.norm_apply_le z 0, ?_⟩
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_succ (n := 3)]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_timeSpaceCLM_le : ‖timeSpaceCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Over an end the cuts at later and later times of a function that decays exponentially in the
weight are a Cauchy sequence. -/
theorem tendsto_normSq_end {T T' : Set ℝ} (hT : IsOpen T) (hT' : T' ⊆ T) {U C : Set (Coord 3)}
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) {v : Coord 4 → F}
    (hv : ContDiffOn ℝ ∞ v {z | z 0 ∈ T ∧ spacePart z ∈ U}) {ε μ : ℝ} (hμ : 0 < μ)
    (hd : ∀ j : ℕ, ∃ c : ℝ, ∀ p ∈ T' ×ˢ C, ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 =>
      Real.exp (ε * q.1) • v (timeCons q.1 q.2)) p‖ ≤ c * Real.exp (-μ * |p.1|))
    {w : ℕ × ℕ → Coord 4 → F} (hw : ∀ n, ∀ z : Coord 4, z 0 ∈ T → spacePart z ∈ U →
      w n z = (timeCut (z 0 / (n.1 + 2)) - timeCut (z 0 / (n.2 + 2))) • v z) (k : ℕ) :
    Tendsto (fun n => normSq ε k {z | z 0 ∈ T' ∧ spacePart z ∈ C} (w n)) atTop (𝓝 0) := by
  have hΩ : IsOpen (T ×ˢ U) := hT.prod hU
  have hΩ' : IsOpen (timeSpaceCLM ⁻¹' (T ×ˢ U)) := hΩ.preimage timeSpaceCLM.continuous
  let a (n : ℕ × ℕ) (q : ℝ × Coord 3) : ℝ :=
    timeCut (q.1 / (n.1 + 2)) - timeCut (q.1 / (n.2 + 2))
  let f (q : ℝ × Coord 3) : F := Real.exp (ε * q.1) • v (timeCons q.1 q.2)
  have hcut (n : ℕ) : ContDiff ℝ ∞ fun q : ℝ × Coord 3 => timeCut (q.1 / (n + 2)) :=
    contDiff_timeCut.comp (contDiff_fst.div_const _)
  have ha (n : ℕ × ℕ) : ContDiff ℝ ∞ (a n) := (hcut n.1).sub (hcut n.2)
  have hf : ContDiffOn ℝ ∞ f (T ×ˢ U) := by
    refine ContDiffOn.smul (f := fun q : ℝ × Coord 3 => Real.exp (ε * q.1)) (by fun_prop) ?_
    refine hv.comp (t := {z | z 0 ∈ T ∧ spacePart z ∈ U}) (f := fun q : ℝ × Coord 3 =>
      timeCons q.1 q.2) ?_ fun q hq => ⟨hq.1, (spacePart_timeCons q.1 q.2).symm ▸ hq.2⟩
    refine (contDiff_euclidean.2 fun k => ?_).contDiffOn
    cases k using Fin.cases <;> simp [timeCons] <;> fun_prop
  have ha' (j : ℕ) : ∃ c : ℝ, ∀ (n : ℕ × ℕ) (p : ℝ × Coord 3),
      ‖iteratedFDeriv ℝ j (a n) p‖ ≤ c * 1 := by
    obtain ⟨c, hc⟩ := InstantonFloer.Admissible.exists_norm_iteratedFDeriv_timeCut_le j
    have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have hc' (n : ℕ) (p : ℝ × Coord 3) :
        ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 => timeCut (q.1 / (n + 2))) p‖ ≤ c := by
      have := hc (n + 1) p
      rwa [show ((n + 1 : ℕ) : ℝ) + 1 = n + 2 by push_cast; ring] at this
    refine ⟨c + c, fun n p => ?_⟩
    rw [mul_one]
    have e := iteratedFDeriv_sub_apply (x := p) (((hcut n.1).of_le hj).contDiffAt)
      (((hcut n.2).of_le hj).contDiffAt)
    exact (congrArg norm e).trans_le ((norm_sub_le _ _).trans (add_le_add (hc' _ _) (hc' _ _)))
  have he (n : ℕ × ℕ) : EqOn (fun y : Coord 4 => Real.exp (ε * y 0) • w n y)
      ((fun q => a n q • f q) ∘ timeSpaceCLM) (timeSpaceCLM ⁻¹' (T ×ˢ U)) := fun y hy => by
    show Real.exp (ε * y 0) • w n y = a n (y 0, spacePart y) • f (y 0, spacePart y)
    rw [hw n y hy.1 hy.2]
    simp only [a, f, timeCons_spacePart]
    rw [smul_comm]
  simp only [normSq]
  rw [← Finset.sum_const_zero (s := Finset.range (k + 1)) (M := ENNReal)]
  refine tendsto_finsetSum _ fun j _ => ?_
  obtain ⟨c, hc⟩ := InstantonFloer.Admissible.exists_bound_smul ha (r := fun _ => 1)
    (s := fun t => Real.exp (-μ * |t|)) (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le) ha' hΩ
    (prod_mono hT' hCU) hf hd j
  refine tendsto_lintegral_of_norm_le (c := c) hμ hC (fun z hz => hz.2)
    (N := fun n : ℕ × ℕ => (min n.1 n.2 : ℕ)) ?_ (fun n z hz => ?_) fun n z hz hn => ?_
  · refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun m => ?_)
    filter_upwards [eventually_ge_atTop (m, m)] with n hn
    exact le_min hn.1 hn.2
  · have hz' : z ∈ timeSpaceCLM ⁻¹' (T ×ˢ U) := ⟨hT' hz.1, hCU hz.2⟩
    have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    rw [(((he n).eventuallyEq_of_mem (hΩ'.mem_nhds hz')).iteratedFDeriv ℝ j).eq_of_nhds]
    have h := timeSpaceCLM.iteratedFDerivWithin_comp_right ((ha n).contDiffOn.smul hf)
      hΩ.uniqueDiffOn hΩ'.uniqueDiffOn hz' hj
    rw [iteratedFDerivWithin_of_isOpen _ hΩ' hz', iteratedFDerivWithin_of_isOpen _ hΩ hz'] at h
    refine (congrArg norm h).trans_le
      ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => norm_timeSpaceCLM_le)).trans ?_
    exact (hc n _ ⟨hz.1, hz.2⟩).trans_eq (by rw [one_mul]; rfl)
  · have h : (fun y : Coord 4 => Real.exp (ε * y 0) • w n y) =ᶠ[𝓝 z] fun _ => 0 := by
      have hz' : z ∈ timeSpaceCLM ⁻¹' (T ×ˢ U) := ⟨hT' hz.1, hCU hz.2⟩
      have h1 : ∀ᶠ y : Coord 4 in 𝓝 z, |y 0| < (min n.1 n.2 : ℕ) :=
        ((PiLp.continuous_apply 2 _ 0).abs.tendsto z).eventually_lt_const hn
      filter_upwards [h1, hΩ'.mem_nhds hz'] with y hy hyΩ
      have h2 (m : ℕ) (hm : min n.1 n.2 ≤ m) : timeCut (y 0 / (m + 2)) = 1 := timeCut_eq_one <| by
        have : ((min n.1 n.2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 2), div_le_one (by positivity)]
        linarith
      rw [hw n y hyΩ.1 hyΩ.2, h2 _ (min_le_left _ _), h2 _ (min_le_right _ _), sub_self, zero_smul,
        smul_zero]
    rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl

/-! ### Cut-off functions on a cobordism -/

variable {M M' W : Type}

/-- On the end the time is the coordinate of the line, tapered near the compact part. -/
theorem endTime_collar {collar : ℝ × M → W} {T : Set ℝ} (h : InjOn collar (T ×ˢ univ)) {t : ℝ}
    (ht : t ∈ T) (y : M) :
    endTime collar T (collar (t, y)) = t * Real.smoothTransition (|t| - 1) := by
  have hm : collar (t, y) ∈ collar '' (T ×ˢ univ) := mem_image_of_mem _ (mk_mem_prod ht trivial)
  rw [endTime, dif_pos hm, h hm.choose_spec.1 (mk_mem_prod ht trivial) hm.choose_spec.2]

/-- Off the end the time is zero. -/
theorem endTime_of_notMem {collar : ℝ × M → W} {T : Set ℝ} {m : W} (h : m ∉ collar '' (T ×ˢ univ)) :
    endTime collar T m = 0 :=
  dif_neg h

/-- The function that is `1` up to the distance `n + 2` on the ends and vanishes far out. -/
def endCut (collar : ℝ × M → W) (collar' : ℝ × M' → W) (n : ℕ) (m : W) : ℝ :=
  timeCut ((endTime collar (Iio (-1)) m + endTime collar' (Ioi 1) m) / (n + 2))

/-- The function of the tapered time is that of the time. -/
theorem timeCut_taper (n : ℕ) (t : ℝ) :
    timeCut (t * Real.smoothTransition (|t| - 1) / (n + 2)) = timeCut (t / (n + 2)) := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  rcases le_total |t| 2 with h | h
  · have h1 : |t / (n + 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn, div_le_one hn]
      linarith [n.cast_nonneg (α := ℝ)]
    rw [timeCut_eq_one h1, mul_div_right_comm, timeCut_eq_one]
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_one₀ h1 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

section Cut

variable [TopologicalSpace W] {collar : ℝ × M → W} {collar' : ℝ × M' → W} {n : ℕ}
  (hE : CobordismData.IsEndPair collar collar')
include hE

/-- On the first end the cut-off function is a function of the time. -/
theorem endCut_left (h : InjOn collar (Iio (-1) ×ˢ univ)) {t : ℝ} (ht : t < -1) (y : M) :
    endCut collar collar' n (collar (t, y)) = timeCut (t / (n + 2)) := by
  rw [endCut, endTime_collar h ht, endTime_of_notMem (disjoint_left.1 hE.1
    (mem_image_of_mem _ (mk_mem_prod ht trivial))), add_zero, timeCut_taper]

/-- On the second end too. -/
theorem endCut_right (h : InjOn collar' (Ioi 1 ×ˢ univ)) {t : ℝ} (ht : 1 < t) (y : M') :
    endCut collar collar' n (collar' (t, y)) = timeCut (t / (n + 2)) := by
  rw [endCut, endTime_collar h ht, endTime_of_notMem (disjoint_right.1 hE.1
    (mem_image_of_mem _ (mk_mem_prod ht trivial))), zero_add, timeCut_taper]

/-- It is one where the times are at most `n + 2`. -/
theorem endCut_eq_one (h : InjOn collar (Iio (-1) ×ˢ univ)) (h' : InjOn collar' (Ioi 1 ×ˢ univ))
    {m : W} (hm : m ∉ collar '' (Iic (-(n + 2 : ℝ)) ×ˢ univ))
    (hm' : m ∉ collar' '' (Ici (n + 2 : ℝ) ×ˢ univ)) : endCut collar collar' n m = 1 := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  by_cases h1 : m ∈ collar '' (Iio (-1) ×ˢ univ)
  · obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := h1
    have h2 : -(n + 2 : ℝ) < t := not_le.1 fun h => hm ⟨(t, y), ⟨h, trivial⟩, rfl⟩
    rw [endCut_left hE h ht, timeCut_eq_one]
    rw [abs_div, abs_of_pos hn, div_le_one hn, abs_of_neg (lt_trans ht (by norm_num))]
    linarith
  by_cases h2 : m ∈ collar' '' (Ioi 1 ×ˢ univ)
  · obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := h2
    have h3 : t < n + 2 := not_le.1 fun h => hm' ⟨(t, y), ⟨h, trivial⟩, rfl⟩
    rw [endCut_right hE h' ht, timeCut_eq_one]
    rw [abs_div, abs_of_pos hn, div_le_one hn, abs_of_pos (lt_trans (by norm_num) ht)]
    exact h3.le
  · rw [endCut, endTime_of_notMem h1, endTime_of_notMem h2, add_zero, zero_div, timeCut_eq_one]
    simp

/-- The cut-off functions are one on a compact set from some place on. -/
theorem eventually_endCut_eq_one (h : InjOn collar (Iio (-1) ×ˢ univ))
    (h' : InjOn collar' (Ioi 1 ×ˢ univ)) {C : Set W} (hC : IsCompact C) :
    ∀ᶠ n in atTop, ∀ m ∈ C, endCut collar collar' n m = 1 := by
  let L (n : ℕ) : Set W :=
    collar '' (Iic (-(n + 2 : ℝ)) ×ˢ univ) ∪ collar' '' (Ici (n + 2 : ℝ) ×ˢ univ)
  have hL : Antitone L := fun a b hab => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    refine union_subset_union (image_mono (prod_mono_left (Iic_subset_Iic.2 (by linarith))))
      (image_mono (prod_mono_left (Ici_subset_Ici.2 (by linarith))))
  have hcl (n : ℕ) : IsClosed (L n) := by
    have := n.cast_nonneg (α := ℝ)
    exact (hE.2.2.1 _ (by linarith)).union (hE.2.2.2 _ (by linarith))
  have hend (k : ℕ) {m : W} (hm : m ∈ L k) :
      (∃ t < (-1 : ℝ), ∃ y, collar (t, y) = m ∧ k ≤ |t|) ∨
        ∃ t > (1 : ℝ), ∃ y, collar' (t, y) = m ∧ k ≤ |t| := by
    have hk := k.cast_nonneg (α := ℝ)
    rcases hm with ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ | ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
    · have ht := mem_Iic.1 ht
      exact .inl ⟨t, by linarith, y, rfl, le_abs.2 (.inr (by linarith))⟩
    · have ht := mem_Ici.1 ht
      exact .inr ⟨t, by linarith, y, rfl, le_abs.2 (.inl (by linarith))⟩
  have hempty : C ∩ ⋂ n, L n = ∅ := by
    refine eq_empty_of_forall_notMem fun m hm => ?_
    have hm := mem_iInter.1 hm.2
    rcases hend 0 (hm 0) with ⟨t, ht, y, rfl, -⟩ | ⟨t, ht, y, rfl, -⟩ <;>
      obtain ⟨k, hk⟩ := exists_nat_gt |t| <;>
      rcases hend k (hm k) with ⟨s, hs, z, he, hsk⟩ | ⟨s, hs, z, he, hsk⟩
    · obtain rfl : s = t :=
        congrArg Prod.fst (h (mk_mem_prod hs trivial) (mk_mem_prod ht trivial) he)
      exact hk.not_ge hsk
    · exact disjoint_left.1 hE.1 ⟨(t, y), ⟨ht, trivial⟩, rfl⟩ ⟨(s, z), ⟨hs, trivial⟩, he⟩
    · exact disjoint_left.1 hE.1 ⟨(s, z), ⟨hs, trivial⟩, he⟩ ⟨(t, y), ⟨ht, trivial⟩, rfl⟩
    · obtain rfl : s = t :=
        congrArg Prod.fst (h' (mk_mem_prod hs trivial) (mk_mem_prod ht trivial) he)
      exact hk.not_ge hsk
  obtain ⟨n, hn⟩ := hC.elim_directed_family_closed L hcl hempty hL.directed_ge
  filter_upwards [eventually_ge_atTop n] with k hk m hm
  have h1 : m ∉ L k := fun h => (hn ▸ mem_inter hm (hL hk h) : m ∈ (∅ : Set W))
  exact endCut_eq_one hE h h' (fun h => h1 (.inl h)) fun h => h1 (.inr h)

end Cut

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
  {g : BifoldMetric A} {S : Set M} {S' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W}

/-- The product charts of an end at their points. -/
theorem CylindricalEnd.chart_eq {T : Set ℝ} (e : CylindricalEnd g g₃ collar T) {i : A₃.Index}
    {z : Coord 4} (hz : z ∈ A.domain (e.index i)) :
    z 0 ∈ T ∧ A.chart (e.index i) z = collar (z 0, A₃.chart i (spacePart z)) := by
  rw [e.domain_index] at hz
  exact ⟨hz.1, by rw [← e.chart_index i _ hz.1 _ hz.2, timeCons_spacePart]⟩

/-- A smooth function of the time on an end is smooth in the charts. -/
theorem contDiffAt_of_time {T : Set ℝ} (e : CylindricalEnd g g₃ collar T) {f : W → ℝ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hf : ∀ t ∈ T, ∀ y, f (collar (t, y)) = η t) {i : A.Index} {z : Coord 4}
    (hz : z ∈ A.domain i) (hm : A.chart i z ∈ collar '' (T ×ˢ univ)) :
    ContDiffAt ℝ ∞ (fun y => f (A.chart i y)) z := by
  obtain ⟨⟨t, y⟩, ⟨ht, -⟩, h⟩ := hm
  obtain ⟨j, x, hx, rfl⟩ := A₃.exists_chart y
  have hz' : timeCons t x ∈ A.domain (e.index j) := by
    rw [e.domain_index]
    exact ⟨ht, (spacePart_timeCons t x).symm ▸ hx⟩
  obtain ⟨U, ψ, hU, hzU, -, -, hψ, hs, hl⟩ := A.exists_lift i (e.index j) z hz _ hz'
    (h.symm.trans (e.chart_index j t ht x hx).symm)
  have h1 : ContDiffAt ℝ ∞ (fun r => η (ψ r 0)) z :=
    hη.contDiffAt.comp z ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 4))).contDiffAt.comp z
      (hs.contDiffAt (hU.mem_nhds hzU)))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hzU] with r hr
  obtain ⟨h2, h3⟩ := e.chart_eq (hψ hr)
  rw [← hl r hr, h3, hf _ h2]

/-! ### Functions times forms -/

section Functions

variable {P : BifoldBundle A} {f : W → ℝ}
  (hf : ∀ i, ContDiffOn ℝ ∞ (fun z => f (A.chart i z)) (A.domain i))
include hf

set_option maxSynthPendingDepth 3 in
/-- A smooth function times a section is a section. -/
theorem isZeroForm_smul {u : FrameZeroForm A} (hu : P.IsZeroForm u) :
    P.IsZeroForm fun i z => f (A.chart i z) • u i z := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine ⟨fun i => (hf i).smul (h1 i), fun i z hz => ?_, fun i z => ?_,
    fun i j U ψ hl r hr hr' => ?_⟩
  · simp only [h2 i z hz, smul_zero]
  · simp only [star_smul, star_trivial, h3 i z, smul_neg]
  · simp only [hl.2.2.2.2 r hr, smul_mul_assoc, mul_smul_comm, h4 i j U ψ hl r hr hr']

set_option maxSynthPendingDepth 3 in
/-- A smooth function times a 1-form is a 1-form. -/
theorem isOneForm_smul {u : FrameOneForm A} (hu : P.IsOneForm u) :
    P.IsOneForm fun i z => f (A.chart i z) • u i z := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine ⟨fun i μ => (hf i).smul (h1 i μ), fun i z hz => ?_, fun i z μ => ?_,
    fun i j U ψ hl r hr hr' μ => ?_⟩
  · simp only [h2 i z hz, smul_zero]
  · simp only [Pi.smul_apply, star_smul, star_trivial, h3 i z, smul_neg]
  · simp only [hl.2.2.2.2 r hr, Pi.smul_apply, mul_smul_comm, ← h4 i j U ψ hl r hr hr' μ]
    simp only [smul_comm _ (f (A.chart i r)), ← Finset.smul_sum, smul_mul_assoc]

set_option maxSynthPendingDepth 3 in
/-- A smooth function times a 2-form is a 2-form. -/
theorem isTwoForm_smul {u : FrameTwoForm A} (hu : P.IsTwoForm u) :
    P.IsTwoForm fun i z => f (A.chart i z) • u i z := by
  obtain ⟨h1, h2, h3, h5, h4⟩ := hu
  refine ⟨fun i μ ν => (hf i).smul (h1 i μ ν), fun i z hz => ?_, fun i z μ ν => ?_,
    fun i z μ ν => ?_, fun i j U ψ hl r hr hr' μ ν => ?_⟩
  · simp only [h2 i z hz, smul_zero]
  · simp only [Pi.smul_apply, star_smul, star_trivial, h3 i z, smul_neg]
  · simp only [Pi.smul_apply, h5 i z μ ν, smul_neg]
  · simp only [hl.2.2.2.2 r hr, Pi.smul_apply, mul_smul_comm, ← h4 i j U ψ hl r hr hr' μ ν]
    simp only [smul_comm _ (f (A.chart i r)), ← Finset.smul_sum, smul_mul_assoc]

end Functions

set_option maxSynthPendingDepth 3 in
/-- The self-dual part of a multiple. -/
theorem selfDual_smul (r : ℝ) {β γ : FrameTwoForm A} {i : A.Index} {z : Coord 4}
    (h : γ i z = r • β i z) (μ ν : Fin 4) : selfDual g γ i z μ ν = r • selfDual g β i z μ ν := by
  simp only [selfDual, h, Pi.smul_apply, smul_add, Finset.smul_sum, smul_comm _ r]

/-! ### Sections that decay on the ends -/

/-- Multiplied by `exp (ε t)` the section `v` decays exponentially with all derivatives, over the
times in `T'` of the end and the compact parts of the charts of its slice. -/
def CylindricalEnd.Decays {T : Set ℝ} (e : CylindricalEnd g g₃ collar T) (T' : Set ℝ) (ε : ℝ)
    (v : A.Index → Coord 4 → F) : Prop :=
  ∀ i, ∀ C ⊆ A₃.domain i, IsCompact C → ∃ μ > 0, ∀ j : ℕ, ∃ c : ℝ, ∀ p ∈ T' ×ˢ C,
    ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 =>
      Real.exp (ε * q.1) • v (e.index i) (timeCons q.1 q.2)) p‖ ≤ c * Real.exp (-μ * |p.1|)

variable (e : CylindricalEnd g g₃ collar (Iio (-1))) (e' : CylindricalEnd g g₃' collar' (Ioi 1))
  (hE : CobordismData.IsEndPair collar collar')
include e e' hE

/-- The cut-off functions are smooth in the charts. -/
theorem contDiffOn_endCut (n : ℕ) (i : A.Index) :
    ContDiffOn ℝ ∞ (fun z => endCut collar collar' n (A.chart i z)) (A.domain i) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have hη : ContDiff ℝ ∞ fun t : ℝ => timeCut (t / (n + 2)) :=
    contDiff_timeCut.comp (contDiff_id.div_const _)
  by_cases h1 : A.chart i z ∈ collar '' (Iio (-1) ×ˢ univ)
  · exact contDiffAt_of_time e hη (fun t ht y => endCut_left hE e.injOn ht y) hz h1
  by_cases h2 : A.chart i z ∈ collar' '' (Ioi 1 ×ˢ univ)
  · exact contDiffAt_of_time e' hη (fun t ht y => endCut_right hE e'.injOn ht y) hz h2
  have hO : IsOpen (collar '' (Iic (-2) ×ˢ univ) ∪ collar' '' (Ici 2 ×ˢ univ))ᶜ :=
    ((hE.2.2.1 _ (by norm_num)).union (hE.2.2.2 _ (by norm_num))).isOpen_compl
  have hzO : A.chart i z ∈ (collar '' (Iic (-2) ×ˢ univ) ∪ collar' '' (Ici 2 ×ˢ univ))ᶜ := by
    rintro (h | h)
    · exact h1 (image_mono (prod_mono_left (Iic_subset_Iio.2 (by norm_num))) h)
    · exact h2 (image_mono (prod_mono_left (Ici_subset_Ioi.2 (by norm_num))) h)
  refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
  have hc := (A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hz)
  filter_upwards [hc.eventually (hO.mem_nhds hzO)] with r hr
  have hn := n.cast_nonneg (α := ℝ)
  exact endCut_eq_one hE e.injOn e'.injOn
    (fun h => hr (.inl (image_mono (prod_mono_left (Iic_subset_Iic.2 (by linarith))) h)))
    fun h => hr (.inr (image_mono (prod_mono_left (Ici_subset_Ici.2 (by linarith))) h))

/-- A section cut off on the ends has compact support. -/
theorem isCompactlySupported_endCut [CompactSpace M] [CompactSpace M'] (n : ℕ)
    (v : A.Index → Coord 4 → F) :
    IsCompactlySupported fun i z => endCut collar collar' n (A.chart i z) • v i z := by
  have h1 : IsCompact (collar '' (Icc (-(2 * (n + 2) : ℝ)) (-2) ×ˢ (univ : Set M))) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      ((GaugeAnalysis.Excision.continuousOn_collar e).mono (prod_mono_left fun t ht => by
        exact lt_of_le_of_lt ht.2 (by norm_num)))
  have h2 : IsCompact (collar' '' (Icc 2 (2 * (n + 2) : ℝ) ×ˢ (univ : Set M'))) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      ((GaugeAnalysis.Excision.continuousOn_collar e').mono (prod_mono_left fun t ht => by
        exact lt_of_lt_of_le (by norm_num) ht.1))
  refine ⟨_, (hE.2.1.union h1).union h2, fun i z hz hm => ?_⟩
  have hn : (0 : ℝ) < n + 2 := by positivity
  suffices endCut collar collar' n (A.chart i z) = 0 by
    show endCut collar collar' n (A.chart i z) • v i z = 0
    rw [this, zero_smul]
  obtain ⟨hm, hr⟩ := not_or.1 hm
  obtain ⟨hm, hl⟩ := not_or.1 hm
  obtain ⟨⟨t, y⟩, ⟨ht, -⟩, h⟩ | ⟨⟨t, y⟩, ⟨ht, -⟩, h⟩ := not_not.1 hm
  · have ht := mem_Iio.1 ht
    have h3 : t < -(2 * (n + 2)) := not_le.1 fun h3 => hl ⟨(t, y), ⟨⟨h3, ht.le⟩, trivial⟩, h⟩
    rw [← h, endCut_left hE e.injOn (by linarith), timeCut_eq_zero]
    rw [abs_div, abs_of_pos hn, le_div_iff₀ hn, abs_of_neg (by linarith)]
    linarith
  · have ht := mem_Ioi.1 ht
    have h3 : 2 * (n + 2) < t := not_le.1 fun h3 => hr ⟨(t, y), ⟨⟨ht.le, h3⟩, trivial⟩, h⟩
    rw [← h, endCut_right hE e'.injOn (by linarith), timeCut_eq_zero]
    rw [abs_div, abs_of_pos hn, le_div_iff₀ hn, abs_of_pos (by linarith)]
    exact h3.le

/-- A smooth section that decays exponentially in the weight at both ends is the limit of its cuts
at later and later times. -/
theorem tendsToIn_endCut {v : A.Index → Coord 4 → F}
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (A.domain i)) {ε : ℝ}
    (hl : e.Decays (Iic (-2)) ε v) (hr : e'.Decays (Ici 2) ε v)
    (k : ℕ) : TendsToIn e e' ε k
      (fun n i z => endCut collar collar' n (A.chart i z) • v i z) v := by
  refine ⟨fun i z => ?_, fun i C hCA hC => ?_, fun i C hCA hC => ?_, fun i C hCA hC => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_endCut_eq_one hE e.injOn e'.injOn
      (isCompact_singleton (x := A.chart i z))] with n hn
    rw [hn _ (mem_singleton _), one_smul]
  · obtain ⟨C', hC', hCC', hCA'⟩ := exists_compact_between hC (A.isOpen_domain i) hCA
    have h1 := eventually_endCut_eq_one hE e.injOn e'.injOn
      (hC'.image_of_continuousOn ((A.continuousOn_chart i).mono hCA'))
    refine tendsto_const_nhds.congr' ?_
    have h2 := (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))).eventually h1
    have h3 := (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))).eventually h1
    rw [prod_atTop_atTop_eq] at h2 h3
    filter_upwards [h2, h3] with n hn hm
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    refine setLIntegral_eq_zero hC.measurableSet fun z hz => ?_
    have h4 : (fun y : Coord 4 => Real.exp (0 * y 0) •
        ((fun z => endCut collar collar' n.1 (A.chart i z) • v i z) -
          fun z => endCut collar collar' n.2 (A.chart i z) • v i z) y) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [mem_interior_iff_mem_nhds.1 (hCC' hz)] with y hy
      simp [hn _ (mem_image_of_mem _ hy), hm _ (mem_image_of_mem _ hy)]
    show ‖iteratedFDeriv ℝ j _ z‖ₑ ^ 2 = 0
    rw [(h4.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp
  · obtain ⟨μ, hμ, hd⟩ := hl i C hCA hC
    refine tendsto_normSq_end isOpen_Iio (Iic_subset_Iio.2 (by norm_num)) (A₃.isOpen_domain i) hC
      hCA (v := v (e.index i)) (e.domain_index i ▸ hv _) hμ hd (fun n z ht hz => ?_) k
    have h := e.chart_eq (i := i) (z := z) (by rw [e.domain_index]; exact ⟨ht, hz⟩)
    simp only [Pi.sub_apply, h.2, endCut_left hE e.injOn ht, sub_smul]
  · obtain ⟨μ, hμ, hd⟩ := hr i C hCA hC
    refine tendsto_normSq_end isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num)) (A₃'.isOpen_domain i) hC
      hCA (v := v (e'.index i)) (e'.domain_index i ▸ hv _) hμ hd (fun n z ht hz => ?_) k
    have h := e'.chart_eq (i := i) (z := z) (by rw [e'.domain_index]; exact ⟨ht, hz⟩)
    simp only [Pi.sub_apply, h.2, endCut_right hE e'.injOn ht, sub_smul]

variable [CompactSpace M] [CompactSpace M'] {P : BifoldBundle A} {ε : ℝ}

/-- A smooth 1-form that decays exponentially in the weight at both ends lies in the weighted
Sobolev space of 1-forms. -/
theorem mem_weightedForms_of_decays {v : FrameOneForm A} (hv : P.IsOneForm v)
    (hl : e.Decays (Iic (-2)) ε v) (hr : e'.Decays (Ici 2) ε v) : v ∈ weightedForms e e' P ε :=
  ⟨fun n i z => endCut collar collar' n (A.chart i z) • v i z, fun n =>
    ⟨isOneForm_smul (contDiffOn_endCut e e' hE n) hv, isCompactlySupported_endCut e e' hE n v⟩,
    tendsToIn_endCut e e' hE (contDiffOn_of_isOneForm hv) hl hr 5⟩

/-- A smooth self-dual pair that decays exponentially in the weight at both ends lies in the
weighted Sobolev space of pairs. -/
theorem mem_weightedValues_of_decays {v : FrameZeroForm A × FrameTwoForm A} (hv : P.IsZeroForm v.1)
    (hv' : P.IsTwoForm v.2)
    (hs : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν)
    (hl : e.Decays (Iic (-2)) ε (valueAt v)) (hr : e'.Decays (Ici 2) ε (valueAt v)) :
    v ∈ weightedValues e e' P ε :=
  ⟨fun n => (fun i z => endCut collar collar' n (A.chart i z) • v.1 i z,
      fun i z => endCut collar collar' n (A.chart i z) • v.2 i z), fun n =>
    ⟨isZeroForm_smul (contDiffOn_endCut e e' hE n) hv,
      isTwoForm_smul (contDiffOn_endCut e e' hE n) hv', fun i z hz μ ν => by
        rw [selfDual_smul (β := v.2) _ rfl, hs i z hz]
        rfl, isCompactlySupported_endCut e e' hE n (valueAt v)⟩,
    tendsToIn_endCut e e' hE (contDiffOn_valueAt hv hv') hl hr 4⟩

end FarTopology.Excision

end
