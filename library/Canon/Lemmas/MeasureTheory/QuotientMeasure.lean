/-
Measures of quotients by countably many partial maps which keep the measure.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Measures of quotients

Let the points of `N` over one point of `X` be matched by countably many partial homeomorphisms
which keep the measure `ν` of `N`.  Choose one point over each point of `X`; then `X` has the
measure of the set of the chosen points.  It does not depend on the choice: an integral over `N` is
the integral over `X` of the sums over the fibres.

## Main results

* `MeasureTheory.lintegral_eq_lintegral_tsum_fiber`: integrals over the fibres.
* `MeasureTheory.map_withDensity_eq_of_tsum_fiber`: the measure of `X` is the image of `ν` times any
  density with sum `1` over the fibres.
* `MeasureTheory.map_restrict_eq_smul`: sets which meet the fibres in `m` points.
-/

open MeasureTheory Set Function
open scoped ENNReal

namespace MeasureTheory

section Section

variable {N X : Type*} [MeasurableSpace N] [MeasurableEq N] [MeasurableSpace X] {p : N → X}
  {s : X → N}

/-- The points which are chosen over their images form a measurable set. -/
theorem measurableSet_range_of_section (hp : Measurable p) (hs : Measurable s)
    (hps : ∀ x, p (s x) = x) : MeasurableSet (range s) := by
  have h : range s = {y | s (p y) = y} :=
    Set.ext fun y => ⟨fun ⟨x, hx⟩ => (congrArg s ((congrArg p hx).symm.trans (hps x))).trans hx,
      fun h => ⟨p y, h⟩⟩
  rw [h]
  exact measurableSet_eq_fun (hs.comp hp) measurable_id

end Section

variable {N X : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N] [MeasurableEq N]
  [MeasurableSpace X] {ν : Measure N} {p : N → X} {s : X → N} {S : Set X}

private theorem lintegral_eq_of_nat {c : ℕ → OpenPartialHomeomorph N N} (hp : Measurable p)
    (hs : Measurable s) (hps : ∀ x, p (s x) = x) (hS : MeasurableSet S) (h0 : ν (p ⁻¹' S) = 0)
    (hν : ∀ i, Measure.map (c i) (ν.restrict (c i).source) = ν.restrict (c i).target)
    (hpc : ∀ i, ∀ y ∈ (c i).source, p (c i y) = p y)
    (hex : ∀ y, p y ∉ S → ∃ i, s (p y) ∈ (c i).source ∧ c i (s (p y)) = y) {h : N → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y, h y ∂ν = ∫⁻ x, ∑' y : p ⁻¹' {x}, h y ∂(ν.restrict (range s)).map p := by
  classical
  have hR := measurableSet_range_of_section hp hs hps
  -- the points to which the `i`-th change carries a chosen point
  let E (i : ℕ) : Set N := (c i).target ∩ (c i).symm ⁻¹' range s
  have hE (i : ℕ) : MeasurableSet (E i) := by
    have h1 := (c i).open_target.measurableSet.subtype_image
      ((c i).continuousOn_symm.domRestrict.measurable hR)
    refine h1.congr (Set.ext fun y => ?_)
    simp [E, and_comm]
  have hcov {y : N} (hy : p y ∉ S) : ∃ i, y ∈ disjointed E i := by
    rw [← mem_iUnion, iUnion_disjointed]
    obtain ⟨i, h1, h2⟩ := hex y hy
    refine mem_iUnion.2 ⟨i, h2 ▸ (c i).map_source h1, p y, ?_⟩
    rw [← (c i).left_inv h1, h2]
  have hD (i : ℕ) : MeasurableSet (disjointed E i) := .disjointed hE i
  -- the functions on the quotient
  let G (i : ℕ) (z : N) : ℝ≥0∞ := (c i).source.indicator ((disjointed E i).indicator h ∘ c i) z
  have hG (i : ℕ) : Measurable (G i) := by
    have h1 : Measurable ((c i).source.piecewise (c i) id) :=
      (c i).continuousOn.measurable_piecewise continuousOn_id (c i).open_source.measurableSet
    have h2 : G i = (c i).source.indicator
        ((disjointed E i).indicator h ∘ (c i).source.piecewise (c i) id) := by
      funext z
      by_cases hz : z ∈ (c i).source <;> simp [G, hz]
    rw [h2]
    exact ((hh.indicator (hD i)).comp h1).indicator (c i).open_source.measurableSet
  have hGs (i : ℕ) : Measurable fun x => G i (s x) := (hG i).comp hs
  have h3 (i : ℕ) : ∫⁻ y in disjointed E i, h y ∂ν =
      ∫⁻ x, G i (s x) ∂(ν.restrict (range s)).map p := by
    have h1 : ∫⁻ y in range s, G i (s (p y)) ∂ν = ∫⁻ y in range s, G i y ∂ν :=
      setLIntegral_congr_fun hR fun y hy => by
        obtain ⟨x, rfl⟩ := hy
        exact congrArg (fun x => G i (s x)) (hps x)
    have h2 : (range s).indicator (G i) = G i := indicator_eq_self.2 fun z hz => by
      by_contra h0
      refine hz ?_
      by_cases h1 : z ∈ (c i).source
      · have h2 : c i z ∉ disjointed E i := fun h2 => by
          have h3 := (disjointed_subset E i h2).2
          rw [mem_preimage, (c i).left_inv h1] at h3
          exact h0 h3
        simp [G, h2]
      · simp [G, h1]
    have h4 := lintegral_map' (f := (disjointed E i).indicator h) (hh.indicator (hD i)).aemeasurable
      ((c i).continuousOn.aemeasurable (μ := ν) (c i).open_source.measurableSet)
    rw [hν, ← lintegral_indicator (c i).open_target.measurableSet, indicator_indicator,
      inter_eq_self_of_subset_right fun y hy => (disjointed_subset E i hy).1] at h4
    rw [lintegral_map (hGs i) hp, h1, ← lintegral_indicator hR, h2,
      lintegral_indicator (c i).open_source.measurableSet, ← lintegral_indicator (hD i)]
    exact h4
  have h4 {x : X} (hx : x ∉ S) : ∑' i, G i (s x) = ∑' y : p ⁻¹' {x}, h y := by
    choose k hk using fun y : p ⁻¹' {x} => hcov (y := y) ((show p y = x from y.2).symm ▸ hx)
    have hk' (y : p ⁻¹' {x}) : s x ∈ (c (k y)).source ∧ c (k y) (s x) = y := by
      obtain ⟨h1, x', hx'⟩ := disjointed_subset E _ (hk y)
      have h2 : (c (k y)).symm y = s x := by
        rw [← hx', ← hps x', hx', ← hpc _ _ ((c (k y)).map_target h1), (c (k y)).right_inv h1]
        exact congrArg s y.2
      exact ⟨h2 ▸ (c (k y)).map_target h1, by rw [← h2, (c (k y)).right_inv h1]⟩
    have hinj : Injective k := fun y z hyz => Subtype.ext
      ((hk' y).2.symm.trans ((congrArg (fun i => c i (s x)) hyz).trans (hk' z).2))
    rw [← hinj.tsum_eq]
    · exact tsum_congr fun y => by simp [G, (hk' y).1, (hk' y).2, hk]
    · intro i hi
      have h1 : s x ∈ (c i).source := by
        by_contra h1
        simp [G, h1] at hi
      have h2 : c i (s x) ∈ disjointed E i := by
        by_contra h2
        simp [G, h2] at hi
      refine ⟨⟨c i (s x), (hpc i _ h1).trans (hps x)⟩, ?_⟩
      by_contra h4
      exact disjoint_left.1 (disjoint_disjointed E h4) (hk _) h2
  have h5 : ∀ᵐ x ∂(ν.restrict (range s)).map p, x ∉ S := by
    refine measure_eq_zero_iff_ae_notMem.1 (le_antisymm ?_ zero_le)
    rw [Measure.map_apply hp hS, ← h0]
    exact Measure.restrict_apply_le _ _
  have h6 : ∀ᵐ y ∂ν, y ∈ ⋃ i, disjointed E i := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy using mem_iUnion.2 (hcov hy)
  calc ∫⁻ y, h y ∂ν = ∑' i, ∫⁻ y in disjointed E i, h y ∂ν := by
        rw [← lintegral_iUnion hD (disjoint_disjointed E),
          Measure.restrict_eq_self_of_ae_mem h6]
    _ = ∫⁻ x, ∑' i, G i (s x) ∂(ν.restrict (range s)).map p := by
        rw [lintegral_tsum fun i => (hGs i).aemeasurable]
        exact tsum_congr h3
    _ = _ := lintegral_congr_ae (h5.mono fun x hx => h4 hx)

variable {ι : Type*} [Countable ι] {c : ι → OpenPartialHomeomorph N N}

/-- **Integrals over the fibres.**  To integrate over `N`, sum over the fibres and integrate over
`X`.  The points over a set `S` may be left out if they are a null set. -/
theorem lintegral_eq_lintegral_tsum_fiber (hp : Measurable p) (hs : Measurable s)
    (hps : ∀ x, p (s x) = x) (hS : MeasurableSet S) (h0 : ν (p ⁻¹' S) = 0)
    (hν : ∀ i, Measure.map (c i) (ν.restrict (c i).source) = ν.restrict (c i).target)
    (hpc : ∀ i, ∀ y ∈ (c i).source, p (c i y) = p y)
    (hex : ∀ y, p y ∉ S → ∃ i, s (p y) ∈ (c i).source ∧ c i (s (p y)) = y) {h : N → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y, h y ∂ν = ∫⁻ x, ∑' y : p ⁻¹' {x}, h y ∂(ν.restrict (range s)).map p := by
  cases isEmpty_or_nonempty ι
  · have h1 : p ⁻¹' S = univ := eq_univ_of_forall fun y => by
      by_contra hy
      exact isEmptyElim (hex y hy).choose
    have h2 : ν = 0 := Measure.measure_univ_eq_zero.1 (h1 ▸ h0)
    simp [h2]
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    refine lintegral_eq_of_nat (c := fun k => c (g k)) hp hs hps hS h0 (fun k => hν _)
      (fun k => hpc _) (fun y hy => ?_) hh
    obtain ⟨i, hi⟩ := hex y hy
    obtain ⟨k, rfl⟩ := hg i
    exact ⟨k, hi⟩

/-- **The measure of the quotient** is the image of `ν` times any density with sum `1` over the
fibres. -/
theorem map_withDensity_eq_of_tsum_fiber (hp : Measurable p) (hs : Measurable s)
    (hps : ∀ x, p (s x) = x) (hS : MeasurableSet S) (h0 : ν (p ⁻¹' S) = 0)
    (hν : ∀ i, Measure.map (c i) (ν.restrict (c i).source) = ν.restrict (c i).target)
    (hpc : ∀ i, ∀ y ∈ (c i).source, p (c i y) = p y)
    (hex : ∀ y, p y ∉ S → ∃ i, s (p y) ∈ (c i).source ∧ c i (s (p y)) = y) {ρ : N → ℝ≥0∞}
    (hρ : Measurable ρ)
    (h1 : ∀ᵐ x ∂(ν.restrict (range s)).map p, ∑' y : p ⁻¹' {x}, ρ y = 1) :
    (ν.withDensity ρ).map p = (ν.restrict (range s)).map p := by
  ext B hB
  rw [Measure.map_apply hp hB, withDensity_apply _ (hp hB), ← lintegral_indicator (hp hB),
    lintegral_eq_lintegral_tsum_fiber hp hs hps hS h0 hν hpc hex (hρ.indicator (hp hB)),
    ← lintegral_indicator_one hB]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with x hx
  by_cases hxB : x ∈ B
  · rw [indicator_of_mem hxB, Pi.one_apply, ← hx]
    exact tsum_congr fun y =>
      indicator_of_mem (mem_preimage.2 ((show p y = x from y.2).symm ▸ hxB)) _
  · rw [indicator_of_notMem hxB]
    exact ENNReal.tsum_eq_zero.2 fun y =>
      indicator_of_notMem (fun h => hxB ((show p y = x from y.2) ▸ mem_preimage.1 h)) _

/-- If almost all fibres that meet the set `U` have `m` points in it, then `p` carries the measure
of `U` to `m` times that of the image. -/
theorem map_restrict_eq_smul (hp : Measurable p) (hs : Measurable s)
    (hps : ∀ x, p (s x) = x) (hS : MeasurableSet S) (h0 : ν (p ⁻¹' S) = 0)
    (hν : ∀ i, Measure.map (c i) (ν.restrict (c i).source) = ν.restrict (c i).target)
    (hpc : ∀ i, ∀ y ∈ (c i).source, p (c i y) = p y)
    (hex : ∀ y, p y ∉ S → ∃ i, s (p y) ∈ (c i).source ∧ c i (s (p y)) = y) {U : Set N}
    (hU : MeasurableSet U) (hU' : MeasurableSet (p '' U)) {m : ℕ}
    (hm : ∀ᵐ x ∂(ν.restrict (range s)).map p, x ∈ p '' U → (U ∩ p ⁻¹' {x}).encard = m) :
    (ν.restrict U).map p = (m : ℝ≥0∞) • ((ν.restrict (range s)).map p).restrict (p '' U) := by
  ext B hB
  rw [Measure.map_apply hp hB, Measure.restrict_apply (hp hB), Measure.smul_apply,
    Measure.restrict_apply hB, smul_eq_mul, ← lintegral_indicator_one ((hp hB).inter hU),
    lintegral_eq_lintegral_tsum_fiber hp hs hps hS h0 hν hpc hex
      (measurable_one.indicator ((hp hB).inter hU)), ← lintegral_indicator_one (hB.inter hU'),
    ← lintegral_const_mul _ (measurable_one.indicator (hB.inter hU'))]
  refine lintegral_congr_ae ?_
  filter_upwards [hm] with x hx
  by_cases h : x ∈ B ∩ p '' U
  · rw [indicator_of_mem h, Pi.one_apply, mul_one]
    have h1 : (p ⁻¹' {x}).indicator ((p ⁻¹' B ∩ U).indicator (1 : N → ℝ≥0∞)) =
        (U ∩ p ⁻¹' {x}).indicator 1 := by
      rw [indicator_indicator]
      refine congrArg (fun A : Set N => A.indicator (1 : N → ℝ≥0∞)) (Set.ext fun y => ?_)
      exact ⟨fun hy => ⟨hy.2.2, hy.1⟩,
        fun hy => ⟨hy.2, mem_preimage.2 ((show p y = x from hy.2).symm ▸ h.1), hy.1⟩⟩
    have h2 := tsum_subtype (p ⁻¹' {x}) ((p ⁻¹' B ∩ U).indicator (1 : N → ℝ≥0∞))
    rw [h1, ← tsum_subtype] at h2
    refine h2.trans ((ENNReal.tsum_set_one _).trans ?_)
    rw [hx h.2]
    rfl
  · rw [indicator_of_notMem h, mul_zero]
    refine ENNReal.tsum_eq_zero.2 fun y => indicator_of_notMem (fun hy => h ?_) _
    have h1 : p y = x := y.2
    exact ⟨h1 ▸ hy.1, y, hy.2, h1⟩

end MeasureTheory
