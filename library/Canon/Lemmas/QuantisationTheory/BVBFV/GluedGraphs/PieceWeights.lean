/-
Integrals of forms which live over the images of two pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.MixedCharts

/-!
# Integrals over configurations in charts of two pieces

The partitions of unity of two pieces, carried to their images, are weights on a third manifold.
A form of top degree living over configurations in the images is integrable, with integral the sum
over charts of the pieces of its weighted coefficients, as soon as these are integrable, and
conversely.

## Main definitions

* `QuantisationTheory.BVBFV.PieceMaps.weight`: a partition of unity carried to the image.
* `QuantisationTheory.BVBFV.PieceMaps.configurationWeight`: the weight of a mixed product of charts.

## Main results

* `QuantisationTheory.BVBFV.PieceMaps.integrableOn_mixedCoefficient_configurationWeight`
* `QuantisationTheory.BVBFV.PieceMaps.configurationIntegral_eq_sum_mixed`: the integral as a sum.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- An integrable function times a continuous one with values in the unit interval. -/
theorem integrableOn_unitWeight_mul {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {f : X → ℂ} {g : X → ℝ} (hf : IntegrableOn f S μ)
    (hg : ContinuousOn g S) (hg01 : ∀ u ∈ S, g u ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun u => (g u : ℂ) * f u) S μ := by
  refine hf.bdd_mul ((Complex.continuous_ofReal.comp_continuousOn hg).aestronglyMeasurable hS)
    (c := 1) ?_
  filter_upwards [ae_restrict_mem hS] with u hu
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (hg01 u hu).1]
  exact (hg01 u hu).2

/-- A product of numbers of the unit interval is one. -/
theorem prod_mem_unit {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : ∀ i, f i ∈ Icc (0 : ℝ) 1) :
    ∏ i, f i ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => (h i).1,
    Finset.prod_le_one (fun i _ => (h i).1) fun i _ => (h i).2⟩

namespace PieceMaps

section Point

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {A₁ : Type*} [TopologicalSpace A₁] [ChartedSpace H A₁] [IsManifold I ∞ A₁]
  [T2Space A₁] [CompactSpace A₁]
  {A₂ : Type*} [TopologicalSpace A₂] [ChartedSpace H A₂] [IsManifold I ∞ A₂]
  [T2Space A₂] [CompactSpace A₂]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {o₁ : Manifold.Orientation I A₁} {o₂ : Manifold.Orientation I A₂} {o : Manifold.Orientation I B}
  (Φ : PieceMaps I o₁ o₂ o)

/-- The partition of unity of a piece in its own coordinates. -/
def chartWeight : A₁ ⊕ A₂ → EuclideanSpace ℝ (Fin d) → ℝ
  | .inl a, z => (Manifold.chartPartition I A₁).1 a ((extChartAt I a).symm z)
  | .inr a, z => (Manifold.chartPartition I A₂).1 a ((extChartAt I a).symm z)

/-- The partition of unity of a piece carried to its image. -/
def weight : A₁ ⊕ A₂ → B → ℝ
  | .inl a => extend (Φ.domFst.domRestrict Φ.fst) (fun p => (Manifold.chartPartition I A₁).1 a p) 0
  | .inr a => extend (Φ.domSnd.domRestrict Φ.snd) (fun p => (Manifold.chartPartition I A₂).1 a p) 0

/-- On the image of the first piece it is the partition of unity. -/
theorem weight_inl {p : A₁} (hp : p ∈ Φ.domFst) (a : A₁) :
    Φ.weight (Sum.inl a) (Φ.fst p) = (Manifold.chartPartition I A₁).1 a p :=
  Φ.isPointMap_fst.injOn.injective.extend_apply (fun q : Φ.domFst => (Manifold.chartPartition I _).1 a q)
    (0 : B → ℝ) ⟨p, hp⟩

/-- On the image of the second piece it is the partition of unity. -/
theorem weight_inr {p : A₂} (hp : p ∈ Φ.domSnd) (a : A₂) :
    Φ.weight (Sum.inr a) (Φ.snd p) = (Manifold.chartPartition I A₂).1 a p :=
  Φ.isPointMap_snd.injOn.injective.extend_apply (fun q : Φ.domSnd => (Manifold.chartPartition I _).1 a q)
    (0 : B → ℝ) ⟨p, hp⟩

variable {Φ} {a : A₁ ⊕ A₂}

/-- At a point in mixed coordinates it is the partition of unity there. -/
theorem weight_point {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Φ.domain a) :
    Φ.weight a (Φ.point a z) = chartWeight (I := I) a z := by
  cases a with
  | inl a => exact weight_inl Φ hz.2 a
  | inr a => exact weight_inr Φ hz.2 a

/-- It vanishes off the image of the coordinates. -/
theorem weight_eq_zero {x : B} (hx : x ∉ Φ.point a '' Φ.domain a) : Φ.weight a x = 0 := by
  rw [mem_image_point_iff] at hx
  cases a with
  | inl a =>
    by_cases h : ∃ p : Φ.domFst, Φ.domFst.domRestrict Φ.fst p = x
    · obtain ⟨⟨p, hp⟩, rfl⟩ := h
      rw [show Φ.domFst.domRestrict Φ.fst ⟨p, hp⟩ = Φ.fst p from rfl, weight_inl Φ hp]
      by_contra hne
      refine hx ⟨p, ⟨hp, ?_⟩, rfl⟩
      rw [extChartAt_source]
      exact (Manifold.chartPartition I A₁).2 a (subset_tsupport _ hne)
    · exact (extend_apply' (f := Φ.domFst.domRestrict Φ.fst)
        (fun q => (Manifold.chartPartition I _).1 a q) (0 : B → ℝ) x h)
  | inr a =>
    by_cases h : ∃ p : Φ.domSnd, Φ.domSnd.domRestrict Φ.snd p = x
    · obtain ⟨⟨p, hp⟩, rfl⟩ := h
      rw [show Φ.domSnd.domRestrict Φ.snd ⟨p, hp⟩ = Φ.snd p from rfl, weight_inr Φ hp]
      by_contra hne
      refine hx ⟨p, ⟨hp, ?_⟩, rfl⟩
      rw [extChartAt_source]
      exact (Manifold.chartPartition I A₂).2 a (subset_tsupport _ hne)
    · exact (extend_apply' (f := Φ.domSnd.domRestrict Φ.snd)
        (fun q => (Manifold.chartPartition I _).1 a q) (0 : B → ℝ) x h)

/-- Its values in coordinates lie in the unit interval. -/
theorem chartWeight_mem (z : EuclideanSpace ℝ (Fin d)) :
    chartWeight (I := I) a z ∈ Icc (0 : ℝ) 1 := by
  cases a <;> exact ⟨SmoothPartitionOfUnity.nonneg _ _ _, SmoothPartitionOfUnity.le_one _ _ _⟩

/-- It is continuous in coordinates. -/
theorem continuousOn_chartWeight :
    ContinuousOn (chartWeight (I := I) a) (target (I := I) a) := by
  cases a with
  | inl a =>
    exact ((Manifold.chartPartition I A₁).1 a).contMDiff.continuous.comp_continuousOn
      (continuousOn_extChartAt_symm a)
  | inr a =>
    exact ((Manifold.chartPartition I A₂).1 a).contMDiff.continuous.comp_continuousOn
      (continuousOn_extChartAt_symm a)

end Point

section Configuration

variable {n K m : ℕ}
  {A₁ : Type*} [TopologicalSpace A₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) A₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ A₁] [T2Space A₁] [CompactSpace A₁]
  {A₂ : Type*} [TopologicalSpace A₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) A₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ A₂] [T2Space A₂] [CompactSpace A₂]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {B₁ : Type*} [TopologicalSpace B₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B₁]
  [IsManifold (𝓡 n) ∞ B₁] [T2Space B₁] [CompactSpace B₁]
  {B₂ : Type*} [TopologicalSpace B₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B₂]
  [IsManifold (𝓡 n) ∞ B₂] [T2Space B₂] [CompactSpace B₂]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oA₁ : Manifold.Orientation (𝓡∂ (n + 1)) A₁} {oA₂ : Manifold.Orientation (𝓡∂ (n + 1)) A₂}
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M}
  {oB₁ : Manifold.Orientation (𝓡 n) B₁} {oB₂ : Manifold.Orientation (𝓡 n) B₂}
  {oN : Manifold.Orientation (𝓡 n) N}
  (Φ : PieceMaps (𝓡∂ (n + 1)) oA₁ oA₂ oM) (Ψ : PieceMaps (𝓡 n) oB₁ oB₂ oN)

/-- The weight of a mixed product of charts at a configuration. -/
def configurationWeight (ce : (Fin K → A₁ ⊕ A₂) × (Fin m → B₁ ⊕ B₂)) (x : Fin K → M)
    (y : Fin m → N) : ℝ :=
  (∏ v, Φ.weight (ce.1 v) (x v)) * ∏ v, Ψ.weight (ce.2 v) (y v)

variable {Φ Ψ} {c : Fin K → A₁ ⊕ A₂} {e : Fin m → B₁ ⊕ B₂} {c' : Fin K → M} {e' : Fin m → N}
  {u : ConfigurationVector n K m}
  {F : (Fin K → M) → (Fin m → N) → (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [CompactSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- A function times a form is of top degree. -/
theorem isTopForm_smul (hF : IsTopForm F) (g : (Fin K → M) → (Fin m → N) → ℝ) :
    IsTopForm fun x y w => (g x y : ℂ) * F x y w := fun x y => by
  obtain ⟨Ω, hΩ⟩ := hF x y
  exact ⟨(g x y : ℂ) • Ω, fun w => by simp [hΩ]⟩

omit [T2Space A₁] [CompactSpace A₁] [T2Space A₂] [CompactSpace A₂] [T2Space M] [CompactSpace M]
  [T2Space B₁] [CompactSpace B₁] [T2Space B₂] [CompactSpace B₂] [T2Space N] [CompactSpace N] in
/-- The coefficient of a multiple in mixed coordinates. -/
theorem mixedCoefficient_smul (g : (Fin K → M) → (Fin m → N) → ℝ)
    (u : ConfigurationVector n K m) :
    mixedCoefficient Φ Ψ c e (fun x y w => (g x y : ℂ) * F x y w) u =
      (g (Φ.bulkPoints c u) (Ψ.boundaryPoints e u) : ℂ) * mixedCoefficient Φ Ψ c e F u := by
  simp only [mixedCoefficient]
  ring

omit [T2Space A₁] [CompactSpace A₁] [T2Space A₂] [CompactSpace A₂] [CompactSpace M]
  [T2Space B₁] [CompactSpace B₁] [T2Space B₂] [CompactSpace B₂] [CompactSpace N] in
/-- The coordinates of the mixed target form a measurable set. -/
theorem measurableSet_mixedTarget : MeasurableSet (mixedTarget Φ Ψ c e) := by
  set D : Set (ConfigurationVector n K m) :=
    {u | (∀ v, u.1 v ∈ Φ.domain (c v)) ∧ ∀ v, u.2 v ∈ Ψ.domain (e v)}
  have hD : MeasurableSet D := by
    rw [show D = (univ.pi fun v => Φ.domain (c v)) ×ˢ univ.pi fun v => Ψ.domain (e v) by
      ext u; simp [D]]
    exact (MeasurableSet.univ_pi fun v => measurableSet_domain).prod
      (MeasurableSet.univ_pi fun v => measurableSet_domain)
  have hc1 : ∀ v, ContinuousOn (fun u => Φ.bulkPoints (n := n) (m := m) c u v) D := fun v =>
    continuousOn_point.comp ((continuous_apply v).comp continuous_fst).continuousOn
      fun u hu => domain_subset_target (hu.1 v)
  have hc2 : ∀ v, ContinuousOn (fun u => Ψ.boundaryPoints (n := n) (K := K) e u v) D := fun v =>
    continuousOn_point.comp ((continuous_apply v).comp continuous_snd).continuousOn
      fun u hu => domain_subset_target (hu.2 v)
  have h : mixedTarget Φ Ψ c e = {u | u ∈ D ∧ Injective (Φ.bulkPoints c u)} ∩
      {u | u ∈ D ∧ Injective (Ψ.boundaryPoints e u)} := by
    ext u
    exact ⟨fun hu => ⟨⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩, ⟨hu.1, hu.2.1⟩, hu.2.2.2⟩,
      fun hu => ⟨hu.1.1.1, hu.1.1.2, hu.1.2, hu.2.2⟩⟩
  rw [h]
  exact (measurableSet_injective hD _ hc1).inter (measurableSet_injective hD _ hc2)

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The weight in mixed coordinates. -/
theorem configurationWeight_points (hu : u ∈ mixedTarget Φ Ψ c e) :
    configurationWeight Φ Ψ (c, e) (Φ.bulkPoints c u) (Ψ.boundaryPoints e u) =
      (∏ v, chartWeight (I := 𝓡∂ (n + 1)) (c v) (u.1 v)) *
        ∏ v, chartWeight (I := 𝓡 n) (e v) (u.2 v) :=
  congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ => weight_point (hu.1 v))
    (Finset.prod_congr rfl fun v _ => weight_point (hu.2.1 v))

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The weight is continuous, with values in the unit interval, in mixed coordinates. -/
theorem continuousOn_configurationWeight_points :
    ContinuousOn (fun u => configurationWeight Φ Ψ (c, e) (Φ.bulkPoints c u)
      (Ψ.boundaryPoints e u)) (mixedTarget Φ Ψ c e) ∧
    ∀ u ∈ mixedTarget Φ Ψ c e, configurationWeight Φ Ψ (c, e) (Φ.bulkPoints c u)
      (Ψ.boundaryPoints e u) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ContinuousOn.congr ?_ fun u hu => configurationWeight_points hu, fun u hu => ?_⟩
  · exact (continuousOn_finsetProd _ fun v _ => continuousOn_chartWeight.comp
        ((continuous_apply v).comp continuous_fst).continuousOn
        fun u hu => domain_subset_target (hu.1 v)).mul
      (continuousOn_finsetProd _ fun v _ => continuousOn_chartWeight.comp
        ((continuous_apply v).comp continuous_snd).continuousOn
        fun u hu => domain_subset_target (hu.2.1 v))
  · rw [configurationWeight_points hu]
    have h1 := prod_mem_unit (f := fun v => chartWeight (I := 𝓡∂ (n + 1)) (c v) (u.1 v))
      fun v => chartWeight_mem _
    have h2 := prod_mem_unit (f := fun v => chartWeight (I := 𝓡 n) (e v) (u.2 v))
      fun v => chartWeight_mem _
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩

omit [T2Space A₁] [CompactSpace A₁] [T2Space A₂] [CompactSpace A₂] [T2Space B₁] [CompactSpace B₁]
  [T2Space B₂] [CompactSpace B₂] in
/-- The weights of the charts of the glued manifolds are continuous in mixed coordinates. -/
theorem continuousOn_partitionWeight_points :
    ContinuousOn (fun u => partitionWeight (n := n) (c', e') (Φ.bulkPoints c u)
      (Ψ.boundaryPoints e u)) (mixedTarget Φ Ψ c e) ∧
    ∀ u ∈ mixedTarget Φ Ψ c e, partitionWeight (n := n) (c', e') (Φ.bulkPoints c u)
      (Ψ.boundaryPoints e u) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, fun u _ => ?_⟩
  · exact (continuousOn_finsetProd _ fun v _ =>
        ((Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c' v)).contMDiff.continuous.comp_continuousOn
          (continuousOn_point.comp ((continuous_apply v).comp continuous_fst).continuousOn
            fun u hu => domain_subset_target (hu.1 v))).mul
      (continuousOn_finsetProd _ fun v _ =>
        ((Manifold.chartPartition (𝓡 n) N).1 (e' v)).contMDiff.continuous.comp_continuousOn
          (continuousOn_point.comp ((continuous_apply v).comp continuous_snd).continuousOn
            fun u hu => domain_subset_target (hu.2.1 v)))
  · have h1 := prod_mem_unit
      (f := fun v => (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c' v) (Φ.bulkPoints c u v))
      fun v => ⟨SmoothPartitionOfUnity.nonneg _ _ _, SmoothPartitionOfUnity.le_one _ _ _⟩
    have h2 := prod_mem_unit
      (f := fun v => (Manifold.chartPartition (𝓡 n) N).1 (e' v) (Ψ.boundaryPoints e u v))
      fun v => ⟨SmoothPartitionOfUnity.nonneg _ _ _, SmoothPartitionOfUnity.le_one _ _ _⟩
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩

/-- The form weighted by two products of charts: mixed coordinates against those of one of them. -/
theorem setIntegral_weights (hF : IsTopForm F) :
    (IntegrableOn (mixedCoefficient Φ Ψ c e fun x y w =>
          (configurationWeight Φ Ψ (c, e) x y : ℂ) * ((partitionWeight (n := n) (c', e') x y : ℂ) *
            F x y w)) (mixedTarget Φ Ψ c e) ↔
      IntegrableOn (chartCoefficient oM oN (fun x y w =>
          (configurationWeight Φ Ψ (c, e) x y : ℂ) * ((partitionWeight (n := n) (c', e') x y : ℂ) *
            F x y w)) c' e') (configurationTarget c' e')) ∧
    ∫ u in mixedTarget Φ Ψ c e, mixedCoefficient Φ Ψ c e (fun x y w =>
          (configurationWeight Φ Ψ (c, e) x y : ℂ) * ((partitionWeight (n := n) (c', e') x y : ℂ) *
            F x y w)) u =
      ∫ u in configurationTarget c' e', chartCoefficient oM oN (fun x y w =>
          (configurationWeight Φ Ψ (c, e) x y : ℂ) * ((partitionWeight (n := n) (c', e') x y : ℂ) *
            F x y w)) c' e' u := by
  set H := fun x y w => (configurationWeight Φ Ψ (c, e) x y : ℂ) *
    ((partitionWeight (n := n) (c', e') x y : ℂ) * F x y w)
  have hH : IsTopForm H := isTopForm_smul (isTopForm_smul hF _) _
  obtain ⟨hiff, heq⟩ := setIntegral_mixedCoefficient (Φ := Φ) (Ψ := Ψ) (c := c) (e := e)
    (c' := c') (e' := e') hH
  have hz1 : ∀ u ∈ mixedTarget Φ Ψ c e \ mixedOverlap Φ Ψ c e c' e',
      mixedCoefficient Φ Ψ c e H u = 0 := fun u hu => by
    have h0 : partitionWeight (n := n) (c', e') (Φ.bulkPoints c u) (Ψ.boundaryPoints e u) = 0 :=
      partitionWeight_eq_zero fun hh => hu.2 ⟨hu.1, hh⟩
    simp [mixedCoefficient, H, h0]
  have himg : mixedTransition Φ Ψ c e c' e' '' mixedOverlap Φ Ψ c e c' e' ⊆
      configurationTarget c' e' := by
    rw [image_mixedTransition]
    exact inter_subset_left
  have hz2 : ∀ u ∈ configurationTarget c' e' \
      mixedTransition Φ Ψ c e c' e' '' mixedOverlap Φ Ψ c e c' e',
      chartCoefficient oM oN H c' e' u = 0 := fun u hu => by
    rw [image_mixedTransition] at hu
    have h0 : configurationWeight Φ Ψ (c, e) (configurationBulkPoint c' u)
        (configurationBoundaryPoint e' u) = 0 := by
      by_contra hne
      refine hu.2 ⟨hu.1, fun v => ?_, fun v => ?_⟩
      · by_contra hv
        exact hne (mul_eq_zero_of_left (Finset.prod_eq_zero
          (f := fun v => Φ.weight (c v) (configurationBulkPoint c' u v))
          (Finset.mem_univ v) (weight_eq_zero hv)) _)
      · by_contra hv
        exact hne (mul_eq_zero_of_right _ (Finset.prod_eq_zero
          (f := fun v => Ψ.weight (e v) (configurationBoundaryPoint e' u v))
          (Finset.mem_univ v) (weight_eq_zero hv)))
    simp [chartCoefficient, H, h0]
  refine ⟨⟨fun h => (hiff.1 (h.mono_set inter_subset_left)).of_forall_sdiff_eq_zero
      measurableSet_target hz2,
    fun h => (hiff.2 (h.mono_set himg)).of_forall_sdiff_eq_zero measurableSet_mixedTarget hz1⟩, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_mixedTarget inter_subset_left
      hz1, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_target himg hz2]
  exact heq

/-- **The weighted coefficients of an integrable form are integrable in mixed coordinates.** -/
theorem integrableOn_mixedCoefficient_configurationWeight (hF : IsTopForm F)
    (hint : IsConfigurationIntegrable oM oN F) :
    IntegrableOn (mixedCoefficient Φ Ψ c e fun x y w =>
      (configurationWeight Φ Ψ (c, e) x y : ℂ) * F x y w) (mixedTarget Φ Ψ c e) := by
  obtain ⟨S, -, hS1⟩ := exists_finset_partitionWeight n K m M N
  have hsum : ∀ u, mixedCoefficient Φ Ψ c e
      (fun x y w => (configurationWeight Φ Ψ (c, e) x y : ℂ) * F x y w) u =
      ∑ b ∈ S, mixedCoefficient Φ Ψ c e (fun x y w => (configurationWeight Φ Ψ (c, e) x y : ℂ) *
        ((partitionWeight (n := n) b x y : ℂ) * F x y w)) u := fun u => by
    simp only [mixedCoefficient_smul, ← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum,
      hS1, Complex.ofReal_one, one_mul]
  refine IntegrableOn.congr_fun (integrable_finsetSum _ fun b _ => ?_) (fun u _ => (hsum u).symm)
    measurableSet_mixedTarget
  have hb := hint.2 b.1 b.2
  rw [configurationIntegrand_eq_chartCoefficient] at hb
  obtain ⟨hiff, -⟩ := setIntegral_mixedCoefficient (Φ := Φ) (Ψ := Ψ) (c := c) (e := e)
    (c' := b.1) (e' := b.2) (isTopForm_smul hF (fun x y => partitionWeight (n := n) b x y))
  have hov : IntegrableOn (mixedCoefficient Φ Ψ c e fun x y w =>
      (configurationWeight Φ Ψ (c, e) x y : ℂ) * ((partitionWeight (n := n) b x y : ℂ) * F x y w))
      (mixedOverlap Φ Ψ c e b.1 b.2) := by
    refine IntegrableOn.congr_fun (integrableOn_unitWeight_mul measurableSet_mixedOverlap
      (hiff.2 (hb.mono_set ?_)) (continuousOn_configurationWeight_points.1.mono inter_subset_left)
      fun u hu => continuousOn_configurationWeight_points.2 u hu.1)
      (fun u _ => (mixedCoefficient_smul _ u).symm) measurableSet_mixedOverlap
    rw [image_mixedTransition]
    exact inter_subset_left
  refine hov.of_forall_sdiff_eq_zero measurableSet_mixedTarget fun u hu => ?_
  have h0 : partitionWeight (n := n) b (Φ.bulkPoints c u) (Ψ.boundaryPoints e u) = 0 :=
    partitionWeight_eq_zero fun hh => hu.2 ⟨hu.1, hh⟩
  simp [mixedCoefficient, h0]

/-- **The integral is the sum over mixed products of charts.**  Weights which are one wherever
the form lives, with integrable weighted coefficients, make the form integrable. -/
theorem configurationIntegral_eq_sum_mixed
    {T : Finset ((Fin K → A₁ ⊕ A₂) × (Fin m → B₁ ⊕ B₂))} (hF : IsTopForm F)
    (hone : ∀ x y w, F x y w ≠ 0 → ∑ a ∈ T, configurationWeight Φ Ψ a x y = 1)
    (hint : ∀ a ∈ T, IntegrableOn (mixedCoefficient Φ Ψ a.1 a.2 fun x y w =>
      (configurationWeight Φ Ψ a x y : ℂ) * F x y w) (mixedTarget Φ Ψ a.1 a.2)) :
    IsConfigurationIntegrable oM oN F ∧
      configurationIntegral oM oN F = ∑ a ∈ T, ∫ u in mixedTarget Φ Ψ a.1 a.2,
        mixedCoefficient Φ Ψ a.1 a.2 (fun x y w =>
          (configurationWeight Φ Ψ a x y : ℂ) * F x y w) u := by
  obtain ⟨S, hS, hS1⟩ := exists_finset_partitionWeight n K m M N
  let G : (Fin K → A₁ ⊕ A₂) × (Fin m → B₁ ⊕ B₂) → (Fin K → M) × (Fin m → N) →
      (Fin K → M) → (Fin m → N) → (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ :=
    fun a b x y w => (configurationWeight Φ Ψ a x y : ℂ) *
      ((partitionWeight (n := n) b x y : ℂ) * F x y w)
  have hmix : ∀ a ∈ T, ∀ b, IntegrableOn (mixedCoefficient Φ Ψ a.1 a.2 (G a b))
      (mixedTarget Φ Ψ a.1 a.2) := fun a ha b => by
    refine IntegrableOn.congr_fun (integrableOn_unitWeight_mul measurableSet_mixedTarget (hint a ha)
      (continuousOn_partitionWeight_points (c' := b.1) (e' := b.2)).1
      (continuousOn_partitionWeight_points (c' := b.1) (e' := b.2)).2) (fun u _ => ?_)
      measurableSet_mixedTarget
    simp only [G, mixedCoefficient_smul]
    ring
  have hab := fun (a : (Fin K → A₁ ⊕ A₂) × (Fin m → B₁ ⊕ B₂))
      (b : (Fin K → M) × (Fin m → N)) =>
    setIntegral_weights (Φ := Φ) (Ψ := Ψ) (c := a.1) (e := a.2) (c' := b.1) (e' := b.2) hF
  have hchart : ∀ a ∈ T, ∀ b, IntegrableOn (chartCoefficient oM oN (G a b) b.1 b.2)
      (configurationTarget b.1 b.2) := fun a ha b => (hab a b).1.1 (hmix a ha b)
  have hb : ∀ b, configurationIntegrand oM oN F b.1 b.2 =
      fun u => ∑ a ∈ T, chartCoefficient oM oN (G a b) b.1 b.2 u := fun b => by
    rw [configurationIntegrand_eq_chartCoefficient]
    funext u
    simp only [chartCoefficient, G, ← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases h0 : F (configurationBulkPoint b.1 u) (configurationBoundaryPoint b.2 u)
        (configurationFrame b.1 (configurationBulkPoint b.1 u) b.2
          (configurationBoundaryPoint b.2 u)) = 0
    · simp [h0]
    · rw [hone _ _ _ h0, Complex.ofReal_one, one_mul]
  have hF' : IsConfigurationIntegrable oM oN F := ⟨hF.isConfigurationForm, fun c e => by
    rw [show configurationIntegrand oM oN F c e = _ from hb (c, e)]
    exact integrable_finsetSum _ fun a ha => hchart a ha (c, e)⟩
  refine ⟨hF', ?_⟩
  have hmsum : ∀ a ∈ T, ∫ u in mixedTarget Φ Ψ a.1 a.2,
      mixedCoefficient Φ Ψ a.1 a.2 (fun x y w =>
        (configurationWeight Φ Ψ a x y : ℂ) * F x y w) u =
      ∑ b ∈ S, ∫ u in mixedTarget Φ Ψ a.1 a.2, mixedCoefficient Φ Ψ a.1 a.2 (G a b) u :=
    fun a ha => by
      rw [← integral_finsetSum _ fun b _ => hmix a ha b]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [G, mixedCoefficient_smul, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Complex.ofReal_sum, hS1, Complex.ofReal_one, one_mul]
  rw [configurationIntegral_eq_sum hF' hS, Finset.sum_congr rfl hmsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hb b, integral_finsetSum _ fun a ha => hchart a ha b]
  exact Finset.sum_congr rfl fun a _ => (hab a b).2.symm

end Configuration

end PieceMaps

end QuantisationTheory.BVBFV
