/-
Integration of a form through a sequence of parametrised pieces.
-/
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Manifold.Integral

/-!
# Integration through a sequence of pieces

`Manifold.integral_eq_tsum_of_pieces`: the integral of a form of top degree is the sum of the
integrals of its pull-backs by a sequence of maps whose images cover the manifold once.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

/-- The pieces of a family which covers a set once are injective. -/
private theorem injOn_piece {E M : Type*} {g : ℕ → E → M} {U : ℕ → Set E}
    (h : ∀ x : M, ∃! p : ℕ × E, p.2 ∈ U p.1 ∧ g p.1 p.2 = x) (n : ℕ) : InjOn (g n) (U n) :=
  fun z hz z' hz' e => congrArg Prod.snd
    ((h (g n z)).unique (y₁ := (n, z)) (y₂ := (n, z')) ⟨hz, rfl⟩ ⟨hz', e.symm⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : ℕ → E → M} {U : ℕ → Set E} (hU : ∀ n, MeasurableSet (U n))
  (hg : ∀ n, ∀ z ∈ U n, MDifferentiableAt 𝓘(ℝ, E) I (g n) z)
  (h1 : ∀ x : M, ∃! p : ℕ × E, p.2 ∈ U p.1 ∧ g p.1 p.2 = x)

include hU hg h1

/-- The integral of a function over the image of a chart is the sum of its integrals over the
pieces. -/
theorem hasSum_setIntegral_chart (μ : Measure E) [μ.IsAddHaarMeasure] (c : M) {G : E → F}
    (hG : IntegrableOn G (extChartAt I c).target μ) :
    HasSum (fun n => ∫ z in U n ∩ g n ⁻¹' (extChartAt I c).source,
      |((tangentCoordChange I (g n z) c (g n z)).comp
        (mfderiv 𝓘(ℝ, E) I (g n) z : E →L[ℝ] E)).det| • G (extChartAt I c (g n z)) ∂μ)
      (∫ y in (extChartAt I c).target, G y ∂μ) := by
  have hinj := injOn_piece h1
  set A : ℕ → Set E := fun n =>
    (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' (g n '' U n) with hA
  have hm (n : ℕ) : MeasurableSet (A n) := by
    have h2 := measurableSet_inter_preimage_source I (hU n)
      (fun z hz => (hg n z hz).continuousAt.continuousWithinAt) c
    rw [show A n = _ from (image_extChartAt_comp I c).symm]
    refine measurable_image_of_fderivWithin h2 (fun z hz =>
      (hasFDerivAt_extChartAt_comp I (hg n z hz.1) hz.2).hasFDerivWithinAt) ?_
    exact fun z hz z' hz' h => hinj n hz.1 hz'.1 ((extChartAt I c).injOn hz.2 hz'.2 h)
  have hd : Pairwise (Disjoint on A) := by
    refine fun n m hnm => disjoint_left.2 ?_
    rintro y ⟨-, z, hz, e⟩ ⟨-, z', hz', e'⟩
    exact hnm (congrArg Prod.fst ((h1 _).unique (y₁ := (n, z)) (y₂ := (m, z')) ⟨hz, e⟩ ⟨hz', e'⟩))
  have hu : (extChartAt I c).target = ⋃ n, A n := by
    refine subset_antisymm (fun y hy => ?_) (iUnion_subset fun n => inter_subset_left)
    obtain ⟨p, hp, -⟩ := h1 ((extChartAt I c).symm y)
    exact mem_iUnion.2 ⟨p.1, hy, p.2, hp⟩
  have h2 := hasSum_integral_iUnion hm hd (hu ▸ hG)
  rw [← hu] at h2
  exact h2.congr_fun fun n =>
    (setIntegral_chart_eq_parametrization I μ c (hU n) (hg n) (hinj n) G).symm

/-- The sum of the chart integrals of a continuous density of compact support is the sum of its
integrals over the pieces. -/
theorem hasSum_setIntegral_density (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : M → F} (hD : HasCompactSupport D) (hDc : IsContinuousDensity I D) {ι : Type*}
    (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source) :
    (∀ n, IntegrableOn (fun z => |(mfderiv 𝓘(ℝ, E) I (g n) z : E →L[ℝ] E).det| • D (g n z))
      (U n) μ) ∧
      HasSum (fun n => ∫ z in U n, |(mfderiv 𝓘(ℝ, E) I (g n) z : E →L[ℝ] E).det| • D (g n z) ∂μ)
        (∑ᶠ i, chartIntegral I μ D (c i) (ρ i)) := by
  classical
  have hfin : {i | (support (ρ i) ∩ tsupport D).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hD
  set S := hfin.toFinset with hS
  have hSmem : ∀ i, (support (ρ i) ∩ tsupport D).Nonempty → i ∈ S := fun i hi => by
    simpa [hS] using hi
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun i hi => by
    by_contra h
    refine hi (chartIntegral_eq_zero I μ D (c i) (ρ i) fun x => ?_)
    by_contra hne
    push Not at hne
    exact h (hSmem i ⟨x, hne.1, subset_tsupport D hne.2⟩)]
  set G : ι → ℕ → E → F := fun i n z =>
    (ρ i (g n z) * |(mfderiv 𝓘(ℝ, E) I (g n) z : E →L[ℝ] E).det|) • D (g n z) with hG
  have hmeas := fun i n => measurableSet_inter_preimage_source I (hU n)
    (fun z hz => (hg n z hz).continuousAt.continuousWithinAt) (c i)
  have hvanish : ∀ i n, ∀ z ∈ U n \ (U n ∩ g n ⁻¹' (extChartAt I (c i)).source), G i n z = 0 := by
    intro i n z hz
    have : ρ i (g n z) = 0 := by
      by_contra hne
      exact hz.2 ⟨hz.1, hρ i (subset_tsupport _ hne)⟩
    simp only [hG, this, zero_mul, zero_smul]
  have hchart := fun i => integrableOn_chart I μ hD hDc (c i) (ρ i).continuous (hρ i)
  have hint : ∀ i n, IntegrableOn (G i n) (U n) μ := fun i n => by
    have h2 := (integrableOn_chart_iff_parametrization I μ (c i) (hU n) (hg n)
      (injOn_piece h1 n) _).1 ((hchart i).mono_set inter_subset_left)
    exact (h2.congr_fun (fun z hz => abs_det_smul_chart_integrand I D (c i) (ρ i) hz.2)
      (hmeas i n)).of_forall_sdiff_eq_zero (hU n) (hvanish i n)
  have hsum : ∀ n, EqOn (fun z => ∑ i ∈ S, G i n z)
      (fun z => |(mfderiv 𝓘(ℝ, E) I (g n) z : E →L[ℝ] E).det| • D (g n z)) (U n) := by
    intro n z _
    by_cases hD0 : D (g n z) = 0
    · simp [hG, hD0]
    have h2 : ∑ i ∈ S, ρ i (g n z) = 1 := by
      rw [← ρ.sum_eq_one (mem_univ (g n z))]
      refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
      exact hSmem i ⟨g n z, hi, subset_tsupport D hD0⟩
    simp only [hG]
    rw [← Finset.sum_smul, ← Finset.sum_mul, h2, one_mul]
  refine ⟨fun n => IntegrableOn.congr_fun (integrable_finsetSum S fun i _ => hint i n) (hsum n)
    (hU n), ?_⟩
  refine (hasSum_sum fun i _ => (hasSum_setIntegral_chart I hU hg h1 μ (c i) (hchart i))).congr_fun
    fun n => ?_
  rw [← setIntegral_congr_fun (hU n) (hsum n), integral_finsetSum _ fun i _ => hint i n]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun (hmeas i n) fun z hz =>
    abs_det_smul_chart_integrand I D (c i) (ρ i) hz.2]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU n) inter_subset_left (hvanish i n)

variable [T2Space M] [SigmaCompactSpace M]

/-- **Integration through pieces**: the integral of a form of top degree which is continuous in
charts and of compact support is the sum of the integrals of its pull-backs by a sequence of maps
whose images cover the manifold once, and this sum converges absolutely. -/
theorem integral_eq_tsum_of_pieces (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hαc : IsCompact (closure {x | α x ≠ 0}))
    (h : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    let f n z := frameSign (o.toFun (g n z)) (fun i => mfderiv 𝓘(ℝ, E) I (g n) z (b i)) •
      α (g n z) (fun i => mfderiv 𝓘(ℝ, E) I (g n) z (b (Fin.cast h i)))
    (∀ n, IntegrableOn (f n) (U n) b.addHaar) ∧
      (Summable fun n => ∫ z in U n, ‖f n z‖ ∂b.addHaar) ∧
        integral I o α = ∑' n, ∫ z in U n, f n z ∂b.addHaar := by
  intro f
  have h2 : integral I o α = chartSum I o α h (finBasis ℝ E) (finBasis ℝ E).addHaar
      (fun i => ⇑((chartPartition I M).1.toPartitionOfUnity i)) id := by
    rw [integral, dif_pos h]
    rfl
  have hf (n : ℕ) : (fun z => |(mfderiv 𝓘(ℝ, E) I (g n) z : E →L[ℝ] E).det| •
      formDensity I o α h b (g n z)) = f n := funext fun z =>
    (frameSign_smul_apply_comp I o α h b (g n z)
      ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I (g n) z) : E →ₗ[ℝ] E)).symm
  have hc := hasCompactSupport_formDensity I o hαc h b
  have hd := isContinuousDensity_formDensity I o hα h b
  have h3 := hasSum_setIntegral_density I hU hg h1 b.addHaar hc hd
    (chartPartition I M).1.toPartitionOfUnity id (chartPartition_isSubordinate I)
  have h4 := hasSum_setIntegral_density I hU hg h1 b.addHaar
    (D := fun x => ‖formDensity I o α h b x‖) hc.norm
    (fun c => (hd c).norm.congr fun x _ => by simp [norm_smul, chartJac])
    (chartPartition I M).1.toPartitionOfUnity id (chartPartition_isSubordinate I)
  simp only [hf] at h3
  refine ⟨h3.1, h4.2.summable.congr fun n => ?_, ?_⟩
  · refine setIntegral_congr_fun (hU n) fun z _ => ?_
    rw [← hf n]
    simp [norm_smul]
  · rw [h2, chartSum_basis I o α h b (finBasis ℝ E), chartSum_eq_finsum_chartIntegral]
    exact h3.2.tsum_eq.symm

end Manifold
