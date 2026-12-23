/-
Integration through an injective parametrization of the interior of a manifold with corners.
-/
import Canon.Lemmas.Manifold.BoundaryCollapse
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Mathlib.Analysis.Convex.Measure

/-!
# Integration through a parametrization of the interior

An injective differentiable map of a measurable part of a vector space into a compact oriented
manifold with corners pulls a form of top degree which is continuous in charts back to an absolutely
integrable one.  The boundary of the manifold is a null set in every chart, so the integral of the
form is that of its pull-back as soon as the map reaches the interior points.

## Main results

* `Manifold.measure_boundary_eq_zero`: in every chart the boundary is a null set.
* `Manifold.integrableOn_parametrization`: the pull-back is absolutely integrable.
* `Manifold.integral_eq_setIntegral_of_interior`: its integral is that of the form.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In every chart the boundary is a null set. -/
theorem measure_boundary_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] (c : M) :
    μ {y | y ∈ (extChartAt I c).target ∧ (extChartAt I c).symm y ∈ I.boundary M} = 0 := by
  have : IsManifold I 1 M := .of_le (m := 1) (n := ∞) (by simp)
  refine measure_mono_null (fun y hy => ?_) (I.convex_range.addHaar_frontier μ)
  rw [← (extChartAt I c).right_inv hy.1]
  exact (isBoundaryPoint_iff_extChartAt ((extChartAt I c).map_target hy.1)).1 hy.2

/-- A basis of a space of the dimension of the model space is the image of one of the model space by
an isomorphism that preserves the Lebesgue measures of the two bases. -/
theorem exists_equiv_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {k : ℕ} (h : k = finrank ℝ E) (b : Basis (Fin k) ℝ V) :
    ∃ (A : E ≃L[ℝ] V) (b' : Basis (Fin (finrank ℝ E)) ℝ E),
      (∀ i, A (b' i) = b (Fin.cast h.symm i)) ∧ MeasurePreserving A b'.addHaar b.addHaar := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  let A : E ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by
    rw [← h, finrank_eq_card_basis b, Fintype.card_fin])
  let b' : Basis (Fin (finrank ℝ E)) ℝ E := (b.map A.symm.toLinearEquiv).reindex (finCongr h)
  have hb : ∀ i, A (b' i) = b (Fin.cast h.symm i) := fun i => by simp [b']
  refine ⟨A, b', hb, A.continuous.measurable, ?_⟩
  rw [Basis.map_addHaar, ← Basis.addHaar_reindex b (finCongr h)]
  exact congrArg Basis.addHaar (Basis.eq_of_apply_eq fun i =>
    (hb i).trans (Basis.reindex_apply b (finCongr h) i).symm)

variable [T2Space M] [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pull-back of a form of top degree which is continuous in charts by an injective map of a
part of the model space is absolutely integrable. -/
theorem integrableOn_parametrization (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (h : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U) :
    IntegrableOn (fun z => frameSign (o.toFun (g z)) (fun i => mfderiv 𝓘(ℝ, E) I g z (b i)) •
      α (g z) (fun i => mfderiv 𝓘(ℝ, E) I g z (b (Fin.cast h i)))) U b.addHaar := by
  classical
  set D := formDensity I o α h b
  set ρ := (chartPartition I M).1.toPartitionOfUnity
  have hρ : ρ.IsSubordinate fun c => (extChartAt I c).source := chartPartition_isSubordinate I
  have hfin : {c | (support (ρ c)).Nonempty}.Finite := ρ.locallyFinite.finite_nonempty_of_compact
  have hcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hpiece : ∀ c, IntegrableOn
      (fun z => (ρ c (g z) * |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det|) • D (g z)) U
      b.addHaar := fun c => by
    have h1 := integrableOn_chart I b.addHaar
      (hasCompactSupport_formDensity I o isClosed_closure.isCompact h b)
      (isContinuousDensity_formDensity I o hα h b) c (ρ c).continuous (hρ c)
    have h2 := (integrableOn_chart_iff_parametrization I b.addHaar c hU hg hinj _).1
      (h1.mono_set inter_subset_left)
    refine IntegrableOn.of_forall_sdiff_eq_zero (h2.congr_fun (fun z hz =>
      abs_det_smul_chart_integrand I D c (ρ c) hz.2)
      (measurableSet_inter_preimage_source I hU hcont c)) hU fun z hz => ?_
    have : ρ c (g z) = 0 := by
      by_contra hne
      exact hz.2 ⟨hz.1, hρ c (subset_tsupport _ hne)⟩
    rw [this, zero_mul, zero_smul]
  refine (integrable_finsetSum hfin.toFinset fun c _ => hpiece c).congr
    (Filter.Eventually.of_forall fun z => ?_)
  have hsum : ∑ c ∈ hfin.toFinset, ρ c (g z) = 1 := by
    rw [← ρ.sum_eq_one (mem_univ (g z))]
    exact (finsum_eq_sum_of_support_subset _ fun c hc => hfin.mem_toFinset.2 ⟨_, hc⟩).symm
  show ∑ c ∈ hfin.toFinset, (ρ c (g z) * _) • D (g z) = _
  rw [← Finset.sum_smul, ← Finset.sum_mul, hsum, one_mul]
  exact (frameSign_smul_apply_comp I o α h b (g z)
    ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I g z) : E →ₗ[ℝ] E)).symm

/-- **Integration through a parametrization**: the integral of a form of top degree over a compact
oriented manifold with corners is that of its pull-back by an injective map of a part of a vector
space, if the map reaches all interior points at which the form is nonzero; the pull-back is
absolutely integrable. -/
theorem integral_eq_setIntegral_of_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (h : k = finrank ℝ E) (b : Basis (Fin k) ℝ V) {g : V → M} {U : Set V} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, V) I g z) (hinj : InjOn g U)
    (hsurj : ∀ x, I.IsInteriorPoint x → α x ≠ 0 → x ∈ g '' U) :
    IntegrableOn (fun z => frameSign (o.toFun (g z))
        (fun i => mfderiv 𝓘(ℝ, V) I g z (b (Fin.cast h.symm i))) •
          α (g z) fun i => mfderiv 𝓘(ℝ, V) I g z (b i)) U b.addHaar ∧
      integral I o α = ∫ z in U, frameSign (o.toFun (g z))
        (fun i => mfderiv 𝓘(ℝ, V) I g z (b (Fin.cast h.symm i))) •
          α (g z) (fun i => mfderiv 𝓘(ℝ, V) I g z (b i)) ∂b.addHaar := by
  obtain ⟨A, b', hb, hA⟩ := exists_equiv_basis (E := E) h b
  have hgA : ∀ x ∈ A ⁻¹' U, HasMFDerivAt 𝓘(ℝ, E) I (g ∘ A) x
      ((mfderiv 𝓘(ℝ, V) I g (A x)).comp (A : E →L[ℝ] V)) := fun x hx =>
    HasMFDerivAt.comp x (hg _ hx).hasMFDerivAt (A : E →L[ℝ] V).hasMFDerivAt
  have hinj' : InjOn (g ∘ A) (A ⁻¹' U) := fun x hx y hy hxy => A.injective (hinj hx hy hxy)
  have hd : ∀ x ∈ A ⁻¹' U, ∀ i, mfderiv 𝓘(ℝ, E) I (g ∘ A) x (b' i) =
      mfderiv 𝓘(ℝ, V) I g (A x) (b (Fin.cast h.symm i)) := fun x hx i => by
    rw [(hgA x hx).mfderiv]
    exact congrArg (mfderiv 𝓘(ℝ, V) I g (A x)) (hb i)
  have hUA : MeasurableSet (A ⁻¹' U) := A.continuous.measurable hU
  have heq : EqOn (fun x => frameSign (o.toFun ((g ∘ A) x))
      (fun i => mfderiv 𝓘(ℝ, E) I (g ∘ A) x (b' i)) •
        α ((g ∘ A) x) fun i => mfderiv 𝓘(ℝ, E) I (g ∘ A) x (b' (Fin.cast h i)))
      ((fun z => frameSign (o.toFun (g z))
        (fun i => mfderiv 𝓘(ℝ, V) I g z (b (Fin.cast h.symm i))) •
          α (g z) fun i => mfderiv 𝓘(ℝ, V) I g z (b i)) ∘ A) (A ⁻¹' U) := fun x hx => by
    simp only [hd x hx]
    rfl
  refine ⟨(hA.integrableOn_comp_preimage A.toHomeomorph.measurableEmbedding).1
    ((integrableOn_parametrization I o hα h b' hUA (fun x hx => (hgA x hx).mdifferentiableAt)
      hinj').congr_fun heq hUA), ?_⟩
  rw [← hA.setIntegral_preimage_emb A.toHomeomorph.measurableEmbedding,
    integral_eq_setIntegral_of_null I o hα h b' hUA (fun x hx => (hgA x hx).mdifferentiableAt)
      hinj' fun x => ?_]
  · exact setIntegral_congr_fun hUA heq
  · refine measure_mono_null ?_ (measure_boundary_eq_zero I b'.addHaar x)
    refine fun y hy => ⟨hy.1, by_contra fun hb => hy.2.2 ?_⟩
    obtain ⟨u, hu, hgu⟩ := hsurj _ ((I.isInteriorPoint_iff_not_isBoundaryPoint _).2 hb) hy.2.1
    refine ⟨A.symm u, ?_, ?_⟩
    · show A (A.symm u) ∈ U
      rwa [A.apply_symm_apply]
    · rwa [Function.comp_apply, A.apply_symm_apply]

end Manifold
