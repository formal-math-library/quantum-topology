/-
Integration of forms that need not be continuous.
-/
import Canon.Lemmas.Manifold.Integral.InteriorParametrization

/-!
# Integration of forms that need not be continuous

A form of top degree on a compact manifold with corners may be singular at the boundary.  If it is a
finite sum of forms each of which has an integrable pull-back by an injective parametrization of the
interior points at which it is nonzero, then its integral is the sum of those of the pull-backs.

## Main results

* `Manifold.integral_finsetSum_of_integrableOn`
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a chart, a weighted density with an integrable pull-back by a parametrization of almost all
points at which the density is nonzero is integrable, with the same integral. -/
theorem integrableOn_chart_of_integrableOn (μ : Measure E) [μ.IsAddHaarMeasure] {D : M → F} (c : M)
    {f : M → ℝ} (hf : tsupport f ⊆ (extChartAt I c).source) {g : E → M} {U : Set E}
    (hU : MeasurableSet U) (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hint : IntegrableOn
      (fun z => f (g z) • |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z)) U μ)
    (hnull : μ {y | y ∈ (extChartAt I c).target ∧ D ((extChartAt I c).symm y) ≠ 0 ∧
      (extChartAt I c).symm y ∉ g '' U} = 0) :
    IntegrableOn (fun y => (f ((extChartAt I c).symm y) *
        chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y))
        (extChartAt I c).target μ ∧
      chartIntegral I μ D c f =
        ∫ z in U, f (g z) • |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z) ∂μ := by
  have hmeas := measurableSet_inter_preimage_source I hU
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt) c
  have hG := fun z (hz : z ∈ U ∩ g ⁻¹' (extChartAt I c).source) =>
    (abs_det_smul_chart_integrand I D c f hz.2).trans (mul_smul _ _ _)
  have hzero : ∀ᵐ y ∂μ, y ∈ (extChartAt I c).target \
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' (g '' U)) →
        (f ((extChartAt I c).symm y) * chartJac I c ((extChartAt I c).symm y)) •
          D ((extChartAt I c).symm y) = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hnull
    simp only [mem_ofPred_eq, Classical.not_imp] at hy
    exact ⟨hy.1.1, fun h0 => hy.2 (by rw [h0, smul_zero]), fun h => hy.1.2 ⟨hy.1.1, h⟩⟩
  have hT := measurableSet_extChartAt_target I c
  refine ⟨((integrableOn_chart_iff_parametrization I μ c hU hg hinj _).2
    ((hint.mono_set inter_subset_left).congr_fun (fun z hz => (hG z hz).symm)
      hmeas)).of_ae_sdiff_eq_zero hT.nullMeasurableSet hzero, ?_⟩
  unfold chartIntegral
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hT.nullMeasurableSet inter_subset_left hzero,
    setIntegral_chart_eq_parametrization I μ c hU hg hinj, setIntegral_congr_fun hmeas hG]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU inter_subset_left
    fun z hz => ?_).symm
  have : f (g z) = 0 := by
    by_contra hne
    exact hz.2 ⟨hz.1, hf (subset_tsupport _ hne)⟩
  rw [this, zero_smul]

variable [T2Space M] [CompactSpace M]

/-- The sum of the chart integrals of a finite sum of densities with integrable pull-backs. -/
theorem finsum_chartIntegral_finsetSum (μ : Measure E) [μ.IsAddHaarMeasure] {J : Type*}
    (S : Finset J) {D : J → M → F} {g : J → E → M} {U : J → Set E}
    (hU : ∀ j ∈ S, MeasurableSet (U j))
    (hg : ∀ j ∈ S, ∀ z ∈ U j, MDifferentiableAt 𝓘(ℝ, E) I (g j) z)
    (hinj : ∀ j ∈ S, InjOn (g j) (U j))
    (hint : ∀ j ∈ S, IntegrableOn
      (fun z => |(mfderiv 𝓘(ℝ, E) I (g j) z : E →L[ℝ] E).det| • D j (g j z)) (U j) μ)
    (hsurj : ∀ j ∈ S, ∀ x, I.IsInteriorPoint x → D j x ≠ 0 → x ∈ g j '' U j) :
    ∑ᶠ c, chartIntegral I μ (fun x => ∑ j ∈ S, D j x) c ((chartPartition I M).1 c) =
      ∑ j ∈ S, ∫ z in U j, |(mfderiv 𝓘(ℝ, E) I (g j) z : E →L[ℝ] E).det| • D j (g j z) ∂μ := by
  classical
  set ρ := (chartPartition I M).1.toPartitionOfUnity
  have hρ : ρ.IsSubordinate fun c => (extChartAt I c).source := chartPartition_isSubordinate I
  have hfin : {c | (support (ρ c)).Nonempty}.Finite := ρ.locallyFinite.finite_nonempty_of_compact
  have hbdd : ∀ c, ∀ j ∈ S, IntegrableOn (fun z =>
      ρ c (g j z) • |(mfderiv 𝓘(ℝ, E) I (g j) z : E →L[ℝ] E).det| • D j (g j z)) (U j) μ :=
    fun c j hj => (hint j hj).bdd_smul 1 (((ρ c).continuous.comp_continuousOn fun z hz =>
      (hg j hj z hz).continuousAt.continuousWithinAt).aestronglyMeasurable (hU j hj))
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (ρ.nonneg c _)]
        exact ρ.le_one c _)
  have hpiece := fun c j (hj : j ∈ S) => integrableOn_chart_of_integrableOn I μ (D := D j) c
    (hρ c) (hU j hj) (hg j hj) (hinj j hj) (hbdd c j hj) (by
      refine measure_mono_null (fun y hy => ?_) (measure_boundary_eq_zero I μ c)
      exact ⟨hy.1, by_contra fun hb => hy.2.2 (hsurj j hj _
        ((I.isInteriorPoint_iff_not_isBoundaryPoint _).2 hb) hy.2.1)⟩)
  have hsum : ∀ x, ∑ c ∈ hfin.toFinset, ρ c x = 1 := fun x => by
    rw [← ρ.sum_eq_one (mem_univ x)]
    exact (finsum_eq_sum_of_support_subset _ fun c hc => hfin.mem_toFinset.2 ⟨_, hc⟩).symm
  have hc : ∀ c, chartIntegral I μ (fun x => ∑ j ∈ S, D j x) c (ρ c) =
      ∑ j ∈ S, chartIntegral I μ (D j) c (ρ c) := fun c => by
    unfold chartIntegral
    rw [← integral_finsetSum _ fun j hj => (hpiece c j hj).1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => Finset.smul_sum)
  have hzero : (support fun c => chartIntegral I μ (fun x => ∑ j ∈ S, D j x) c (ρ c)) ⊆
      hfin.toFinset := fun c hc0 => by
    by_contra hn
    refine hc0 (chartIntegral_eq_zero I μ _ c _ fun x => .inl ?_)
    by_contra hx
    exact hn (hfin.mem_toFinset.2 ⟨x, hx⟩)
  refine (finsum_eq_sum_of_support_subset _ hzero).trans ?_
  rw [Finset.sum_congr rfl fun c _ => hc c, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_congr rfl fun c _ => (hpiece c j hj).2,
    ← integral_finsetSum _ fun c _ => hbdd c j hj]
  refine setIntegral_congr_fun (hU j hj) fun z _ => ?_
  show ∑ c ∈ hfin.toFinset, ρ c (g j z) • _ = _
  rw [← Finset.sum_smul, hsum, one_smul]

/-- **Integration through parametrizations**: the integral of a finite sum of forms with integrable
pull-backs, which need not be continuous, is the sum of the integrals of the pull-backs. -/
theorem integral_finsetSum_of_integrableOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (o : Orientation I M) {k : ℕ} {J : Type*} (S : Finset J)
    {α : J → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F}
    (h : k = finrank ℝ E) (b : Basis (Fin k) ℝ V) {g : J → V → M} {U : J → Set V}
    (hU : ∀ j ∈ S, MeasurableSet (U j))
    (hg : ∀ j ∈ S, ∀ z ∈ U j, MDifferentiableAt 𝓘(ℝ, V) I (g j) z)
    (hinj : ∀ j ∈ S, InjOn (g j) (U j))
    (hsurj : ∀ j ∈ S, ∀ x, I.IsInteriorPoint x → α j x ≠ 0 → x ∈ g j '' U j)
    (hint : ∀ j ∈ S, IntegrableOn (fun z => frameSign (o.toFun (g j z))
        (fun i => mfderiv 𝓘(ℝ, V) I (g j) z (b (Fin.cast h.symm i))) •
          α j (g j z) fun i => mfderiv 𝓘(ℝ, V) I (g j) z (b i)) (U j) b.addHaar) :
    integral I o (fun x => ∑ j ∈ S, α j x) = ∑ j ∈ S, ∫ z in U j, frameSign (o.toFun (g j z))
        (fun i => mfderiv 𝓘(ℝ, V) I (g j) z (b (Fin.cast h.symm i))) •
          α j (g j z) (fun i => mfderiv 𝓘(ℝ, V) I (g j) z (b i)) ∂b.addHaar := by
  obtain ⟨A, b', hb, hA⟩ := exists_equiv_basis (E := E) h b
  have he := A.toHomeomorph.measurableEmbedding
  have hUA : ∀ j ∈ S, MeasurableSet (A ⁻¹' U j) := fun j hj => A.continuous.measurable (hU j hj)
  have hgA : ∀ j ∈ S, ∀ x ∈ A ⁻¹' U j, HasMFDerivAt 𝓘(ℝ, E) I (g j ∘ A) x
      ((mfderiv 𝓘(ℝ, V) I (g j) (A x)).comp (A : E →L[ℝ] V)) := fun j hj x hx =>
    HasMFDerivAt.comp x (hg j hj _ hx).hasMFDerivAt (A : E →L[ℝ] V).hasMFDerivAt
  have heq : ∀ j ∈ S, EqOn ((fun z => frameSign (o.toFun (g j z))
      (fun i => mfderiv 𝓘(ℝ, V) I (g j) z (b (Fin.cast h.symm i))) •
        α j (g j z) fun i => mfderiv 𝓘(ℝ, V) I (g j) z (b i)) ∘ A)
      (fun x => |(mfderiv 𝓘(ℝ, E) I (g j ∘ A) x : E →L[ℝ] E).det| •
        formDensity I o (α j) h b' ((g j ∘ A) x)) (A ⁻¹' U j) := fun j hj x hx => by
    refine Eq.trans ?_ (frameSign_smul_apply_comp I o (α j) h b' (g j (A x))
      ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I (g j ∘ A) x) : E →ₗ[ℝ] E))
    have hd : ∀ i, mfderiv 𝓘(ℝ, E) I (g j ∘ A) x (b' i) =
        mfderiv 𝓘(ℝ, V) I (g j) (A x) (b (Fin.cast h.symm i)) := fun i => by
      rw [(hgA j hj x hx).mfderiv]
      exact congrArg (mfderiv 𝓘(ℝ, V) I (g j) (A x)) (hb i)
    show frameSign _ _ • _ = frameSign _ (fun i => mfderiv 𝓘(ℝ, E) I (g j ∘ A) x (b' i)) •
      α j (g j (A x)) fun i => mfderiv 𝓘(ℝ, E) I (g j ∘ A) x (b' (Fin.cast h i))
    simp only [hd]
    rfl
  have h1 : integral I o (fun x => ∑ j ∈ S, α j x) = chartSum I o (fun x => ∑ j ∈ S, α j x) h
      (finBasis ℝ E) (finBasis ℝ E).addHaar (fun c => ⇑((chartPartition I M).1 c)) id := by
    rw [integral, dif_pos h]
    rfl
  rw [h1, chartSum_basis I o _ h b' (finBasis ℝ E), chartSum_eq_finsum_chartIntegral]
  have h2 : formDensity I o (fun x => ∑ j ∈ S, α j x) h b' =
      fun x => ∑ j ∈ S, formDensity I o (α j) h b' x := funext fun x => by
    simp only [formDensity, ← Finset.smul_sum]
    congr 1
    exact ContinuousAlternatingMap.sum_apply _ _
  rw [h2]
  refine (finsum_chartIntegral_finsetSum I b'.addHaar S hUA
    (fun j hj x hx => (hgA j hj x hx).mdifferentiableAt)
    (fun j hj x hx y hy hxy => A.injective (hinj j hj hx hy hxy))
    (fun j hj => ((hA.integrableOn_comp_preimage he).2 (hint j hj)).congr_fun (heq j hj)
      (hUA j hj)) fun j hj x hx hne => ?_).trans (Finset.sum_congr rfl fun j hj => ?_)
  · obtain ⟨u, hu, hgu⟩ := hsurj j hj x hx fun h0 => hne (formDensity_eq_zero I o (α j) h b' h0)
    exact ⟨A.symm u, by simpa using hu, by simpa using hgu⟩
  · rw [← hA.setIntegral_preimage_emb he]
    exact (setIntegral_congr_fun (hUA j hj) (heq j hj)).symm

end Manifold

end
