/-
Integration of absolutely integrable forms through parametrizations of the interior.
-/
import Canon.Lemmas.Manifold.Integral.InteriorParametrization

/-!
# Integrable forms and parametrizations of the interior

A form of top degree on a compact oriented manifold with corners need not be continuous at the
boundary.  If it is a finite sum of forms, each supported in the image of an injective map of a part
of a vector space, and the pull-backs of these forms are absolutely integrable, then its integral is
the sum of the integrals of the pull-backs.

## Main results

* `Manifold.integral_sum_eq_sum_setIntegral`
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A density which is absolutely integrable in a parametrization of its support is so in every
chart, after multiplication by a continuous function supported in the chart. -/
theorem chartIntegral_eq_setIntegral_of_integrableOn (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : M → F} (c : M) {f : M → ℝ} (hf : Continuous f) (hfc : support f ⊆ (extChartAt I c).source)
    {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hD : IntegrableOn (fun z => |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z)) U μ)
    (hnull : μ {y | y ∈ (extChartAt I c).target ∧ D ((extChartAt I c).symm y) ≠ 0 ∧
      (extChartAt I c).symm y ∉ g '' U} = 0) :
    IntegrableOn (fun y => (f ((extChartAt I c).symm y) *
        chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y))
      (extChartAt I c).target μ ∧
      IntegrableOn (fun z => f (g z) •
        |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z)) U μ ∧
      chartIntegral I μ D c f =
        ∫ z in U, f (g z) • |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z) ∂μ := by
  have hcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hmeas := measurableSet_inter_preimage_source I hU hcont c
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  have hfD : IntegrableOn (fun z => f (g z) •
      |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z)) U μ :=
    Integrable.bdd_smul hD C ((hf.comp_continuousOn hcont).aestronglyMeasurable hU)
      (.of_forall fun z => hC _ ⟨g z, rfl⟩)
  have heq : EqOn (fun z => |((tangentCoordChange I (g z) c (g z)).comp
      (mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E)).det| •
        ((f ((extChartAt I c).symm (extChartAt I c (g z))) *
          chartJac I c ((extChartAt I c).symm (extChartAt I c (g z)))) •
            D ((extChartAt I c).symm (extChartAt I c (g z)))))
      (fun z => f (g z) • |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z))
      (U ∩ g ⁻¹' (extChartAt I c).source) := fun z hz =>
    (abs_det_smul_chart_integrand I D c f hz.2).trans (mul_smul _ _ _)
  have hae : ∀ᵐ y ∂μ, y ∈ (extChartAt I c).target \
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' (g '' U)) →
        (f ((extChartAt I c).symm y) * chartJac I c ((extChartAt I c).symm y)) •
          D ((extChartAt I c).symm y) = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hnull
    simp only [mem_ofPred_eq, Classical.not_imp] at hy
    exact ⟨hy.1.1, fun h0 => hy.2 (by rw [h0, smul_zero]), fun h => hy.1.2 ⟨hy.1.1, h⟩⟩
  have ht := (measurableSet_extChartAt_target I c).nullMeasurableSet (μ := μ)
  refine ⟨IntegrableOn.of_ae_sdiff_eq_zero ((integrableOn_chart_iff_parametrization I μ c hU hg
    hinj _).2 ((hfD.mono_set inter_subset_left).congr_fun heq.symm hmeas)) ht hae, hfD, ?_⟩
  rw [chartIntegral, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero ht inter_subset_left hae,
    setIntegral_chart_eq_parametrization I μ c hU hg hinj, setIntegral_congr_fun hmeas heq]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU inter_subset_left
    fun z hz => ?_).symm
  have h0 : f (g z) = 0 := by
    by_contra hne
    exact hz.2 ⟨hz.1, hfc hne⟩
  rw [h0, zero_smul]

variable [T2Space M]

private theorem integral_sum_eq_sum_setIntegral_model (o : Orientation I M) {k : ℕ} {ι : Type*}
    (S : Finset ι) {α : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) {g : ι → E → M} {U : ι → Set E}
    (hU : ∀ i ∈ S, MeasurableSet (U i))
    (hg : ∀ i ∈ S, ∀ z ∈ U i, MDifferentiableAt 𝓘(ℝ, E) I (g i) z)
    (hinj : ∀ i ∈ S, InjOn (g i) (U i))
    (hsurj : ∀ i ∈ S, ∀ x, I.IsInteriorPoint x → α i x ≠ 0 → x ∈ g i '' U i)
    (hint : ∀ i ∈ S, IntegrableOn (fun z => frameSign (o.toFun (g i z))
      (fun j => mfderiv 𝓘(ℝ, E) I (g i) z (b j)) •
        α i (g i z) fun j => mfderiv 𝓘(ℝ, E) I (g i) z (b (Fin.cast h j))) (U i) b.addHaar) :
    integral I o (fun x => ∑ i ∈ S, α i x) = ∑ i ∈ S, ∫ z in U i, frameSign (o.toFun (g i z))
      (fun j => mfderiv 𝓘(ℝ, E) I (g i) z (b j)) •
        α i (g i z) (fun j => mfderiv 𝓘(ℝ, E) I (g i) z (b (Fin.cast h j))) ∂b.addHaar := by
  classical
  set ρ := (chartPartition I M).1.toPartitionOfUnity
  have hρ : ρ.IsSubordinate fun c => (extChartAt I c).source := chartPartition_isSubordinate I
  have hfin : {c | (support (ρ c)).Nonempty}.Finite := ρ.locallyFinite.finite_nonempty_of_compact
  have hzero : ∀ c, c ∉ hfin.toFinset → ∀ x, ρ c x = 0 := fun c hc x => by
    by_contra hx
    exact hc (hfin.mem_toFinset.2 ⟨x, hx⟩)
  have hden : formDensity I o (fun x => ∑ i ∈ S, α i x) h b =
      fun x => ∑ i ∈ S, formDensity I o (α i) h b x := funext fun x => by
    simp only [formDensity, ← Finset.smul_sum]
    exact congrArg _ (ContinuousAlternatingMap.sum_apply _ _)
  have hpull : ∀ i z, frameSign (o.toFun (g i z)) (fun j => mfderiv 𝓘(ℝ, E) I (g i) z (b j)) •
      α i (g i z) (fun j => mfderiv 𝓘(ℝ, E) I (g i) z (b (Fin.cast h j))) =
        |(mfderiv 𝓘(ℝ, E) I (g i) z : E →L[ℝ] E).det| • formDensity I o (α i) h b (g i z) :=
    fun i z => frameSign_smul_apply_comp I o (α i) h b (g i z)
      ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I (g i) z) : E →ₗ[ℝ] E)
  simp only [hpull] at hint ⊢
  have hpiece := fun i (hi : i ∈ S) c =>
    chartIntegral_eq_setIntegral_of_integrableOn I b.addHaar (D := formDensity I o (α i) h b) c
      (ρ c).continuous ((subset_tsupport _).trans (hρ c)) (hU i hi) (hg i hi) (hinj i hi)
      (hint i hi) <| by
        refine measure_mono_null ?_ (measure_boundary_eq_zero I b.addHaar c)
        exact fun y hy => ⟨hy.1, by_contra fun hb => hy.2.2 (hsurj i hi _
          ((I.isInteriorPoint_iff_not_isBoundaryPoint _).2 hb)
            fun h0 => hy.2.1 (formDensity_eq_zero I o (α i) h b h0))⟩
  have h1 : integral I o (fun x => ∑ i ∈ S, α i x) = chartSum I o (fun x => ∑ i ∈ S, α i x) h
      (finBasis ℝ E) (finBasis ℝ E).addHaar (fun c => ⇑(ρ c)) id := by
    rw [integral, dif_pos h]
    rfl
  rw [h1, chartSum_basis I o _ h b (finBasis ℝ E), chartSum_eq_finsum_chartIntegral, hden,
    finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
      by_contra hc'
      exact hc (chartIntegral_eq_zero I _ _ _ _ fun x => Or.inl (hzero c hc' x))]
  simp only [chartIntegral, Finset.smul_sum, id]
  rw [Finset.sum_congr rfl fun c _ => integral_finsetSum S fun i hi => (hpiece i hi c).1,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine (Finset.sum_congr rfl fun c _ => (hpiece i hi c).2.2).trans
    ((integral_finsetSum _ fun c _ => (hpiece i hi c).2.1).symm.trans
      (setIntegral_congr_fun (hU i hi) fun z _ => ?_))
  have hsum : ∑ c ∈ hfin.toFinset, ρ c (g i z) = 1 := by
    rw [← ρ.sum_eq_one (mem_univ (g i z))]
    exact (finsum_eq_sum_of_support_subset _ fun c hc => hfin.mem_toFinset.2 ⟨_, hc⟩).symm
  simp only [← Finset.sum_smul, hsum, one_smul]

/-- **Integration through parametrizations**: the integral over a compact oriented manifold with
corners of a finite sum of forms of top degree is the sum of the integrals of their pull-backs by
injective maps of parts of a vector space, if each map reaches all interior points at which its form
is nonzero and the pull-backs are absolutely integrable. -/
theorem integral_sum_eq_sum_setIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (o : Orientation I M) {k : ℕ} {ι : Type*} (S : Finset ι)
    {α : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (h : k = finrank ℝ E)
    (b : Basis (Fin k) ℝ V) {g : ι → V → M} {U : ι → Set V} (hU : ∀ i ∈ S, MeasurableSet (U i))
    (hg : ∀ i ∈ S, ∀ z ∈ U i, MDifferentiableAt 𝓘(ℝ, V) I (g i) z)
    (hinj : ∀ i ∈ S, InjOn (g i) (U i))
    (hsurj : ∀ i ∈ S, ∀ x, I.IsInteriorPoint x → α i x ≠ 0 → x ∈ g i '' U i)
    (hint : ∀ i ∈ S, IntegrableOn (fun z => frameSign (o.toFun (g i z))
      (fun j => mfderiv 𝓘(ℝ, V) I (g i) z (b (Fin.cast h.symm j))) •
        α i (g i z) fun j => mfderiv 𝓘(ℝ, V) I (g i) z (b j)) (U i) b.addHaar) :
    integral I o (fun x => ∑ i ∈ S, α i x) = ∑ i ∈ S, ∫ z in U i, frameSign (o.toFun (g i z))
      (fun j => mfderiv 𝓘(ℝ, V) I (g i) z (b (Fin.cast h.symm j))) •
        α i (g i z) (fun j => mfderiv 𝓘(ℝ, V) I (g i) z (b j)) ∂b.addHaar := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  let A : E ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by
    rw [← h, finrank_eq_card_basis b, Fintype.card_fin])
  let b' : Basis (Fin (finrank ℝ E)) ℝ E := (b.map A.symm.toLinearEquiv).reindex (finCongr h)
  have hb : ∀ j, A (b' j) = b (Fin.cast h.symm j) := fun j => by simp [b']
  have hA : MeasurePreserving A b'.addHaar b.addHaar := by
    refine ⟨A.continuous.measurable, ?_⟩
    rw [Basis.map_addHaar, ← Basis.addHaar_reindex b (finCongr h)]
    exact congrArg Basis.addHaar (Basis.eq_of_apply_eq fun j =>
      (hb j).trans (Basis.reindex_apply b (finCongr h) j).symm)
  have hAe := A.toHomeomorph.measurableEmbedding
  have hgA : ∀ i ∈ S, ∀ x ∈ A ⁻¹' U i, HasMFDerivAt 𝓘(ℝ, E) I (g i ∘ A) x
      ((mfderiv 𝓘(ℝ, V) I (g i) (A x)).comp (A : E →L[ℝ] V)) := fun i hi x hx =>
    HasMFDerivAt.comp x (hg i hi _ hx).hasMFDerivAt (A : E →L[ℝ] V).hasMFDerivAt
  have hd : ∀ i ∈ S, ∀ x ∈ A ⁻¹' U i, ∀ j, mfderiv 𝓘(ℝ, E) I (g i ∘ A) x (b' j) =
      mfderiv 𝓘(ℝ, V) I (g i) (A x) (b (Fin.cast h.symm j)) := fun i hi x hx j => by
    rw [(hgA i hi x hx).mfderiv]
    exact congrArg (mfderiv 𝓘(ℝ, V) I (g i) (A x)) (hb j)
  have hUA : ∀ i ∈ S, MeasurableSet (A ⁻¹' U i) := fun i hi => A.continuous.measurable (hU i hi)
  have heq : ∀ i ∈ S, EqOn (fun x => frameSign (o.toFun ((g i ∘ A) x))
      (fun j => mfderiv 𝓘(ℝ, E) I (g i ∘ A) x (b' j)) •
        α i ((g i ∘ A) x) fun j => mfderiv 𝓘(ℝ, E) I (g i ∘ A) x (b' (Fin.cast h j)))
      ((fun z => frameSign (o.toFun (g i z))
        (fun j => mfderiv 𝓘(ℝ, V) I (g i) z (b (Fin.cast h.symm j))) •
          α i (g i z) fun j => mfderiv 𝓘(ℝ, V) I (g i) z (b j)) ∘ A) (A ⁻¹' U i) :=
    fun i hi x hx => by
      simp only [hd i hi x hx]
      rfl
  rw [integral_sum_eq_sum_setIntegral_model I o S h b' (g := fun i => g i ∘ A) hUA
    (fun i hi x hx => (hgA i hi x hx).mdifferentiableAt)
    (fun i hi x hx y hy hxy => A.injective (hinj i hi hx hy hxy)) (fun i hi x hx hα => ?_)
    fun i hi => ((hA.integrableOn_comp_preimage hAe).2 (hint i hi)).congr_fun (heq i hi).symm
      (hUA i hi)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hA.setIntegral_preimage_emb hAe]
    exact setIntegral_congr_fun (hUA i hi) (heq i hi)
  · obtain ⟨u, hu, rfl⟩ := hsurj i hi x hx hα
    exact ⟨A.symm u, by simpa using hu, by simp⟩

end Manifold
