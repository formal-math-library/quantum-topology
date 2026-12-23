/-
One bulk point and boundary points of dimension zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.OnePointIntegral
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral

/-!
# One bulk point and finitely many boundary points

For a finite boundary of dimension zero, the integral over one bulk point and distinct boundary
points of a function of the latter times a one-form of the former is the signed sum of the function
times the integral of the form, if the product is absolutely integrable.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_onePoint_of_dim_zero`
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N] [Fintype N]

/-- The integrand of a one-form in the chart at a point, with the partition of unity. -/
def chartTerm (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M)
    (α : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℝ) (c : M)
    (z : EuclideanSpace ℝ (Fin (0 + 1))) : ℝ :=
  ((Manifold.chartPartition (𝓡∂ (0 + 1)) M).1 c ((extChartAt (𝓡∂ (0 + 1)) c).symm z) *
      Manifold.frameSign (oM.toFun ((extChartAt (𝓡∂ (0 + 1)) c).symm z)) fun a =>
        tangentCoordChange (𝓡∂ (0 + 1)) c ((extChartAt (𝓡∂ (0 + 1)) c).symm z)
          ((extChartAt (𝓡∂ (0 + 1)) c).symm z) (stdBasis (0 + 1) a)) *
    α ((extChartAt (𝓡∂ (0 + 1)) c).symm z) fun a =>
      tangentCoordChange (𝓡∂ (0 + 1)) c ((extChartAt (𝓡∂ (0 + 1)) c).symm z)
        ((extChartAt (𝓡∂ (0 + 1)) c).symm z) (EuclideanSpace.single a 1)

set_option synthInstance.maxHeartbeats 200000 in
omit [T2Space N] [CompactSpace N] [Fintype N] in
/-- The integral of a one-form in the coordinates of the standard basis. -/
theorem integral_eq_finsum_chartTerm (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M)
    (α : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℝ) :
    Manifold.integral (𝓡∂ (0 + 1)) oM α =
      ∑ᶠ c, ∫ z in (extChartAt (𝓡∂ (0 + 1)) c).target, chartTerm oM α c z := by
  have h : 0 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1))) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0 + 1)).symm
  rw [show Manifold.integral (𝓡∂ (0 + 1)) oM α = Manifold.chartSum (𝓡∂ (0 + 1)) oM α h
        (stdBasis (0 + 1)) (stdBasis (0 + 1)).addHaar
        (fun c => ⇑((Manifold.chartPartition (𝓡∂ (0 + 1)) M).1 c)) id by
      rw [Manifold.chartSum_basis _ _ _ _ (finBasis ℝ _) (stdBasis (0 + 1))]
      unfold Manifold.integral
      rw [dif_pos h]
      rfl, stdBasis_addHaar]
  unfold Manifold.chartSum chartTerm
  simp only [stdBasis_apply, id_eq, smul_eq_mul]
  rfl

omit [Fintype N] in
/-- The weighted integrand in a chart of the bulk point and of the boundary points. -/
theorem configurationIntegrand_onePoint (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M)
    (oN : Manifold.Orientation (𝓡 0) N) {m : ℕ} (f : (Fin m → N) → ℝ)
    (α : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℝ) (c : M) (e : Fin m → N)
    (u : ConfigurationVector 0 1 m) :
    configurationIntegrand oM oN
        (fun x y w => ((f y * α (x 0) fun a => (w (Fin.cast (by simp) a)).1 0 : ℝ) : ℂ))
        (fun _ => c) e u =
      (((∏ v, pointSign oN (e v)) * f e * chartTerm oM α c (u.1 0) : ℝ) : ℂ) := by
  have hpt : ∀ (e : N) (z : EuclideanSpace ℝ (Fin 0)), (extChartAt (𝓡 0) e).symm z = e :=
    fun e z => Subsingleton.elim (extChartAt (𝓡 0) e e) z ▸
      (extChartAt (𝓡 0) e).left_inv (mem_extChartAt_source e)
  have hρ : ∀ e : N, (Manifold.chartPartition (𝓡 0) N).1 e e = 1 := by
    intro e
    have hsum := (Manifold.chartPartition (𝓡 0) N).1.sum_eq_one (Set.mem_univ e)
    rw [finsum_eq_single _ e] at hsum
    · exact hsum
    intro x hx
    by_contra hne
    have hs : e ∈ (chartAt (EuclideanSpace ℝ (Fin 0)) x).source :=
      (Manifold.chartPartition (𝓡 0) N).2 x (subset_tsupport _ hne)
    exact hx ((chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn (mem_chart_source _ x) hs
      (Subsingleton.elim _ _))
  have hframe : (fun a : Fin (0 + 1) => (configurationFrame (fun _ : Fin 1 => c)
      (fun v => (extChartAt (𝓡∂ (0 + 1)) c).symm (u.1 v)) e e
      (Fin.cast (by simp) a : Fin (1 * (0 + 1) + m * 0))).1 0) =
      fun a => tangentCoordChange (𝓡∂ (0 + 1)) c ((extChartAt (𝓡∂ (0 + 1)) c).symm (u.1 0))
        ((extChartAt (𝓡∂ (0 + 1)) c).symm (u.1 0)) (EuclideanSpace.single a 1) := by
    funext a
    have ha : (Fin.cast (by simp) a : Fin (1 * (0 + 1) + m * 0)) =
        Fin.castAdd (m * 0) (finProdFinEquiv ((0 : Fin 1), a)) := by
      apply Fin.ext
      simp [finProdFinEquiv]
    rw [ha]
    simp only [configurationFrame, coordinateIndex, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_apply_apply, Pi.single_eq_same]
  simp only [configurationIntegrand, configurationSign, Fin.prod_univ_one, hpt, hρ,
    Finset.prod_const_one, mul_one]
  rw [hframe]
  have hsign : (∏ x, Manifold.frameSign (oN.toFun ((extChartAt (𝓡 0) (e x)).symm (u.2 x))) fun a =>
      tangentCoordChange (𝓡 0) (e x) (e x) (e x)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) =
      ∏ v, pointSign oN (e v) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    generalize hy : (extChartAt (𝓡 0) (e v)).symm (u.2 v) = y
    rw [hpt] at hy
    subst hy
    refine congrArg _ (funext fun a => ?_)
    exact (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0
  erw [hsign]
  simp only [chartTerm, stdBasis_apply]
  push_cast
  ring

omit [Fintype N] in
open Classical in
/-- One chart of the bulk point and of the boundary points. -/
theorem setIntegral_onePoint_chart (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M)
    (oN : Manifold.Orientation (𝓡 0) N) {m : ℕ} (f : (Fin m → N) → ℝ)
    (α : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℝ) (c : M) (e : Fin m → N) :
    ∫ u in configurationTarget (n := 0) (fun _ : Fin 1 => c) e,
      configurationIntegrand oM oN
        (fun x y w => ((f y * α (x 0) fun a => (w (Fin.cast (by simp) a)).1 0 : ℝ) : ℂ))
        (fun _ => c) e u =
    (((if Function.Injective e then (∏ v, pointSign oN (e v)) * f e else 0) *
      ∫ z in (extChartAt (𝓡∂ (0 + 1)) c).target, chartTerm oM α c z : ℝ) : ℂ) := by
  have hpt : ∀ (e : N) (z : EuclideanSpace ℝ (Fin 0)), (extChartAt (𝓡 0) e).symm z = e :=
    fun e z => Subsingleton.elim (extChartAt (𝓡 0) e e) z ▸
      (extChartAt (𝓡 0) e).left_inv (mem_extChartAt_source e)
  let π : ConfigurationVector 0 1 m ≃ᵐ EuclideanSpace ℝ (Fin (0 + 1)) :=
    { toFun := fun u => u.1 0
      invFun := fun z => (fun _ => z, 0)
      left_inv := fun u => Prod.ext
        (funext fun i => congrArg u.1 (Subsingleton.elim (α := Fin 1) _ _))
        (funext fun _ => Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      measurable_toFun := (measurable_pi_apply 0).comp measurable_fst
      measurable_invFun := (measurable_pi_lambda _ fun _ => measurable_id).prodMk measurable_const }
  have hπ : MeasurePreserving π volume volume := by
    have h1 : MeasurePreserving (Prod.fst : ConfigurationVector 0 1 m → _) volume volume := by
      refine ⟨measurable_fst, ?_⟩
      rw [Measure.volume_eq_prod, Measure.map_fst_prod, volume_pi, Measure.pi_univ]
      have hpoint : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
        have h :=
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
          (s := univ) MeasurableSet.univ.nullMeasurableSet
        rw [preimage_univ] at h
        rw [h]
        simp [volume_pi]
      simp [hpoint, volume_pi]
    exact (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin (0 + 1)))).comp h1
  have hy : ∀ u : ConfigurationVector 0 1 m,
      (fun v => (extChartAt (𝓡 0) (e v)).symm (u.2 v)) = e := fun u => funext fun v => hpt _ _
  by_cases he : Function.Injective e
  · rw [if_pos he, ← integral_const_mul, ← integral_complex_ofReal]
    have ht : configurationTarget (n := 0) (fun _ : Fin 1 => c) e =
        π ⁻¹' (extChartAt (𝓡∂ (0 + 1)) c).target := by
      ext u
      exact ⟨fun hu => hu.1 0, fun hu => ⟨fun v => (Subsingleton.elim (α := Fin 1) 0 v) ▸ hu,
        fun v => Subsingleton.elim (extChartAt (𝓡 0) (e v) (e v)) (u.2 v) ▸
          mem_extChartAt_target (e v),
        Function.injective_of_subsingleton _, (hy u).symm ▸ he⟩⟩
    rw [ht, ← hπ.setIntegral_preimage_emb π.measurableEmbedding]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
      configurationIntegrand_onePoint oM oN f α c e u)
  · have hempty : configurationTarget (n := 0) (fun _ : Fin 1 => c) e = ∅ :=
      eq_empty_of_forall_notMem fun u hu => he (hy u ▸ hu.2.2.2)
    simp [hempty, if_neg he]

open Classical in
/-- One bulk point and distinct boundary points of dimension zero. -/
theorem configurationIntegral_onePoint_of_dim_zero (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M)
    (oN : Manifold.Orientation (𝓡 0) N) {m : ℕ} (f : (Fin m → N) → ℝ)
    (α : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℝ)
    (hF : IsConfigurationIntegrable (k := 1) (m := m) oM oN
      (fun x y w => ((f y * α (x 0) fun a => (w (Fin.cast (by simp) a)).1 0 : ℝ) : ℂ))) :
    configurationIntegral (k := 1) (m := m) oM oN
        (fun x y w => ((f y * α (x 0) fun a => (w (Fin.cast (by simp) a)).1 0 : ℝ) : ℂ)) =
      (((∑ e : Fin m → N, if Function.Injective e then (∏ v, pointSign oN (e v)) * f e else 0) *
        Manifold.integral (𝓡∂ (0 + 1)) oM α : ℝ) : ℂ) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset M, ∀ c, c ∉ S → ∀ z,
      (Manifold.chartPartition (𝓡∂ (0 + 1)) M).1 c z = 0 := by
    refine ⟨((Manifold.chartPartition (𝓡∂ (0 + 1))
      M).1.locallyFinite.finite_nonempty_of_compact).toFinset, fun c hc z => ?_⟩
    by_contra hne
    exact hc (Set.Finite.mem_toFinset _ |>.2 ⟨z, hne⟩)
  have hJ : ∀ c ∉ S, ∫ z in (extChartAt (𝓡∂ (0 + 1)) c).target, chartTerm oM α c z = 0 :=
    fun c hc => by simp [chartTerm, hS c hc]
  unfold configurationIntegral
  rw [if_pos hF]
  let q : M × (Fin m → N) ≃ (Fin 1 → M) × (Fin m → N) :=
    ⟨fun p => (fun _ => p.1, p.2), fun ce => (ce.1 0, ce.2), fun _ => rfl, fun ce =>
      Prod.ext (funext fun i => congrArg ce.1 (Subsingleton.elim (α := Fin 1) _ _)) rfl⟩
  rw [← finsum_comp_equiv q]
  simp only [q, Equiv.coe_fn_mk, setIntegral_onePoint_chart]
  rw [finsum_eq_sum_of_support_subset _ (s := S ×ˢ Finset.univ) fun p hp => ?_,
    integral_eq_finsum_chartTerm,
    finsum_eq_sum_of_support_subset _ (s := S) fun c hc => ?_, Finset.sum_product,
    Finset.sum_mul_sum, Finset.sum_comm]
  · push_cast
    rfl
  · by_contra hc'
    exact hc (hJ c (by simpa using hc'))
  · by_contra hp'
    apply hp
    simp only [hJ p.1 (fun h => hp' (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)), mul_zero,
      Complex.ofReal_zero]

end QuantisationTheory.BVBFV

end
