/-
The integral of a form of top degree over a manifold with a frame, as an integral for the volume
measure of the frame.
-/
import Canon.Manifold.Integral
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Divergence.Frame

/-!
# Integrals of forms of top degree over a parallelised manifold

Let `M` be a compact manifold without boundary with a smooth frame `e` which, in a given order,
defines the orientation `o` at every point.  The integral `Manifold.integral I o α` of a form
`α` of top degree is then the integral of the function `α (e₁, …, eₙ)` for the volume measure
`Manifold.frameVolume e` of the frame: in every chart the density of this measure is the inverse
of the absolute value of the determinant of the frame, and the coefficient of `α` on the
coordinate frame is this determinant times `α (e₁, …, eₙ)`.

## Main results

* `Manifold.toReal_chartDensity_smul_apply_frame`: the pointwise identity in a chart.
* `Manifold.continuous_apply_frame`: the function `α (e₁, …, eₙ)` is continuous when `α` is
  continuous in charts.
* `Manifold.integral_eq_integral_frameVolume`: the integral of a form as an integral for the
  volume of the frame.
* `Manifold.integral_eq_integral_frameVolume_three`: the case of three-manifolds, with the frame
  indexed by `Fin 3`.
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
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- In the chart at `c`, the density of the volume of a frame times the value of a form of top
degree on the frame, taken in an order which defines the orientation, is the coefficient of the
density of the form. -/
theorem toReal_chartDensity_smul_apply_frame (o : Orientation I M)
    (he : IsLocalFrameOn I E ∞ e univ) (σ : ι ≃ Fin (finrank ℝ E))
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex σ).orientation = o.toFun x)
    {k : ℕ} (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    {c x : M} (hx : x ∈ (extChartAt I c).source) :
    (chartDensity e c (extChartAt I c x)).toReal •
        α x (fun i => e (σ.symm (Fin.cast h i)) x) =
      chartJac I c x • formDensity I o α h (finBasis ℝ E) x := by
  classical
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  -- the frame at `x` as a basis indexed as the basis of the model space
  set B : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    (he.toBasisAt (mem_univ x)).reindex σ with hB
  have hBapp : ∀ i, B i = e (σ.symm i) x := fun i => by
    rw [hB, Basis.reindex_apply, he.toBasisAt_coe]
  -- the linear map which carries the basis of the model space to the frame
  set T : E →ₗ[ℝ] E := (finBasis ℝ E).constr ℝ (fun i => (e (σ.symm i) x : E)) with hT
  have hTapp : ∀ i, T (finBasis ℝ E i) = e (σ.symm i) x := fun i =>
    (finBasis ℝ E).constr_basis ℝ _ i
  have hdetT : LinearMap.det T ≠ 0 := by
    have h1 := Basis.det_comp (finBasis ℝ E) T (finBasis ℝ E)
    rw [Basis.det_self, mul_one] at h1
    rw [← h1]
    have h2 : (⇑T ∘ ⇑(finBasis ℝ E)) = ⇑(show Basis (Fin (finrank ℝ E)) ℝ E from B) := by
      funext i
      exact (hTapp i).trans (hBapp i).symm
    rw [h2]
    exact ((finBasis ℝ E).isUnit_det (show Basis (Fin (finrank ℝ E)) ℝ E from B)).ne_zero
  -- the value of the form on the frame
  have hval : α x (fun i => e (σ.symm (Fin.cast h i)) x) =
      |LinearMap.det T| • formDensity I o α h (finBasis ℝ E) x := by
    have h1 := frameSign_smul_apply_comp I o α h (finBasis ℝ E) x T
    simp only [hTapp] at h1
    have h2 : frameSign (o.toFun x) (fun i => e (σ.symm i) x) = 1 := by
      have h3 : (fun i => e (σ.symm i) x) = ⇑B := funext fun i => (hBapp i).symm
      rw [h3]
      exact frameSign_basis_of_eq (ho x)
    rw [h2, one_smul] at h1
    exact h1
  -- the density of the volume of the frame
  set A : E →L[ℝ] E := tangentCoordChange I x c x with hA
  have hdens : (chartDensity e c (extChartAt I c x)).toReal =
      (|A.det| * |LinearMap.det T|)⁻¹ := by
    rw [chartDensity_extChartAt e hx]
    have h1 : (parallelepiped fun i => A (e i x)) =
        parallelepiped (⇑((A : E →ₗ[ℝ] E) ∘ₗ T) ∘ ⇑(finBasis ℝ E)) := by
      rw [← parallelepiped_comp_equiv (fun i => A (e i x)) σ.symm]
      congr 1
      funext i
      simp only [Function.comp_apply, LinearMap.comp_apply, hTapp]
      rfl
    rw [h1, Measure.addHaar_parallelepiped, Basis.det_comp, Basis.det_self, mul_one,
      LinearMap.det_comp, ENNReal.toReal_inv, ENNReal.toReal_ofReal (abs_nonneg _), abs_mul]
  -- the Jacobian factor
  have hjac : chartJac I c x = |A.det|⁻¹ := by
    have h1 : (tangentCoordChange I x c x).comp (tangentCoordChange I c x x) =
        ContinuousLinearMap.id ℝ E := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [tangentCoordChange_comp (I := I) ⟨⟨hx, mem_extChartAt_source (I := I) x⟩, hx⟩,
        tangentCoordChange_self (I := I) hx]
    have h2 := congrArg ContinuousLinearMap.det h1
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h2
    have h3 : A.det * (tangentCoordChange I c x x).det = 1 :=
      h2.trans (by simp [ContinuousLinearMap.det])
    unfold chartJac
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← abs_mul, mul_comm, h3, abs_one]
  rw [hdens, hval, hjac, smul_smul, mul_inv, mul_assoc,
    inv_mul_cancel₀ (abs_ne_zero.2 hdetT), mul_one]

/-- The value of a form of top degree, continuous in charts, on a smooth frame is a continuous
function. -/
theorem continuous_apply_frame [BoundarylessManifold I M] (o : Orientation I M)
    (he : IsLocalFrameOn I E ∞ e univ) (σ : ι ≃ Fin (finrank ℝ E))
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex σ).orientation = o.toFun x)
    {k : ℕ} {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (h : k = finrank ℝ E) :
    Continuous fun x => α x (fun i => e (σ.symm (Fin.cast h i)) x) := by
  refine continuous_iff_continuousAt.2 fun c => ContinuousOn.continuousAt ?_
    (extChartAt_source_mem_nhds (I := I) c)
  have h1 : ContinuousOn (fun x => chartJac I c x • formDensity I o α h (finBasis ℝ E) x)
      (extChartAt I c).source := isContinuousDensity_formDensity I o hα h (finBasis ℝ E) c
  have h2 : ContinuousOn (fun x => (chartDensity e c (extChartAt I c x)).toReal)
      (extChartAt I c).source :=
    (contDiffOn_toReal_chartDensity he c).continuousOn.comp (continuousOn_extChartAt c)
      fun x hx => (extChartAt I c).map_source hx
  have hne : ∀ x ∈ (extChartAt I c).source,
      (chartDensity e c (extChartAt I c x)).toReal ≠ 0 := fun x hx =>
    (toReal_chartDensity_pos he c ((extChartAt I c).map_source hx)).ne'
  refine ((h2.inv₀ hne).smul h1).congr fun x hx => ?_
  show α x (fun i => e (σ.symm (Fin.cast h i)) x) =
    (chartDensity e c (extChartAt I c x)).toReal⁻¹ •
      (chartJac I c x • formDensity I o α h (finBasis ℝ E) x)
  rw [← toReal_chartDensity_smul_apply_frame I o he σ ho α h hx, smul_smul,
    inv_mul_cancel₀ (hne x hx), one_smul]

/-- **Integration over a parallelised manifold.**  Let `M` be a compact manifold without
boundary with a smooth frame `e`, ordered by `σ` so that it defines the orientation `o` at every
point.  The integral over `M` of a form `α` of top degree which is continuous in charts is the
integral, for the volume measure of the frame, of the function `α (e₁, …, eₙ)`. -/
theorem integral_eq_integral_frameVolume [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    [MeasurableSpace M] [BorelSpace M] (o : Orientation I M)
    (he : IsLocalFrameOn I E ∞ e univ) (σ : ι ≃ Fin (finrank ℝ E))
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex σ).orientation = o.toFun x)
    {k : ℕ} (h : k = finrank ℝ E) {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F}
    (hα : ContinuousInCharts I α) :
    integral I o α = ∫ x, α x (fun i => e (σ.symm (Fin.cast h i)) x) ∂frameVolume e := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  set G : M → F := fun x => α x (fun i => e (σ.symm (Fin.cast h i)) x) with hG
  have hGc : Continuous G := continuous_apply_frame I o he σ ho hα h
  set ρ := (chartPartition I M).1 with hρ
  have hsub : ∀ c, tsupport (ρ c) ⊆ (chartAt H c).source := (chartPartition I M).2
  have hint : ∀ c : M, Integrable (fun x => ρ c x • G x) (frameVolume e) := fun c =>
    ((ρ c).contMDiff.continuous.smul hGc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- each chart integral is an integral for the volume of the frame
  have hpiece : ∀ c : M, chartIntegral I (finBasis ℝ E).addHaar
      (formDensity I o α h (finBasis ℝ E)) c (ρ c) = ∫ x, ρ c x • G x ∂frameVolume e := by
    intro c
    have hzero : ∀ x, x ∉ (chartAt H c).source → ρ c x • G x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hsub c hx')), zero_smul]
    have ha : ∫ x, ρ c x • G x ∂frameVolume e = ∫ x, ρ c x • G x ∂chartVolume e c := by
      rw [← frameVolume_restrict_chartAt_source e c]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x hx).symm
    have hmeas : AEStronglyMeasurable (fun x => ρ c x • G x) (chartVolume e c) := by
      rw [← frameVolume_restrict_chartAt_source e c]
      exact (hint c).aestronglyMeasurable.restrict
    rw [ha, integral_chartVolume he c hmeas]
    unfold chartIntegral
    refine setIntegral_congr_fun (measurableSet_extChartAt_target I c) fun y hy => ?_
    have hx := (extChartAt I c).map_target hy
    have key := toReal_chartDensity_smul_apply_frame I o he σ ho α h hx
    rw [(extChartAt I c).right_inv hy] at key
    show (ρ c _ * chartJac I c _) • formDensity I o α h (finBasis ℝ E) _ =
      (chartDensity e c y).toReal • (ρ c _ • G _)
    rw [mul_smul, ← key, smul_comm]
  -- only finitely many functions of the partition of unity do not vanish
  have hfin : {c | (support (ρ c) ∩ univ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  have hsupp : ∀ c, c ∉ hfin.toFinset → ∀ x, ρ c x = 0 := by
    intro c hc x
    by_contra hne
    exact hc (hfin.mem_toFinset.2 ⟨x, hne, mem_univ x⟩)
  unfold integral
  rw [dif_pos h]
  refine (chartSum_eq_finsum_chartIntegral I o α h (finBasis ℝ E) (finBasis ℝ E).addHaar
    (fun c => ⇑(ρ c)) id).trans ?_
  simp only [id, hpiece]
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
      by_contra hcn
      refine hc ?_
      simp [hsupp c hcn],
    ← integral_finsetSum _ fun c _ => hint c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∑ c ∈ hfin.toFinset, ρ c x • G x = G x
  rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
      by_contra hcn
      exact hc (hsupp c hcn x),
    ρ.sum_eq_one (mem_univ x), one_smul]

/-- **Integration over a parallelised three-manifold.**  On a compact three-manifold without
boundary with a smooth frame `e 0, e 1, e 2` which defines the orientation at every point, the
integral of a `3`-form `α` which is continuous in charts is the integral of the function
`α (e 0, e 1, e 2)` for the volume measure of the frame. -/
theorem integral_eq_integral_frameVolume_three {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
    (o : Orientation I M) {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {α : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] F} (hα : ContinuousInCharts I α) :
    integral I o α = ∫ x, α x ![e 0 x, e 1 x, e 2 x] ∂frameVolume e := by
  rw [integral_eq_integral_frameVolume I o he (finCongr finrank_euclideanSpace_fin.symm) ho
    finrank_euclideanSpace_fin.symm hα]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show α x _ = α x _
  congr 1
  funext i
  fin_cases i <;> rfl

end Manifold
