/-
The exterior derivative of the integral of a form along a closed factor.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.ProductForm.FibreIntegral

/-!
# Stokes' theorem for integration along a closed factor

The integral of a form along a closed factor of positive dimension commutes with the exterior
derivative.

## Main result

* `Manifold.extDeriv_fibreIntegral`
-/

open Module Set Function MeasureTheory Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] {m q : ℕ}
  {Θ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ}

/-- The fibre integral, read in a chart of the base. -/
theorem formInChartB_fibreIntegral (hΘ : IsSmoothForm (I.prod J) Θ) (o : Orientation J N)
    (h : q + finrank ℝ F = m) (x₀ : M) {ζ : E} (hζ : ζ ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ (fibreIntegral o Θ h) ζ =
      ∑ c ∈ (finite_partition_ne_zero (chartPartition J N).1.toPartitionOfUnity).toFinset,
        ∫ z, fibreTermInChart o Θ h x₀ c ζ z ∂(finBasis ℝ F).addHaar := by
  set p := (extChartAt I x₀).symm ζ
  set T : (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ :=
    compContinuousLinearMapCLM (tangentCoordChange I x₀ p p)
  change T (∑ c ∈ _, ∫ z, fibreTerm o Θ h c p z ∂_) = _
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← T.integral_comp_comm (integrable_fibreTerm hΘ o h c p)]
  exact integral_congr_ae (Eventually.of_forall fun z => (fibreTermInChart_eq o h x₀ c hζ z).symm)

/-- The exterior derivative of the fibre integral at a point is the integral of the derivatives of
the slices with the vectors of the closed factor fixed. -/
theorem extDeriv_fibreIntegral_apply (hΘ : IsSmoothForm (I.prod J) Θ) (o : Orientation J N)
    (h : q + finrank ℝ F = m) {l : ℕ} (hl : l = finrank ℝ F) (hlm : q + l = m) (x : M)
    (u : Fin (q + 1) → TangentSpace I x) {A : (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] ℝ}
    (hA : ∀ y w, A y w = extDeriv I (sliceLeft Θ hlm y w) x u) :
    extDeriv I (fibreIntegral o Θ h) x u = integral J o A := by
  subst hl
  set ζ₀ := extChartAt I x x
  have hζ₀ : ζ₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have ht : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  set S := (finite_partition_ne_zero (chartPartition J N).1.toPartitionOfUnity).toFinset
  set μ := (finBasis ℝ F).addHaar
  let T : N → E → F → E [⋀^Fin q]→L[ℝ] ℝ := fibreTermInChart o Θ h x
  let K : N → Set F := fun c => extChartAt J c '' tsupport ((chartPartition J N).1 c)
  let D : N → F → E →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ := fun c z => fderiv ℝ (fun ζ => T c ζ z) ζ₀
  have hK : ∀ c, IsCompact (K c) := fun c => (contDiffOn_fibreTermInChart hΘ o h x c).1
  have h0 : ∀ c ζ z, z ∉ K c → T c ζ z = 0 := fun c =>
    (contDiffOn_fibreTermInChart hΘ o h x c).2.1
  have hT : ∀ c, ContDiffOn ℝ 1 (fun p : E × F => T c p.1 p.2)
      ((extChartAt I x).target ×ˢ univ) := fun c =>
    (contDiffOn_fibreTermInChart hΘ o h x c).2.2.of_le (by simp)
  have hD : ∀ c z, (fderivWithin ℝ (fun p : E × F => T c p.1 p.2)
      ((extChartAt I x).target ×ˢ univ) (ζ₀, z)).comp (ContinuousLinearMap.inl ℝ E F) = D c z := by
    intro c z
    have hn : (extChartAt I x).target ×ˢ univ ∈ 𝓝 (ζ₀, z) :=
      (ht.prod isOpen_univ).mem_nhds ⟨hζ₀, mem_univ z⟩
    rw [fderivWithin_of_mem_nhds hn]
    exact ((((hT c).differentiableOn one_ne_zero).differentiableAt hn).hasFDerivAt.comp ζ₀
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) ζ₀ z)).fderiv.symm
  have hG : ∀ c, HasFDerivAt (fun ζ => ∫ z, T c ζ z ∂μ) (∫ z in K c, D c z ∂μ) ζ₀ := fun c => by
    have hg := ParametricSetIntegral.hasFDerivAt_setIntegral (μ := μ) ht uniqueDiffOn_univ (hK c)
      (subset_univ _) (continuousOn_const (c := (1 : ℝ))) (hT c) hζ₀
    simp only [one_smul, hD] at hg
    refine hg.congr_of_eventuallyEq (Eventually.of_forall fun ζ => ?_)
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (h0 c ζ)).symm
  let Λ : (E →L[ℝ] E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (show Fin (q + 1) → E from u)).comp
      (alternatizeUncurryFinCLM ℝ E ℝ)
  have h1 : extDeriv I (fibreIntegral o Θ h) x u = Λ (∑ c ∈ S, ∫ z in K c, D c z ∂μ) := by
    have hd : HasFDerivAt (formInChartB I x (fibreIntegral o Θ h))
        (∑ c ∈ S, ∫ z in K c, D c z ∂μ) ζ₀ :=
      (HasFDerivAt.fun_sum fun c _ => hG c).congr_of_eventuallyEq
        (eventually_of_mem (ht.mem_nhds hζ₀) fun ζ hζ => formInChartB_fibreIntegral hΘ o h x hζ)
    change alternatizeUncurryFin (fderivWithin ℝ (formInChartB I x (fibreIntegral o Θ h))
      (range I) ζ₀) (show Fin (q + 1) → E from u) = _
    rw [I.range_eq_univ, fderivWithin_univ, hd.fderiv]
    rfl
  have hu : (fun b => tangentCoordChange I x x x (show E from u b)) = u := funext fun b =>
    tangentCoordChange_self (I := I) (v := (show E from u b)) (mem_extChartAt_source x)
  have hsmul : ∀ (a : ℝ) (g : E → E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (q + 1) → E),
      _root_.extDeriv (fun ζ => a • g ζ) ζ₀ v =
        a • extDerivWithin g (extChartAt I x).target ζ₀ v := fun a g v => by
    rw [extDerivWithin, fderivWithin_of_isOpen ht hζ₀]
    exact congrArg (fun f : E [⋀^Fin (q + 1)]→L[ℝ] ℝ => f v) (_root_.extDeriv_smul a g)
  have h2 : ∀ c, ∀ z ∈ (extChartAt J c).target, Λ (D c z) =
      ((chartPartition J N).1 c ((extChartAt J c).symm z) *
        frameSign (o.toFun ((extChartAt J c).symm z)) (chartFrame J c ((extChartAt J c).symm z))) •
          A ((extChartAt J c).symm z) (chartFrame J c ((extChartAt J c).symm z)) := by
    intro c z hz
    have hy := (extChartAt J c).map_target hz
    have h3 := extDeriv_sliceLeft_apply_chart hΘ h (mem_extChartAt_source x) hy
      (show Fin (q + 1) → E from u) (finBasis ℝ F)
    rw [hu, (extChartAt J c).right_inv hz] at h3
    rw [hA]
    refine Eq.trans ?_ (congrArg (_ • ·) h3.symm)
    refine Eq.trans ?_ (hsmul _ _ _)
    exact congrArg (fun g => _root_.extDeriv g ζ₀ (show Fin (q + 1) → E from u))
      (funext fun ζ => if_pos hz)
  rw [h1, _root_.map_sum, integral_eq_sum_chartTerm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsub : K c ⊆ (extChartAt J c).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact (extChartAt J c).map_source (chartPartition_isSubordinate J c hy)
  have hDc : Continuous (D c) := by
    rw [← funext (hD c)]
    exact (((hT c).continuousOn_fderivWithin (ht.uniqueDiffOn.prod uniqueDiffOn_univ)
      le_rfl).comp_continuous (Continuous.prodMk_right ζ₀) fun z => ⟨hζ₀, mem_univ z⟩).clm_comp
        continuous_const
  rw [← Λ.integral_comp_comm (hDc.continuousOn.integrableOn_compact (hK c))]
  rw [setIntegral_congr_fun (hK c).measurableSet fun z hz => h2 c z (hsub hz)]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target J c)
    hsub fun z hz => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport (f := (chartPartition J N).1 c)
    fun hy => hz.2 ⟨_, hy, (extChartAt J c).right_inv hz.1⟩, zero_mul, zero_smul]

/-- **Stokes' theorem along a closed factor**: the integral of a form along a closed factor of
positive dimension commutes with the exterior derivative. -/
theorem extDeriv_fibreIntegral (hF : finrank ℝ F ≠ 0) (hΘ : IsSmoothForm (I.prod J) Θ)
    (o : Orientation J N) (h : q + finrank ℝ F = m) (h' : q + 1 + finrank ℝ F = m + 1) :
    extDeriv I (fibreIntegral o Θ h) = fibreIntegral o (extDeriv (I.prod J) Θ) h' := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hF
  funext x
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hlk : q + 1 + l = m := by omega
  have hR : IsSmoothForm J (sliceRight Θ hlk x u) := isSmoothForm_sliceRight hΘ hlk x u
  have hcast : ∀ {r : ℕ} (_ : r = finrank ℝ F) (hrm : q + 1 + r = m + 1),
      integral J o (sliceRight (extDeriv (I.prod J) Θ) h' x u) =
        integral J o (sliceRight (extDeriv (I.prod J) Θ) hrm x u) := by
    rintro r rfl hrm
    rfl
  have hA := isSmoothForm_sliceRight hΘ.extDeriv (show q + 1 + (l + 1) = m + 1 by omega) x u
  have h1 := integral_extDeriv_eq_zero o hl.symm hR
  rw [fibreIntegral_apply hΘ.extDeriv o h' x u, hcast hl.symm (by omega),
    extDeriv_fibreIntegral_apply hΘ o h hl.symm (by omega) x u
    (A := sliceRight (extDeriv (I.prod J) Θ) (by omega) x u +
      (-(-1 : ℝ) ^ (q + 1)) • extDeriv J (sliceRight Θ hlk x u)) fun y w => ?_]
  · have h2 := integral_add_of_continuousInCharts J o hA.continuousInCharts
      (hR.extDeriv.const_smul (-(-1 : ℝ) ^ (q + 1))).continuousInCharts hl.symm
    rw [integral_smul_top o hl.symm, h1, smul_zero, add_zero] at h2
    exact h2
  · have h3 := extDeriv_apply_prod hΘ (show q + 1 + (l + 1) = m + 1 by omega) (by omega) hlk x y u w
    rw [← sliceRight_apply] at h3
    change sliceRight (extDeriv (I.prod J) Θ) _ x u y w +
      (-(-1 : ℝ) ^ (q + 1)) * extDeriv J (sliceRight Θ hlk x u) y w = _
    rw [h3, smul_eq_mul]
    ring

end Manifold
