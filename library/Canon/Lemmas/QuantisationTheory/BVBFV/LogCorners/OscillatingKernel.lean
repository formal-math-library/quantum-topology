/-
A bounded kernel on pairs of distinct points of the circle that oscillates at the diagonal.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamKernelNull
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.TameDomination
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# An oscillating kernel

The cosine of the reciprocal of the distance of two points of the circle is smooth on the pairs
of distinct points and bounded by one.  A bounded function which is continuous on the
configurations of distinct points gives, wedged with smooth forms, integrands that are absolutely
integrable over configurations.  Nothing here depends on a definition of regular functionals.

## Main definitions

* `QuantisationTheory.BVBFV.oscillatingKernel`: the kernel.
* `QuantisationTheory.BVBFV.chartConfigurations`: the coordinates of tuples of distinct points in a
  product of charts.

## Main results

* `QuantisationTheory.BVBFV.contDiffOn_oscillatingKernel`: smoothness off the diagonal.
* `QuantisationTheory.BVBFV.contDiffOn_constOfIsEmpty_comp`: the same for the form of degree zero.
* `QuantisationTheory.BVBFV.isConfigurationIntegrable_boundedKernel`: integrability.
-/

open MeasureTheory Module Set Function Manifold
open BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The coordinates in the product of the charts at `e` of the tuples of distinct points. -/
def chartConfigurations (e : Fin m → N) : Set (PowerVector n m) :=
  {v | (∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target) ∧
    Injective fun r => (extChartAt (𝓡 n) (e r)).symm (v r)}

/-- The coordinates of tuples of distinct points form an open set. -/
theorem isOpen_chartConfigurations [T2Space N] (e : Fin m → N) :
    IsOpen (chartConfigurations (n := n) e) := by
  refine isOpen_iff_mem_nhds.2 fun v hv => ?_
  have hc : ∀ r, ContinuousAt
      (fun w : PowerVector n m => (extChartAt (𝓡 n) (e r)).symm (w r)) v := fun r =>
    (continuousAt_extChartAt_symm'' (hv.1 r)).comp (f := fun w : PowerVector n m => w r)
      (continuous_apply r).continuousAt
  have h1 : ∀ r, ∀ᶠ w : PowerVector n m in 𝓝 v, w r ∈ (extChartAt (𝓡 n) (e r)).target := fun r =>
    (continuous_apply r).continuousAt.eventually_mem
      ((isOpen_extChartAt_target (I := 𝓡 n) (e r)).mem_nhds (hv.1 r))
  have h2 : ∀ r s, ∀ᶠ w : PowerVector n m in 𝓝 v, r ≠ s →
      (extChartAt (𝓡 n) (e r)).symm (w r) ≠ (extChartAt (𝓡 n) (e s)).symm (w s) := fun r s => by
    by_cases hrs : r = s
    · exact Filter.Eventually.of_forall fun w h => absurd hrs h
    · exact (((hc r).prodMk (hc s)).eventually_mem
        (isClosed_diagonal.isOpen_compl.mem_nhds fun h => hrs (hv.2 h))).mono fun w hw _ => hw
  filter_upwards [Filter.eventually_all.2 h1,
    Filter.eventually_all.2 fun r => Filter.eventually_all.2 (h2 r)] with w hw hw'
  exact ⟨hw, fun r s h => by_contra fun hrs => hw' r s hrs h⟩

/-- The cosine of the reciprocal of the distance of two points of the circle. -/
def oscillatingKernel (y : Fin 2 → Circle) : ℝ :=
  Real.cos ‖(y 0 : ℂ) - y 1‖⁻¹

/-- The kernel is bounded by one. -/
theorem abs_oscillatingKernel_le (y : Fin 2 → Circle) : |oscillatingKernel y| ≤ 1 :=
  Real.abs_cos_le_one _

/-- The plane has dimension two. -/
local instance : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

/-- The kernel is smooth on the pairs of distinct points. -/
theorem contDiffOn_oscillatingKernel (e : Fin 2 → Circle) :
    ContDiffOn ℝ ∞ (fun v : PowerVector 1 2 =>
        oscillatingKernel fun r => (extChartAt (𝓡 1) (e r)).symm (v r))
      (chartConfigurations (n := 1) e) := by
  have hcoord : ∀ r, ContDiffOn ℝ ∞
      (fun v : PowerVector 1 2 => (((extChartAt (𝓡 1) (e r)).symm (v r) : Circle) : ℂ))
      (chartConfigurations (n := 1) e) := fun r =>
    ((contMDiffOn_iff_contDiffOn.1
      ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := 𝓡 1) (e r)))).comp
      (contDiff_apply ℝ (EuclideanSpace ℝ (Fin 1)) r).contDiffOn) fun v hv => hv.1 r
  have hne : ∀ v ∈ chartConfigurations (n := 1) e,
      (((extChartAt (𝓡 1) (e 0)).symm (v 0) : Circle) : ℂ) -
        (((extChartAt (𝓡 1) (e 1)).symm (v 1) : Circle) : ℂ) ≠ 0 := fun v hv =>
    sub_ne_zero.2 fun h => zero_ne_one (hv.2 (Subtype.ext h))
  exact Real.contDiff_cos.comp_contDiffOn ((((hcoord 0).sub (hcoord 1)).norm ℝ hne).inv
    fun v hv => norm_ne_zero_iff.2 (hne v hv))

/-- A smooth function as a form of degree zero, pulled back by any maps, is smooth. -/
theorem contDiffOn_constOfIsEmpty_comp {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : X → ℝ}
    {s : Set X} (hf : ContDiffOn ℝ ∞ f s) (L : X → V →L[ℝ] W) :
    ContDiffOn ℝ ∞ (fun x => (ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0)
      (f x)).compContinuousLinearMap (L x)) s :=
  ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ V ℝ (Fin 0)).toContinuousLinearEquiv.contDiff
    |>.comp_contDiffOn hf).congr fun _ _ => rfl

variable [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- **A bounded kernel wedged with smooth forms is absolutely integrable** over configurations:
`h` is a function of `m` points, bounded and continuous where they are distinct, and the `k`
forms sit at the points `place`. -/
theorem isConfigurationIntegrable_boundedKernel (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) {h : (Fin m → N) → ℝ} {C : ℝ} (hC : ∀ y, |h y| ≤ C)
    (hh : ∀ e : Fin m → N, ContinuousOn (fun v : PowerVector n m =>
      h fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) (chartConfigurations (n := n) e))
    (place : Fin k → Fin m) {q : Fin k → ℕ}
    {β : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hβ : ∀ a, IsSmoothForm (𝓡 n) (β a)) :
    IsConfigurationIntegrable oM oN
      fun (_ : Fin 0 → M) y (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        (wedgeValue (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector n m) (Fin 0)
            (h y)⟩ :: List.ofFn fun a => (⟨q a, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a)]→L[ℝ] ℝ
              from β a (y (place a))).compContinuousLinearMap
              (ContinuousLinearMap.proj (place a))⟩ : HomForm (PowerVector n m)))
          (fun r => (w r).2) : ℂ) := by
  have hwedge : ∀ (l : List (HomForm (PowerVector n m))) (d : ℕ),
      ∃ Ω : PowerVector n m [⋀^Fin d]→ₗ[ℝ] ℝ, ∀ v : Fin d → PowerVector n m,
        wedgeValue l v = Ω v := by
    intro l d
    unfold wedgeValue
    split
    · next hd =>
      subst hd
      exact ⟨ContinuousAlternatingMap.toAlternatingMap _, fun _ => rfl⟩
    · exact ⟨0, fun _ => rfl⟩
  have hform : ∀ l : List (HomForm (PowerVector n m)),
      ∃ Ω : ConfigurationVector n 0 m [⋀^Fin (0 * (n + 1) + m * n)]→ₗ[ℝ] ℂ,
        ∀ w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m,
          ((wedgeValue l (fun r => (w r).2) : ℝ) : ℂ) = Ω w := by
    intro l
    obtain ⟨Ω, hΩ⟩ := hwedge l (0 * (n + 1) + m * n)
    refine ⟨(Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ).compAlternatingMap (Ω.compLinearMap
      (LinearMap.snd ℝ (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) (PowerVector n m))), fun w => ?_⟩
    rw [hΩ]
    rfl
  refine ⟨fun _ y _ _ _ => hform _, ?_⟩
  intro c e
  classical
  set pt : PowerVector n m → Fin m → N := fun v r => (extChartAt (𝓡 n) (e r)).symm (v r)
  set T : Set (PowerVector n m) := chartConfigurations (n := n) e
  have hTm : MeasurableSet T := (isOpen_chartConfigurations e).measurableSet
  set ρ : Fin m → N → ℝ := fun r => (Manifold.chartPartition (𝓡 n) N).1 (e r)
  set A : PowerVector n m → ℝ := fun v => (∏ r, ρ r (pt v r)) *
    ∏ r, Manifold.frameSign (oN.toFun (pt v r)) fun a =>
      tangentCoordChange (𝓡 n) (e r) (pt v r) (pt v r)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)
  set W : PowerVector n m → ℝ := fun v => wedgeValue ((List.finRange k).map fun a =>
    (⟨q a, (formInChartB (𝓡 n) (e (place a)) (β a) (v (place a))).compContinuousLinearMap
      (ContinuousLinearMap.proj (place a))⟩ : HomForm (PowerVector n m))) (seamBasis n m)
  set box : Set (PowerVector n m) := univ.pi fun r => (extChartAt (𝓡 n) (e r)).target
  have hW : ContinuousOn W box := by
    refine continuousOn_wedgeValue _ q _ (fun a _ => ?_) _ continuousOn_const
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ)
      (ContinuousLinearMap.proj (place a) :
        PowerVector n m →L[ℝ] EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn
      (((hβ a (e (place a))).continuousOn).comp (continuous_apply (place a)).continuousOn
        fun v hv => hv (place a) (mem_univ _))
  have hρsrc : ∀ r, tsupport (ρ r) ⊆ (extChartAt (𝓡 n) (e r)).source := fun r => by
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡 n) N).2 (e r)
  let Q : Set (PowerVector n m) := univ.pi fun r => extChartAt (𝓡 n) (e r) '' tsupport (ρ r)
  have hQ : IsCompact Q := isCompact_univ_pi fun r =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (e r)).mono (hρsrc r))
  have hQbox : Q ⊆ box := fun v hv r _ => by
    obtain ⟨x, hx, hxv⟩ := hv r (mem_univ r)
    exact hxv ▸ (extChartAt (𝓡 n) (e r)).map_source (hρsrc r hx)
  obtain ⟨R, hR⟩ := hQ.exists_bound_of_continuousOn (hW.mono hQbox)
  have hpt : ∀ r, ContinuousOn (fun v => pt v r) T := fun r =>
    (continuousOn_extChartAt_symm (e r)).comp (continuous_apply r).continuousOn
      fun v (hv : v ∈ T) => hv.1 r
  have hA : ContinuousOn A T := by
    refine (continuousOn_finsetProd _ fun r _ =>
      ((Manifold.chartPartition (𝓡 n) N).1 (e r)).contMDiff.continuous.comp_continuousOn
        (hpt r)).mul (continuousOn_finsetProd _ fun r _ => ?_)
    have hs := (continuousOn_frameSign_tangentCoordChange (𝓡 n) oN (e r)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm))).comp (hpt r)
      fun v (hv : v ∈ T) => (extChartAt (𝓡 n) (e r)).map_target (hv.1 r)
    simpa [Function.comp_def] using hs
  have hA1 : ∀ v, |A v| ≤ 1 := fun v => by
    simp only [A, abs_mul, Finset.abs_prod]
    refine mul_le_one₀ (Finset.prod_le_one (fun r _ => abs_nonneg _) fun r _ => ?_)
      (Finset.prod_nonneg fun r _ => abs_nonneg _) (le_of_eq (Finset.prod_eq_one fun r _ =>
        abs_frameSign _ _))
    rw [abs_of_nonneg ((Manifold.chartPartition (𝓡 n) N).1.nonneg _ _)]
    exact (Manifold.chartPartition (𝓡 n) N).1.le_one _ _
  set G : PowerVector n m → ℂ := fun v => ((A v * (h (pt v) * W v) : ℝ) : ℂ)
  have hG : ContinuousOn G T := Complex.continuous_ofReal.comp_continuousOn
    (hA.mul ((hh e).mul (hW.mono fun v hv r _ => hv.1 r)))
  have hzero : ∀ v ∈ T \ (T ∩ Q), G v = 0 := fun v hv => by
    have h0 : ∏ r, ρ r (pt v r) = 0 := by
      by_contra hne
      exact hv.2 ⟨hv.1, fun r _ => ⟨_, subset_tsupport _
        (Finset.prod_ne_zero_iff.1 hne r (Finset.mem_univ r)),
        (extChartAt (𝓡 n) (e r)).right_inv (hv.1.1 r)⟩⟩
    show ((A v * (h (pt v) * W v) : ℝ) : ℂ) = 0
    rw [show A v = 0 from mul_eq_zero_of_left h0 _, zero_mul, Complex.ofReal_zero]
  have hTQ : MeasurableSet (T ∩ Q) := hTm.inter hQ.isClosed.measurableSet
  have hTQfin : volume (T ∩ Q) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt hQ.measure_lt_top).ne
  have hint : IntegrableOn G T := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := T ∩ Q) ?_ hTm hzero
    refine Integrable.mono' (integrableOn_const (C := |C| * |R|) hTQfin)
      ((hG.mono inter_subset_left).aestronglyMeasurable hTQ) ?_
    filter_upwards [ae_restrict_mem hTQ] with v hv
    show ‖((A v * (h (pt v) * W v) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul (A v), abs_mul (h (pt v))]
    exact (mul_le_of_le_one_left (by positivity) (hA1 v)).trans
      (mul_le_mul ((hC _).trans (le_abs_self _)) ((hR v hv.2).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _))
  have : IsFiniteMeasure (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) :=
    ⟨by simp [volume_pi]⟩
  refine ((Integrable.comp_snd hint
    (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))))).mono_measure
      (le_of_eq ?_)).congr ?_
  · have hset : configurationTarget (n := n) c e = univ ×ˢ T := by
      ext u
      exact ⟨fun h => ⟨mem_univ _, h.2.1, h.2.2.2⟩,
        fun h => ⟨fun v => v.elim0, h.2.1, injective_of_subsingleton _, h.2.2⟩⟩
    rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  · refine Filter.Eventually.of_forall fun u => ?_
    change ((A u.2 * (h (pt u.2) * W u.2) : ℝ) : ℂ) = configurationIntegrand oM oN _ c e u
    simp only [configurationIntegrand, configurationSign, Finset.univ_eq_empty, Finset.prod_empty,
      one_mul, snd_configurationFrame_eq]
    rw [Complex.ofReal_mul]
    refine congrArg _ (congrArg Complex.ofReal ?_)
    rw [wedgeValue_cons_scalar, ← wedgeValue_map_comp, List.map_ofFn, List.ofFn_eq_map]
    refine congrArg₂ (· * ·) (by simp [pt]) (congrArg (fun l => wedgeValue l _) ?_)
    refine List.map_congr_left fun a _ => congrArg (Sigma.mk (q a)) ?_
    ext w
    rfl

end QuantisationTheory.BVBFV

end
