/-
Tests for the smooth topology on differential forms.
-/
import Canon.Manifold.SmoothFormTopology
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.SmoothFormTopology.Charts
import Canon.Lemmas.Manifold.SmoothFormTopology.Space
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Tests for the smooth topology on differential forms

Convergence is uniform convergence on compact subsets of every chart of all derivatives; values
at points depend continuously on the form and separate forms, so the topology is Hausdorff.  For
smooth forms any charts covering the manifold give the same convergence, and the smooth forms of a
closed manifold are a Fréchet space.  On the line, the functions `n⁻¹ sin (n x)` converge uniformly
to zero but not in the smooth topology, the functions `n⁻¹ x` converge in it although not
uniformly, `n⁻² cos (n x)` converge with their first derivatives but not in it, and bumps that move
to the origin converge with all derivatives at every point but not in it.  On a line with
preferred charts of varying scale the multiples of `dx` tend to zero: forms are read with the
change of tangent coordinates.
-/

namespace Manifold.SmoothFormTopologyTest

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Forms converge exactly when all their derivatives in all charts converge uniformly on the
compact subsets of the charts. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι}
    {F : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} :
    Tendsto F l (@nhds _ (smoothFormTopology I M V k) η) ↔
      ∀ (x₀ : M) (j : ℕ) (K : Set E), IsCompact K → K ⊆ (extChartAt I x₀).target →
        TendstoUniformlyOn
          (fun i => iteratedFDerivWithin ℝ j (formInChartB I x₀ (F i)) (extChartAt I x₀).target)
          (iteratedFDerivWithin ℝ j (formInChartB I x₀ η) (extChartAt I x₀).target) l K := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf,
    Filter.tendsto_comap_iff]
  refine forall₂_congr fun x₀ j => ?_
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact ⟨fun h K hK hKs => h K ⟨hK, hKs⟩, fun h K hK => h K hK.1 hK.2⟩

/-- A form read in the preferred chart at a point has there the value of the form. -/
theorem formInChartB_self (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : M)
    (v : Fin k → E) :
    formInChartB I x η (extChartAt I x x) v = η x v := by
  rw [formInChart_apply, extChartAt_to_inv]
  refine congrArg (η x) (funext fun i => ?_)
  exact tangentCoordChange_self (mem_extChartAt_source x)

/-- The value of a form on given tangent vectors depends continuously on the form. -/
theorem continuous_apply (x : M) (v : Fin k → TangentSpace I x) :
    @Continuous _ _ (smoothFormTopology I M V k) _
      (fun η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V => η x v) := by
  let := smoothFormTopology I M V k
  have hz : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have h1 : Continuous (fun η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V =>
      UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ (extChartAt I x).target}
        (iteratedFDerivWithin ℝ 0 (formInChartB I x η) (extChartAt I x).target)) :=
    continuous_iInf_dom (i := x) (continuous_iInf_dom (i := 0) continuous_induced_dom)
  have h2 := (UniformOnFun.uniformContinuous_eval_of_mem
    (β := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) (E [⋀^Fin k]→L[ℝ] V))
    (𝔖 := {K | IsCompact K ∧ K ⊆ (extChartAt I x).target})
    (Set.mem_singleton (extChartAt I x x))
    ⟨isCompact_singleton, Set.singleton_subset_iff.mpr hz⟩).continuous
  have h3 : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E)
      (E [⋀^Fin k]→L[ℝ] V) => m 0 (v : Fin k → E)) :=
    (continuous_eval_const (F := E [⋀^Fin k]→L[ℝ] V) (v : Fin k → E)).comp
      (continuous_eval_const 0)
  refine (h3.comp (h2.comp h1)).congr fun η => ?_
  refine Eq.trans ?_ (formInChartB_self η x v)
  simp only [Function.comp_apply, Function.eval, UniformOnFun.toFun_ofFun,
    iteratedFDerivWithin_zero_apply]

/-- The smooth topology is Hausdorff. -/
theorem t2Space : @T2Space _ (smoothFormTopology I M V k) := by
  let := smoothFormTopology I M V k
  refine ⟨fun η η' hne => ?_⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  obtain ⟨v, hv⟩ : ∃ v, η x v ≠ η' x v := by
    by_contra h
    push Not at h
    exact hx (ContinuousAlternatingMap.ext h)
  exact separated_by_continuous (continuous_apply x v) hv

/-- A form plus a small multiple of a smooth form tends to the form: scalar multiples of a
smooth form tend to zero with the scalar. -/
theorem tendsto_smul {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : IsSmoothForm I η) (hU : ∀ x₀ : M, UniqueDiffOn ℝ (extChartAt I x₀).target) :
    Tendsto (fun c : ℝ => c • η) (𝓝 0) (@nhds _ (smoothFormTopology I M V k) 0) := by
  refine tendsto_iff.2 fun x₀ j K hK hKs => ?_
  have hjc : ContinuousOn
      (iteratedFDerivWithin ℝ j (formInChartB I x₀ η) (extChartAt I x₀).target)
      (extChartAt I x₀).target :=
    (hη x₀).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) (hU x₀)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hjc.mono hKs)
  have hzero : ∀ z ∈ K, iteratedFDerivWithin ℝ j
      (formInChartB I x₀ (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V))
      (extChartAt I x₀).target z = 0 := fun z _ => by
    rw [formInChart_zero, show (0 : E → E [⋀^Fin k]→L[ℝ] V) = fun _ => 0 from rfl,
      iteratedFDerivWithin_fun_zero]
    rfl
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hsmall : ∀ᶠ c : ℝ in 𝓝 0, |c| * (|C| + 1) < ε := by
    have h : Tendsto (fun c : ℝ => |c| * (|C| + 1)) (𝓝 0) (𝓝 0) :=
      (continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)
    exact h.eventually_lt_const hε
  filter_upwards [hsmall] with c hc z hz
  have hsm : iteratedFDerivWithin ℝ j (formInChartB I x₀ (c • η)) (extChartAt I x₀).target z =
      c • iteratedFDerivWithin ℝ j (formInChartB I x₀ η) (extChartAt I x₀).target z := by
    rw [formInChart_smul]
    exact iteratedFDerivWithin_const_smul_apply
      (((hη x₀).of_le (by exact_mod_cast le_top)).contDiffWithinAt (hKs hz)) (hU x₀) (hKs hz)
  rw [hzero z hz, hsm, dist_zero_left, norm_smul, Real.norm_eq_abs]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)) hc
  exact le_trans (hC z hz) (le_trans (le_abs_self C) (by linarith))

end General

/-! ### Closed manifolds and any charts -/

section Boundaryless

open SmoothForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}

/-- A form read in a chart of the smooth structure: its pull-back to the image of the chart. -/
def readIn (e : OpenPartialHomeomorph X E)
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) : E → E [⋀^Fin k]→L[ℝ] V :=
  pullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm η

/-- The preferred charts play no part: for any charts of the smooth structure that cover the
manifold, smooth forms converge exactly when, read in these charts, they converge with all their
derivatives uniformly on compact sets. -/
theorem tendsto_iff_of_cover {C : Set (OpenPartialHomeomorph X E)}
    (hC : C ⊆ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (hcov : ∀ x : X, ∃ e ∈ C, x ∈ e.source)
    {ι : Type*} {l : Filter ι} {F : ι → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (hF : ∀ i, IsSmoothForm 𝓘(ℝ, E) (F i)) (hη : IsSmoothForm 𝓘(ℝ, E) η) :
    Tendsto F l (@nhds _ (smoothFormTopology 𝓘(ℝ, E) X V k) η) ↔
      ∀ e ∈ C, ∀ (j : ℕ) (K : Set E), IsCompact K → K ⊆ e.target →
        TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ j (readIn e (F i)) e.target)
          (iteratedFDerivWithin ℝ j (readIn e η) e.target) l K :=
  tendsto_nhds_iff_of_cover hC hcov hF hη

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Sums of smooth forms depend continuously on the two forms. -/
theorem tendsto_add {ι : Type*} {l : Filter ι}
    {F G : ι → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    {η ζ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (hF : ∀ i, IsSmoothForm 𝓘(ℝ, E) (F i)) (hG : ∀ i, IsSmoothForm 𝓘(ℝ, E) (G i))
    (hη : IsSmoothForm 𝓘(ℝ, E) η) (hζ : IsSmoothForm 𝓘(ℝ, E) ζ)
    (h : Tendsto F l (@nhds _ (smoothFormTopology 𝓘(ℝ, E) X V k) η))
    (h' : Tendsto G l (@nhds _ (smoothFormTopology 𝓘(ℝ, E) X V k) ζ)) :
    Tendsto (fun i => F i + G i) l (@nhds _ (smoothFormTopology 𝓘(ℝ, E) X V k) (η + ζ)) := by
  let : TopologicalSpace ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) :=
    smoothFormTopology 𝓘(ℝ, E) X V k
  have := (locallyConvexSpace (E := E) (X := X) (V := V) (k := k)).1
  have h₁ : Tendsto (fun i => (⟨F i, hF i⟩ : smoothForms E X V k)) l (𝓝 ⟨η, hη⟩) :=
    tendsto_subtype_rng.2 h
  have h₂ : Tendsto (fun i => (⟨G i, hG i⟩ : smoothForms E X V k)) l (𝓝 ⟨ζ, hζ⟩) :=
    tendsto_subtype_rng.2 h'
  exact tendsto_subtype_rng.1 (h₁.add h₂)

/-- The smooth forms of a closed manifold are a Fréchet space: a locally convex Hausdorff space,
first countable and complete. -/
theorem isFrechetSpace [CompactSpace X] : letI := smoothFormTopology 𝓘(ℝ, E) X V k
    ∃ _ : IsTopologicalAddGroup (smoothForms E X V k), ContinuousSMul ℝ (smoothForms E X V k) ∧
      LocallyConvexSpace ℝ (smoothForms E X V k) ∧ T2Space (smoothForms E X V k) ∧
      FirstCountableTopology (smoothForms E X V k) ∧
      @CompleteSpace (smoothForms E X V k) (IsTopologicalAddGroup.rightUniformSpace _) := by
  let : TopologicalSpace ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) :=
    smoothFormTopology 𝓘(ℝ, E) X V k
  have := t2Space (I := 𝓘(ℝ, E)) (M := X) (V := V) (k := k)
  exact ⟨locallyConvexSpace.1, locallyConvexSpace.2.1, locallyConvexSpace.2.2, inferInstance,
    firstCountableTopology, completeSpace⟩

end Boundaryless

/-! ### Functions on the line -/

section Line

/-- A function on the line, as a form of degree zero. -/
def ofFun (f : ℝ → ℝ) : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 0]→L[ℝ] ℝ := fun x =>
  show ℝ [⋀^Fin 0]→L[ℝ] ℝ from ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (f x)

/-- The function read in the chart of the line is itself. -/
theorem formInChartB_ofFun (f : ℝ → ℝ) (x₀ : ℝ) :
    formInChartB 𝓘(ℝ, ℝ) x₀ (ofFun f) =
      fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (f z) := by
  rw [formInChart_modelSpace]
  rfl

/-- The chart of the line is all of the line. -/
theorem target_eq (x₀ : ℝ) : (extChartAt 𝓘(ℝ, ℝ) x₀).target = univ := by
  simp [chartAt_self_eq]

/-- Convergence in the smooth topology bounds first derivatives: if functions tend to zero in it
then their derivatives at the origin do. -/
theorem tendsto_deriv_of_tendsto {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, DifferentiableAt ℝ (f n) 0)
    (h : Tendsto (fun n => ofFun (f n)) atTop
      (@nhds _ (smoothFormTopology 𝓘(ℝ, ℝ) ℝ ℝ 0) (ofFun 0))) :
    Tendsto (fun n => deriv (f n) 0) atTop (𝓝 0) := by
  have h1 := tendsto_iff.1 h (0 : ℝ) 1 {0} isCompact_singleton (by rw [target_eq]; simp)
  have h2 := h1.tendsto_at (mem_singleton (0 : ℝ))
  let L : ℝ →L[ℝ] ℝ [⋀^Fin 0]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).toContinuousLinearEquiv
  have h3 := (((continuous_eval_const (F := ℝ [⋀^Fin 0]→L[ℝ] ℝ) (![] : Fin 0 → ℝ)).comp
    (continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ)
      (ℝ [⋀^Fin 0]→L[ℝ] ℝ)) (fun _ => (1 : ℝ)))).tendsto _).comp h2
  have key : ∀ g : ℝ → ℝ, DifferentiableAt ℝ g 0 →
      iteratedFDerivWithin ℝ 1 (formInChartB 𝓘(ℝ, ℝ) (0 : ℝ) (ofFun g))
        (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target 0 (fun _ => 1) ![] = deriv g 0 := by
    intro g hg
    rw [formInChartB_ofFun, target_eq, iteratedFDerivWithin_univ, iteratedFDeriv_one_apply]
    change fderiv ℝ (L ∘ g) 0 1 ![] = _
    rw [fderiv_comp _ L.differentiableAt hg, L.fderiv]
    rfl
  have h4 : Tendsto (fun n => deriv (f n) 0) atTop (𝓝 (deriv (0 : ℝ → ℝ) 0)) := by
    rw [← key 0 (differentiableAt_const 0)]
    exact h3.congr fun n => key (f n) (hf n)
  simpa using h4

/-- Uniform convergence does not suffice: `(n + 1)⁻¹ sin ((n + 1) x)` tends to zero uniformly on
the line, but not in the smooth topology, its derivative at the origin being one. -/
theorem sin_not_tendsto :
    TendstoUniformly (fun (n : ℕ) (x : ℝ) => ((n : ℝ) + 1)⁻¹ * Real.sin (((n : ℝ) + 1) * x))
        (fun _ => 0) atTop ∧
      ¬ Tendsto
        (fun n : ℕ => ofFun fun x => ((n : ℝ) + 1)⁻¹ * Real.sin (((n : ℝ) + 1) * x)) atTop
        (@nhds _ (smoothFormTopology 𝓘(ℝ, ℝ) ℝ ℝ 0) (ofFun 0)) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const hε] with n hn x
    rw [dist_zero_left, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    rw [one_div] at hn
    calc ((n : ℝ) + 1)⁻¹ * |Real.sin (((n : ℝ) + 1) * x)| ≤ ((n : ℝ) + 1)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ < ε := by rwa [mul_one]
  · have hd : ∀ n : ℕ, HasDerivAt
        (fun x : ℝ => ((n : ℝ) + 1)⁻¹ * Real.sin (((n : ℝ) + 1) * x)) 1 0 := by
      intro n
      have := (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)).sin).const_mul ((n : ℝ) + 1)⁻¹
      simpa [inv_mul_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0)] using this
    have hl := tendsto_deriv_of_tendsto (fun n => (hd n).differentiableAt) h
    simp only [fun n => (hd n).deriv] at hl
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hl)

/-- The size of a derivative of a function read in the chart of the line is that of the
derivative of the function. -/
theorem norm_iteratedFDerivWithin_ofFun (g : ℝ → ℝ) (x₀ z : ℝ) (j : ℕ) :
    ‖iteratedFDerivWithin ℝ j (formInChartB 𝓘(ℝ, ℝ) x₀ (ofFun g))
      (extChartAt 𝓘(ℝ, ℝ) x₀).target z‖ = ‖iteratedDeriv j g z‖ := by
  rw [formInChartB_ofFun, target_eq, iteratedFDerivWithin_univ,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ
    (Fin 0)).norm_iteratedFDeriv_comp_left g z j

/-- Convergence with first derivatives does not suffice: `(n + 1)⁻² cos ((n + 1) x)` and its
derivative tend to zero uniformly on the line, but not in the smooth topology, the second
derivative at the origin being `-1`. -/
theorem cos_not_tendsto :
    TendstoUniformly
        (fun (n : ℕ) (x : ℝ) => ((n : ℝ) + 1)⁻¹ ^ 2 * Real.cos (((n : ℝ) + 1) * x))
        (fun _ => 0) atTop ∧
      TendstoUniformly
        (fun (n : ℕ) => deriv fun x => ((n : ℝ) + 1)⁻¹ ^ 2 * Real.cos (((n : ℝ) + 1) * x))
        (fun _ => 0) atTop ∧
      ¬ Tendsto
        (fun n : ℕ => ofFun fun x => ((n : ℝ) + 1)⁻¹ ^ 2 * Real.cos (((n : ℝ) + 1) * x)) atTop
        (@nhds _ (smoothFormTopology 𝓘(ℝ, ℝ) ℝ ℝ 0) (ofFun 0)) := by
  have hne : ∀ n : ℕ, ((n : ℝ) + 1) ≠ 0 := fun n => by positivity
  have hd : ∀ n : ℕ, (deriv fun x : ℝ => ((n : ℝ) + 1)⁻¹ ^ 2 * Real.cos (((n : ℝ) + 1) * x)) =
      fun x => -(((n : ℝ) + 1)⁻¹ * Real.sin (((n : ℝ) + 1) * x)) := by
    intro n
    funext x
    have := ((((hasDerivAt_id x).const_mul ((n : ℝ) + 1)).cos).const_mul
      (((n : ℝ) + 1)⁻¹ ^ 2))
    refine this.deriv.trans ?_
    simp only [id, mul_one]
    field_simp [hne n]
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ < ε := fun ε hε => by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const hε
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hsmall ε hε] with n hn x
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    rw [dist_zero_left, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
    have h0 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    nlinarith [Real.abs_cos_le_one (((n : ℝ) + 1) * x), abs_nonneg (Real.cos (((n : ℝ) + 1) * x)),
      mul_pos h0 h0]
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hsmall ε hε] with n hn x
    rw [hd n, dist_zero_left, norm_neg, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) hn
  · have h1 := (tendsto_iff.1 h (0 : ℝ) 2 {0} isCompact_singleton
      (by rw [target_eq]; simp)).tendsto_at (mem_singleton (0 : ℝ))
    have h2 := h1.norm
    simp only [norm_iteratedFDerivWithin_ofFun] at h2
    have e : ∀ n : ℕ, iteratedDeriv 2
        (fun x => ((n : ℝ) + 1)⁻¹ ^ 2 * Real.cos (((n : ℝ) + 1) * x)) 0 = -1 := by
      intro n
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd n]
      have := ((((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)).sin).const_mul
        ((n : ℝ) + 1)⁻¹).neg
      refine this.deriv.trans ?_
      simp [inv_mul_cancel₀ (hne n)]
    simp only [e, norm_neg, norm_one] at h2
    simp at h2

/-- Convergence of all derivatives at every point does not suffice: bumps that move to the origin
and get narrower vanish near each point from some time on, but do not tend to zero in the smooth
topology, being of height one. -/
theorem bump_not_tendsto : ∃ f : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
    (∀ x, ∀ᶠ n in atTop, f n =ᶠ[𝓝 x] 0) ∧
      ¬ Tendsto (fun n => ofFun (f n)) atTop
        (@nhds _ (smoothFormTopology 𝓘(ℝ, ℝ) ℝ ℝ 0) (ofFun 0)) := by
  let φ : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun n x => φ ((n + 1) * x), fun n => φ.contDiff.comp (contDiff_const.mul contDiff_id),
    fun x => ?_, fun h => ?_⟩
  · have h1 : ∀ᶠ n : ℕ in atTop, 1 / 2 < dist (((n : ℝ) + 1) * x) (3 / 2) := by
      rcases le_or_gt x 0 with hx | hx
      · refine Eventually.of_forall fun n => ?_
        have : ((n : ℝ) + 1) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
        rw [dist_comm, Real.dist_eq, abs_of_pos (by linarith)]
        linarith
      · have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * x) atTop atTop :=
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hx
        filter_upwards [h2.eventually_gt_atTop 2] with n hn
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith
    filter_upwards [h1] with n hn
    have h3 : ContinuousAt (fun y : ℝ => dist (((n : ℝ) + 1) * y) (3 / 2)) x := by fun_prop
    filter_upwards [h3.eventually_const_lt hn] with y hy
    exact φ.zero_of_le_dist hy.le
  · have h1 := tendsto_iff.1 h (0 : ℝ) 0 (Icc 0 2) isCompact_Icc (by rw [target_eq]; simp)
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 h1 1 one_pos).exists
    have h2 := hn (3 / 2 / ((n : ℝ) + 1)) ⟨by positivity, by
      rw [div_le_iff₀ (by positivity)]; nlinarith [n.cast_nonneg (α := ℝ)]⟩
    have ha := norm_iteratedFDerivWithin_ofFun 0 0 (3 / 2 / ((n : ℝ) + 1)) 0
    have hb := norm_iteratedFDerivWithin_ofFun (fun x => φ ((n + 1) * x)) 0
      (3 / 2 / ((n : ℝ) + 1)) 0
    rw [iteratedDeriv_zero, mul_div_cancel₀ _ (by positivity),
      φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le),
      norm_one] at hb
    rw [iteratedDeriv_zero, Pi.zero_apply, norm_zero] at ha
    have h3 := norm_le_norm_add_norm_sub' (iteratedFDerivWithin ℝ 0 (formInChartB 𝓘(ℝ, ℝ) (0 : ℝ)
      (ofFun fun x => φ ((n + 1) * x))) (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target
        (3 / 2 / ((n : ℝ) + 1))) (iteratedFDerivWithin ℝ 0 (formInChartB 𝓘(ℝ, ℝ) (0 : ℝ)
      (ofFun 0)) (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target (3 / 2 / ((n : ℝ) + 1)))
    rw [dist_comm, dist_eq_norm] at h2
    linarith

/-- Convergence is uniform on compact sets only: `c x` tends to the zero function with `c`,
although not uniformly on the line. -/
theorem linear_tendsto :
    Tendsto (fun c : ℝ => c • ofFun (fun x => x)) (𝓝 0)
      (@nhds _ (smoothFormTopology 𝓘(ℝ, ℝ) ℝ ℝ 0) 0) ∧
    ¬ TendstoUniformly (fun (c : ℝ) (x : ℝ) => c * x) (fun _ => 0) (𝓝 0) := by
  refine ⟨tendsto_smul ?_ (fun x₀ => by rw [target_eq]; exact uniqueDiffOn_univ), fun h => ?_⟩
  · intro x₀
    rw [formInChartB_ofFun, target_eq, contDiffOn_univ]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ
      (Fin 0)).toContinuousLinearEquiv.contDiff
  · rw [Metric.tendstoUniformly_iff] at h
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h 1 one_pos)
    have h2 := hball (y := δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith) (2 / δ)
    rw [dist_zero_left, Real.norm_eq_abs,
      show δ / 2 * (2 / δ) = (1 : ℝ) by field_simp, abs_one] at h2
    exact lt_irrefl _ h2

end Line

/-! ### One-forms and changes of charts -/

section Scaled

/-- The real line. -/
def ScaledLine : Type := ℝ

instance instTopologicalSpaceScaledLine : TopologicalSpace ScaledLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The factor of the preferred chart at a point. -/
def scale (x : ℝ) : ℝ := if x = 0 then 1 else x

/-- The factor of a chart is not zero. -/
theorem scale_ne_zero (x : ℝ) : scale x ≠ 0 := by
  unfold scale; split_ifs with h <;> simp [h]

/-- Multiplication by a non-zero factor, as a chart of the line. -/
def scaleChart (c : ℝ) (hc : c ≠ 0) : OpenPartialHomeomorph ScaledLine ℝ :=
  (Homeomorph.mulLeft₀ c hc).toOpenPartialHomeomorph

instance instChartedSpaceScaledLine : ChartedSpace ℝ ScaledLine where
  atlas := {e | ∃ c hc, e = scaleChart c hc}
  chartAt x := scaleChart (scale x) (scale_ne_zero x)
  mem_chart_source _ := mem_univ _
  chart_mem_atlas x := ⟨scale x, scale_ne_zero x, rfl⟩

instance instIsManifoldScaledLine : IsManifold 𝓘(ℝ, ℝ) ∞ ScaledLine := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro e e' ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  exact ((contDiff_const.mul (contDiff_const.mul contDiff_id) :
    ContDiff ℝ ∞ fun t : ℝ => c' * (c⁻¹ * t))).contDiffOn.congr fun t _ => rfl

/-- The differential of the coordinate, in the preferred chart at each point. -/
def dCoord : (x : ScaledLine) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
  show ℝ [⋀^Fin 1]→L[ℝ] ℝ from
    (scale x)⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
      (ContinuousLinearMap.id ℝ ℝ)

/-- Read in a preferred chart the differential of the coordinate is constant. -/
theorem formInChartB_dCoord (x₀ : ScaledLine) :
    formInChartB 𝓘(ℝ, ℝ) x₀ dCoord = fun _ => (scale x₀)⁻¹ •
      ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ) := by
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [formInChart_apply]
  generalize (extChartAt 𝓘(ℝ, ℝ) x₀).symm z = y
  have h : tangentCoordChange 𝓘(ℝ, ℝ) x₀ y y =
      (scale y * (scale x₀)⁻¹) • ContinuousLinearMap.id ℝ ℝ := by
    rw [tangentCoordChange_def]
    have he : (extChartAt 𝓘(ℝ, ℝ) y) ∘ (extChartAt 𝓘(ℝ, ℝ) x₀).symm =
        fun t : ℝ => scale y * ((scale x₀)⁻¹ * t) := rfl
    rw [he]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    refine HasFDerivAt.fderiv ?_
    have := (((hasFDerivAt_id (𝕜 := ℝ) (extChartAt 𝓘(ℝ, ℝ) x₀ y : ℝ)).const_mul
      (scale x₀)⁻¹).const_mul (scale y))
    simpa [smul_smul] using this
  simp only [h, dCoord]
  change (scale y)⁻¹ * (scale y * (scale x₀)⁻¹ * v 0) = (scale x₀)⁻¹ * v 0
  field_simp [scale_ne_zero y]

/-- On every one-dimensional manifold without boundary the multiples of a smooth one-form tend
to zero with the factor, whatever the preferred charts. -/
theorem tendsto_smul_oneForm : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace ℝ M]
    [IsManifold 𝓘(ℝ, ℝ) ∞ M] (η : (x : M) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ),
      IsSmoothForm 𝓘(ℝ, ℝ) η → Tendsto (fun c : ℝ => c • η) (𝓝 0)
        (@nhds _ (smoothFormTopology 𝓘(ℝ, ℝ) M ℝ 1) 0) :=
  fun _ _ _ _ _ hη => tendsto_smul hη fun x₀ => (isOpen_extChartAt_target x₀).uniqueDiffOn

/-- Multiples of that smooth one-form tend to zero with the factor, although its values on the
coordinate vectors of the varying charts are unbounded. -/
theorem tendsto_smul_dCoord :
    Tendsto (fun c : ℝ => c • dCoord) (𝓝 0)
      (@nhds _ (smoothFormTopology 𝓘(ℝ, ℝ) ScaledLine ℝ 1) 0) := by
  refine tendsto_smul_oneForm ScaledLine dCoord fun x₀ => ?_
  rw [formInChartB_dCoord]
  exact contDiffOn_const

end Scaled

end

end Manifold.SmoothFormTopologyTest
