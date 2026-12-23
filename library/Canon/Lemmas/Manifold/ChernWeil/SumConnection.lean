/-
The direct sum of two connections.
-/
import Canon.Lemmas.Manifold.ChernWeil.ComplexClass
import Canon.Lemmas.Manifold.ChernWeil.OneForm

/-!
# The direct sum of two connections

* `ChernWeil.sumConnection`: the connection on the direct sum of two bundles.
* `ChernWeil.IsCurvature.apply_sumConnection`: its curvature.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {V₁ V₂ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₁ x)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₁ V₁] [FiberBundle F₂ V₂]

omit [(x : M) → Module ℝ (V₁ x)] [(x : M) → Module ℝ (V₂ x)] in
/-- A section of a direct sum is differentiable if and only if its components are. -/
theorem mdifferentiableAt_prod_section {σ : (x : M) → (V₁ ×ᵇ V₂) x} {x : M} :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F₁ × F₂)) (fun y => TotalSpace.mk' (F₁ × F₂) y (σ y)) x ↔
      MDiffAt (T% (fun y => (σ y).1)) x ∧ MDiffAt (T% (fun y => (σ y).2)) x := by
  rw [mdifferentiableAt_section, mdifferentiableAt_section, mdifferentiableAt_section]
  exact ⟨fun h => ⟨(ContinuousLinearMap.fst ℝ F₁ F₂).mdifferentiableAt.comp x h,
    (ContinuousLinearMap.snd ℝ F₁ F₂).mdifferentiableAt.comp x h⟩, fun h => h.1.prodMk_space h.2⟩

omit [(x : M) → Module ℝ (V₁ x)] [(x : M) → Module ℝ (V₂ x)] in
/-- A section of a direct sum is smooth if and only if its components are. -/
theorem contMDiffAt_prod_section {σ : (x : M) → (V₁ ×ᵇ V₂) x} {x : M} :
    ContMDiffAt I (I.prod 𝓘(ℝ, F₁ × F₂)) ∞ (fun y => TotalSpace.mk' (F₁ × F₂) y (σ y)) x ↔
      CMDiffAt ∞ (T% (fun y => (σ y).1)) x ∧ CMDiffAt ∞ (T% (fun y => (σ y).2)) x := by
  rw [contMDiffAt_section, contMDiffAt_section, contMDiffAt_section]
  exact ⟨fun h => ⟨(ContinuousLinearMap.fst ℝ F₁ F₂).contMDiff.contMDiffAt.comp x h,
    (ContinuousLinearMap.snd ℝ F₁ F₂).contMDiff.contMDiffAt.comp x h⟩,
    fun h => h.1.prodMk_space h.2⟩

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₁ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]

/-- The direct sum of two connections. -/
def sumConnection (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂) :
    CovariantDerivative I (F₁ × F₂) (V₁ ×ᵇ V₂) where
  toFun σ x := (cov₁ (fun y => (σ y).1) x).prod (cov₂ (fun y => (σ y).2) x)
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ => by
        obtain ⟨h₁, h₂⟩ := mdifferentiableAt_prod_section.1 hσ
        obtain ⟨h₁', h₂'⟩ := mdifferentiableAt_prod_section.1 hσ'
        refine (congrArg₂ ContinuousLinearMap.prod (cov₁.isCovariantDerivativeOnUniv.add h₁ h₁')
          (cov₂.isCovariantDerivativeOnUniv.add h₂ h₂')).trans ?_
        rfl
      leibniz := fun {σ g x} hσ hg _ => by
        obtain ⟨h₁, h₂⟩ := mdifferentiableAt_prod_section.1 hσ
        refine (congrArg₂ ContinuousLinearMap.prod (cov₁.isCovariantDerivativeOnUniv.leibniz h₁ hg)
          (cov₂.isCovariantDerivativeOnUniv.leibniz h₂ hg)).trans ?_
        rfl }

variable {cov₁ : CovariantDerivative I F₁ V₁} {cov₂ : CovariantDerivative I F₂ V₂}
  [VectorBundle ℝ F₁ V₁] [VectorBundle ℝ F₂ V₂]

/-- The direct sum of smooth connections is smooth. -/
theorem contMDiff_sumConnection (h₁ : CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞)
    (h₂ : CovariantDerivative.ContMDiffCovariantDerivative cov₂ ∞) :
    CovariantDerivative.ContMDiffCovariantDerivative (sumConnection cov₁ cov₂) ∞ :=
  ⟨⟨fun {σ} hσ => contMDiffOn_univ.2 fun x₀ => contMDiffAt_hom_of_chartField fun v => by
    have hσ' := fun x => contMDiffAt_prod_section.1 (contMDiffOn_univ.1 hσ x)
    have hX := (contMDiffOn_chartField x₀ v).contMDiffAt
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source (I := I) x₀))
    exact contMDiffAt_prod_section.2 ⟨
      (contMDiffOn_univ.1 (h₁.contMDiff.contMDiff (σ := fun y => (σ y).1)
        fun x _ => (hσ' x).1.contMDiffWithinAt) x₀).clm_bundle_apply hX,
      (contMDiffOn_univ.1 (h₂.contMDiff.contMDiff (σ := fun y => (σ y).2)
        fun x _ => (hσ' x).2.contMDiffWithinAt) x₀).clm_bundle_apply hX⟩⟩⟩

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [VectorBundle ℝ F₁ V₁] [VectorBundle ℝ F₂ V₂] in
/-- The second covariant derivatives of a direct sum. -/
theorem extDerivOneForm_sumConnection (X Y : (x : M) → TangentSpace I x)
    (σ : (x : M) → (V₁ ×ᵇ V₂) x) (x : M) :
    (sumConnection cov₁ cov₂).extDerivOneForm (sumConnection cov₁ cov₂ σ) X Y x =
      (cov₁.extDerivOneForm (cov₁ fun y => (σ y).1) X Y x,
        cov₂.extDerivOneForm (cov₂ fun y => (σ y).2) X Y x) :=
  rfl

variable [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]

omit [FiniteDimensional ℝ E] in
omit [IsManifold I ∞ M] [∀ (x : M), IsTopologicalAddGroup (V₁ x)]
  [∀ (x : M), ContinuousSMul ℝ (V₁ x)] in
/-- There is a smooth section near a point with a given value there. -/
theorem exists_contMDiffOn_section (x : M) (z : V₁ x) :
    ∃ (U : TopologicalSpace.Opens M) (s : (y : M) → V₁ y), x ∈ U ∧ CMDiff[(U : Set M)] ∞ (T% s) ∧
      s x = z := by
  let t := trivializationAt F₁ V₁ x
  have hx : x ∈ t.baseSet := mem_baseSet_trivializationAt F₁ V₁ x
  refine ⟨⟨t.baseSet, t.open_baseSet⟩, fun y => t.symm y (t ⟨x, z⟩).2, hx, ?_, ?_⟩
  · exact t.contMDiffOn_section_baseSet_iff.2 ((contMDiffOn_const (c := (t ⟨x, z⟩).2)).congr
      fun q hq => by rw [t.apply_mk_symm hq])
  · exact t.symm_apply_apply_mk hx z

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂] [NormedSpace 𝕂 F₁]
  [NormedSpace 𝕂 F₂] [∀ x, Module 𝕂 (V₁ x)] [∀ x, Module 𝕂 (V₂ x)] [∀ x, IsScalarTower ℝ 𝕂 (V₁ x)]
  [∀ x, IsScalarTower ℝ 𝕂 (V₂ x)] [∀ x, ContinuousSMul 𝕂 (V₁ x)] [∀ x, ContinuousSMul 𝕂 (V₂ x)]
  [T2Space M]

omit [NormedSpace 𝕂 F₁] [NormedSpace 𝕂 F₂] [∀ (x : M), ContinuousSMul 𝕂 (V₁ x)]
  [∀ (x : M), ContinuousSMul 𝕂 (V₂ x)] [T2Space M] in
/-- **The curvature of a direct sum.** -/
theorem IsCurvature.apply_sumConnection
    {K₁ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V₁ x →L[𝕂] V₁ x)}
    {K₂ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V₂ x →L[𝕂] V₂ x)}
    {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ((V₁ ×ᵇ V₂) x →L[𝕂] (V₁ ×ᵇ V₂) x)}
    (hK₁ : IsCurvature cov₁ K₁) (hK₂ : IsCurvature cov₂ K₂)
    (hK : IsCurvature (sumConnection cov₁ cov₂) K) (x : M) (u v : E) (z : (V₁ ×ᵇ V₂) x) :
    K x ![u, v] z = (K₁ x ![u, v] z.1, K₂ x ![u, v] z.2) := by
  obtain ⟨U₁, s₁, hx₁, hs₁, h₁⟩ := exists_contMDiffOn_section (F₁ := F₁) (I := I) x z.1
  obtain ⟨U₂, s₂, hx₂, hs₂, h₂⟩ := exists_contMDiffOn_section (F₁ := F₂) (I := I) x z.2
  let U₀ : TopologicalSpace.Opens M := ⟨(extChartAt I x).source, isOpen_extChartAt_source x⟩
  let U := U₀ ⊓ (U₁ ⊓ U₂)
  have hx : x ∈ U := ⟨mem_extChartAt_source x, hx₁, hx₂⟩
  have hX : ∀ u : E, CMDiff[(U : Set M)] ∞ (T% (chartField I x u)) := fun u =>
    (contMDiffOn_chartField x u).mono fun y hy => hy.1
  have hv : ∀ u : E, tangentCoordChange I x x x u = u := fun u =>
    tangentCoordChange_self (I := I) (mem_extChartAt_source x)
  let s : (y : M) → (V₁ ×ᵇ V₂) y := fun y => (s₁ y, s₂ y)
  have hs₁' : CMDiff[(U : Set M)] ∞ (T% s₁) := hs₁.mono fun y hy => hy.2.1
  have hs₂' : CMDiff[(U : Set M)] ∞ (T% s₂) := hs₂.mono fun y hy => hy.2.2
  have hs : ContMDiffOn I (I.prod 𝓘(ℝ, F₁ × F₂)) ∞ (fun y => TotalSpace.mk' (F₁ × F₂) y (s y)) U :=
    fun y hy => (contMDiffAt_prod_section.2 ⟨hs₁'.contMDiffAt (U.isOpen.mem_nhds hy),
      hs₂'.contMDiffAt (U.isOpen.mem_nhds hy)⟩).contMDiffWithinAt
  have h := hK U _ _ s (hX u) (hX v) hs x hx
  have h₁' := hK₁ U _ _ s₁ (hX u) (hX v) hs₁' x hx
  have h₂' := hK₂ U _ _ s₂ (hX u) (hX v) hs₂' x hx
  have hz : s x = z := Prod.ext h₁ h₂
  rw [extDerivOneForm_sumConnection, ← h₁', ← h₂', hz, h₁, h₂] at h
  change K x ![tangentCoordChange I x x x u, tangentCoordChange I x x x v] z =
    (K₁ x ![tangentCoordChange I x x x u, tangentCoordChange I x x x v] z.1,
      K₂ x ![tangentCoordChange I x x x u, tangentCoordChange I x x x v] z.2) at h
  rwa [hv, hv] at h

end ChernWeil
