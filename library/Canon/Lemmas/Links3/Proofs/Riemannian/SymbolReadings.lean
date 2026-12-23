/-
Operators of first order in the charts of a family of sections.
-/
import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Canon.Lemmas.Analysis.DiracSystem.Sections
import Canon.Lemmas.Links3.Proofs.Riemannian.DualMetric
import Canon.Lemmas.Manifold.DifferentialOperator.Algebra
import Canon.Lemmas.Manifold.ExistsMFDerivEq

/-!
# Operators of first order in charts

Let `D` be a linear map of the smooth sections of a vector bundle, read in the charts of a manifold.
If the commutators of `D` with the smooth functions are given by a symbol, then `D` is in each chart
a system of first order with smooth coefficients, and conversely the commutators of such a system
are given by its leading coefficients.

## Main results

* `Published3.Links.SymbolReadings.coord_commutatorFun`: the commutators of a system.
* `Published3.Links.SymbolReadings.exists_linear_symbol`: the commutators from a principal symbol.
* `Published3.Links.SymbolReadings.exists_coefficients`: the coefficients in a chart.
-/

open Bundle Module Set Filter DiracSystem DiracSystem.SectionCharts Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published3.Links.SymbolReadings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {c : M}

/-- The derivative of a function in the chart. -/
theorem fderiv_comp_symm {x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) c).source)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    HasFDerivAt (fun y => f ((extChartAt 𝓘(ℝ, E) c).symm y))
      (mvfderiv 𝓘(ℝ, E) f x ∘L
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x : E →L[ℝ] ℝ)
      (extChartAt 𝓘(ℝ, E) c x) := by
  have hy := (extChartAt 𝓘(ℝ, E) c).map_source hx
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) c).symm (extChartAt 𝓘(ℝ, E) c x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) c).symm (extChartAt 𝓘(ℝ, E) c x)) :=
    (((contMDiffOn_extChartAt_symm (n := ∞) c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (f.contMDiff.mdifferentiable (by simp)
    ((extChartAt 𝓘(ℝ, E) c).symm (extChartAt 𝓘(ℝ, E) c x))).hasMFDerivAt.comp _ h1
  have e1 : ∀ z, z = x → ∀ w : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z : E → ℝ) w =
      mvfderiv 𝓘(ℝ, E) f x w := by
    rintro _ rfl w
    rfl
  have e2 : ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x : E →L[ℝ] E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) c).symm (extChartAt 𝓘(ℝ, E) c x) := by
    rw [TangentBundle.symmL_trivializationAt (by simpa using hx), modelWithCornersSelf_coe,
      range_id, mfderivWithin_univ]
  exact h2.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w =>
    (e1 _ ((extChartAt 𝓘(ℝ, E) c).left_inv hx) _).trans
      (congrArg (mvfderiv 𝓘(ℝ, E) f x) (DFunLike.congr_fun e2 w).symm))

section Functions

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Every covector is the differential of a smooth function. -/
theorem exists_mvfderiv_eq (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    ∃ f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, f x = 0 ∧ mvfderiv 𝓘(ℝ, E) f x = ξ := by
  obtain ⟨f, hf⟩ := exists_contMDiffMap_mfderiv_eq x ξ
  refine ⟨f - algebraMap ℝ _ (f x), ?_, ?_⟩
  · exact sub_self _
  · have h := mvfderiv_fun_sub (I := 𝓘(ℝ, E)) (f.contMDiff.mdifferentiable (by simp) x)
      (mdifferentiableAt_const (c := f x))
    rw [mvfderiv_const, sub_zero] at h
    exact h.trans hf

/-- A function of a chart is near each point the restriction of a smooth function. -/
theorem exists_function_eq {c x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) c).source) {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u (extChartAt 𝓘(ℝ, E) c).target) :
    ∃ f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, ∀ᶠ z in 𝓝 x, f z = u (extChartAt 𝓘(ℝ, E) c z) := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.1
    ((isOpen_extChartAt_source c).mem_nhds hx)
  refine ⟨⟨fun z => b z • u (extChartAt 𝓘(ℝ, E) c z), contMDiff_of_tsupport fun z hz => ?_⟩, ?_⟩
  · have hz' := hb ((closure_mono (Function.support_smul_subset_left _ _)) hz)
    exact (b.contMDiff z).smul ((hu.contMDiffOn.contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds ((extChartAt 𝓘(ℝ, E) c).map_source hz'))).comp z
        (contMDiffOn_extChartAt.contMDiffAt
          ((chartAt E c).open_source.mem_nhds (by simpa using hz'))))
  · filter_upwards [b.eventuallyEq_one] with z hz
    show b z • u _ = _
    rw [hz, Pi.one_apply, one_smul]

end Functions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  {X : SectionCharts 𝓘(ℝ, E) M V F}

/-- The reading at a point of the chart. -/
theorem reading_apply {x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) c).source) (p : ∀ x, V x) :
    X.reading c p (extChartAt 𝓘(ℝ, E) c x) = X.coord c x (p x) := by
  show X.coord c _ (p _) = _
  rw [(extChartAt 𝓘(ℝ, E) c).left_inv hx]

section Sections

variable [FiniteDimensional ℝ E] [T2Space M]

/-- A vector has constant coordinates near each point in a smooth section. -/
theorem exists_section_eq {c x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) c).source) (p : F) :
    ∃ s ∈ X.sections, ∀ᶠ z in 𝓝 x, s z = X.vector c z p := by
  obtain ⟨χ, hχ, hs, hU, -, W, hW, hxW, hW1⟩ := exists_cutoff (isCompact_singleton
    (x := extChartAt 𝓘(ℝ, E) c x)) (isOpen_extChartAt_target c)
    (singleton_subset_iff.2 ((extChartAt 𝓘(ℝ, E) c).map_source hx))
  refine ⟨X.ofReading c fun y => χ y • p, X.ofReading_mem c
    (hχ.smul contDiff_const) hs.smul_right ((tsupport_smul_subset_left _ _).trans hU), ?_⟩
  filter_upwards [(isOpen_extChartAt_source c).mem_nhds hx,
    (continuousAt_extChartAt' hx).preimage_mem_nhds (hW.mem_nhds (hxW rfl))] with z hz hzW
  rw [ofReading, if_pos hz, hW1 _ hzW, one_smul]

/-- Every vector is the value of a smooth section. -/
theorem exists_apply_eq (hf : ∀ x, X.fibre x = ⊤) (x : M) (w : V x) :
    ∃ p ∈ X.sections, p x = w := by
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) x
  obtain ⟨χ, hχ, hs, hU, -, W, -, hW, hW1⟩ := exists_cutoff (isCompact_singleton
    (x := extChartAt 𝓘(ℝ, E) x x)) (isOpen_extChartAt_target x)
    (singleton_subset_iff.2 ((extChartAt 𝓘(ℝ, E) x).map_source hx))
  refine ⟨X.ofReading x fun y => χ y • X.coord x x w, X.ofReading_mem x
    (hχ.smul contDiff_const) hs.smul_right ((tsupport_smul_subset_left _ _).trans hU), ?_⟩
  rw [ofReading, if_pos hx, hW1 _ (hW rfl), one_smul, X.vector_coord x x hx w (hf x ▸ trivial)]

end Sections

variable [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] {ι : Type*} [Fintype ι] {v : ι → E}
  {D : contMDiffSections 𝓘(ℝ, E) ℝ F V →ₗ[ℝ] contMDiffSections 𝓘(ℝ, E) ℝ F V}
  {a : ι → E → F →L[ℝ] F} {b : E → F →L[ℝ] F}

/-- The product rule for a system in a chart. -/
theorem coord_apply_smulFun (hX : contMDiffSections 𝓘(ℝ, E) ℝ F V ≤ X.sections)
    (hD : ∀ s, ∀ y ∈ (extChartAt 𝓘(ℝ, E) c).target, X.reading c (D s).1 y =
      (∑ i, a i y (fderiv ℝ (X.reading c s.1) y (v i))) + b y (X.reading c s.1 y))
    {x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) c).source) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (s : contMDiffSections 𝓘(ℝ, E) ℝ F V) :
    X.coord c x ((D (contMDiffSections.smulFun f s)).1 x) =
      f x • X.coord c x ((D s).1 x) + ∑ i, mvfderiv 𝓘(ℝ, E) f x
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x (v i)) •
          a i (extChartAt 𝓘(ℝ, E) c x) (X.coord c x (s.1 x)) := by
  have hy := (extChartAt 𝓘(ℝ, E) c).map_source hx
  have hs : DifferentiableAt ℝ (X.reading c s.1) (extChartAt 𝓘(ℝ, E) c x) :=
    (((hX s.2).2 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hy)).differentiableAt
      (by simp)
  have hr : X.reading c (contMDiffSections.smulFun f s).1 =
      (fun y => f ((extChartAt 𝓘(ℝ, E) c).symm y)) • X.reading c s.1 :=
    funext fun y => map_smul _ _ _
  have hd := (fderiv_comp_symm hx f).smul hs.hasFDerivAt
  rw [← reading_apply hx, ← reading_apply hx, ← reading_apply hx, hD _ _ hy, hD _ _ hy, hr,
    hd.fderiv]
  simp only [Pi.smul_apply', (extChartAt 𝓘(ℝ, E) c).left_inv hx, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, Finset.sum_add_distrib,
    ContinuousLinearMap.comp_apply, smul_add, Finset.smul_sum]
  abel

/-- The commutator with a function, in a chart. -/
theorem coord_commutatorFun (hX : contMDiffSections 𝓘(ℝ, E) ℝ F V ≤ X.sections)
    (hD : ∀ s, ∀ y ∈ (extChartAt 𝓘(ℝ, E) c).target, X.reading c (D s).1 y =
      (∑ i, a i y (fderiv ℝ (X.reading c s.1) y (v i))) + b y (X.reading c s.1 y))
    {x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) c).source) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (s : contMDiffSections 𝓘(ℝ, E) ℝ F V) :
    X.coord c x ((commutatorFun D f s).1 x) = ∑ i, mvfderiv 𝓘(ℝ, E) f x
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x (v i)) •
        a i (extChartAt 𝓘(ℝ, E) c x) (X.coord c x (s.1 x)) := by
  show X.coord c x ((D (contMDiffSections.smulFun f s)).1 x - f x • (D s).1 x) = _
  rw [map_sub, map_smul, coord_apply_smulFun hX hD hx, add_sub_cancel_left]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- An operator whose commutators with functions are given by a symbol has first order, with this
principal symbol. -/
theorem isPrincipalSymbol_of_commutator
    {σ : ∀ x : M, (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ] V x →ₗ[ℝ] V x}
    (h : ∀ f s x, (commutatorFun D f s).1 x = σ x (mvfderiv 𝓘(ℝ, E) f x) (s.1 x)) :
    IsDifferentialOperator 1 D ∧ IsPrincipalSymbol 1 D fun x ξ => σ x ξ := by
  refine ⟨fun f => isDifferentialOperator_of_pointwise (fun x => σ x (mvfderiv 𝓘(ℝ, E) f x))
    fun s x => h f s x, fun x f hf s => ?_⟩
  rw [← h, pow_one, Nat.factorial_one, Nat.cast_one, one_smul]
  show _ = (D (contMDiffSections.smulFun f s)).1 x - f x • (D s).1 x
  rw [hf, zero_smul, sub_zero]

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The principal symbol is determined by the commutators. -/
theorem eq_of_isPrincipalSymbol (hf : ∀ x, X.fibre x = ⊤)
    (hX : X.sections = contMDiffSections 𝓘(ℝ, E) ℝ F V)
    {σ τ : ∀ x : M, (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) → V x →ₗ[ℝ] V x}
    (hσ : IsPrincipalSymbol 1 D σ) (hτ : IsPrincipalSymbol 1 D τ) : σ = τ := by
  funext x ξ
  refine LinearMap.ext fun w => ?_
  obtain ⟨f, h0, rfl⟩ := exists_mvfderiv_eq x ξ
  obtain ⟨s, hs, rfl⟩ := exists_apply_eq hf x w
  have h := (hσ x f h0 ⟨s, hX ▸ hs⟩).symm.trans (hτ x f h0 ⟨s, hX ▸ hs⟩)
  simpa using h

/-- A principal symbol gives the commutators with functions and is linear in the covector. -/
theorem exists_linear_symbol (hf : ∀ x, X.fibre x = ⊤)
    (hX : X.sections = contMDiffSections 𝓘(ℝ, E) ℝ F V)
    {τ : ∀ x : M, (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) → V x →ₗ[ℝ] V x}
    (hτ : IsPrincipalSymbol 1 D τ) :
    ∃ σ : ∀ x : M, (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ] V x →ₗ[ℝ] V x,
      ∀ f s x, (commutatorFun D f s).1 x = σ x (mvfderiv 𝓘(ℝ, E) f x) (s.1 x) := by
  have hd : ∀ (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x :=
    fun f x => f.contMDiff.mdifferentiable (by simp) x
  have h1 : ∀ f s x, (commutatorFun D f s).1 x = τ x (mvfderiv 𝓘(ℝ, E) f x) (s.1 x) := by
    intro f s x
    have h2 := mvfderiv_fun_sub (I := 𝓘(ℝ, E)) (hd f x) (mdifferentiableAt_const (c := f x))
    rw [mvfderiv_const, sub_zero] at h2
    have h3 := hτ x (f - algebraMap ℝ _ (f x)) (sub_self _) s
    rw [pow_one, Nat.factorial_one, Nat.cast_one, one_smul,
      show contMDiffSections.smulFun (f - algebraMap ℝ _ (f x)) s =
        contMDiffSections.smulFun f s - f x • s from
          Subtype.ext (funext fun y => sub_smul _ _ _), map_sub, map_smul] at h3
    exact h3.trans (congrArg (fun ξ => τ x ξ (s.1 x)) h2)
  have key : ∀ x w, ∃ s : contMDiffSections 𝓘(ℝ, E) ℝ F V, s.1 x = w := fun x w => by
    obtain ⟨s, hs, h⟩ := exists_apply_eq hf x w
    exact ⟨⟨s, hX ▸ hs⟩, h⟩
  refine ⟨fun x => ⟨⟨τ x, fun ξ η => LinearMap.ext fun w => ?_⟩,
    fun r ξ => LinearMap.ext fun w => ?_⟩, h1⟩
  · obtain ⟨f, -, rfl⟩ := exists_mvfderiv_eq x ξ
    obtain ⟨g, -, rfl⟩ := exists_mvfderiv_eq x η
    obtain ⟨s, rfl⟩ := key x w
    rw [← mvfderiv_add (hd f x) (hd g x), LinearMap.add_apply, ← h1, ← h1]
    refine (h1 (f + g) s x).symm.trans ?_
    show (D (contMDiffSections.smulFun (f + g) s)).1 x - (f x + g x) • (D s).1 x =
      (D (contMDiffSections.smulFun f s)).1 x - f x • (D s).1 x +
        ((D (contMDiffSections.smulFun g s)).1 x - g x • (D s).1 x)
    rw [show contMDiffSections.smulFun (f + g) s = contMDiffSections.smulFun f s +
      contMDiffSections.smulFun g s from Subtype.ext (funext fun y => add_smul _ _ _), map_add,
      add_smul]
    exact add_sub_add_comm _ _ _ _
  · obtain ⟨f, -, rfl⟩ := exists_mvfderiv_eq x ξ
    obtain ⟨s, rfl⟩ := key x w
    have h2 : mvfderiv 𝓘(ℝ, E) (r • f) x = r • mvfderiv 𝓘(ℝ, E) f x := by
      have h := mvfderiv_smul (I := 𝓘(ℝ, E)) (mdifferentiableAt_const (c := r)) (hd f x)
      rw [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at h
      exact h
    show τ x (r • mvfderiv 𝓘(ℝ, E) f x) (s.1 x) = r • τ x (mvfderiv 𝓘(ℝ, E) f x) (s.1 x)
    rw [← h2, ← h1, ← h1]
    show (D (contMDiffSections.smulFun (r • f) s)).1 x - (r * f x) • (D s).1 x =
      r • ((D (contMDiffSections.smulFun f s)).1 x - f x • (D s).1 x)
    rw [show contMDiffSections.smulFun (r • f) s = r • contMDiffSections.smulFun f s from
      Subtype.ext (funext fun y => mul_smul r (f y) (s.1 y)), map_smul, mul_smul, smul_sub]
    rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The readings of a locally constant family of sections, each at its point, are smooth. -/
theorem contDiffOn_reading (hX : X.sections = contMDiffSections 𝓘(ℝ, E) ℝ F V) {c : M}
    {P : M → contMDiffSections 𝓘(ℝ, E) ℝ F V}
    (hP : ∀ x ∈ (extChartAt 𝓘(ℝ, E) c).source, ∀ᶠ z in 𝓝 x, (P z).1 z = (P x).1 z) :
    ContDiffOn ℝ ∞ (fun y => X.reading c (P ((extChartAt 𝓘(ℝ, E) c).symm y)).1 y)
      (extChartAt 𝓘(ℝ, E) c).target := fun y hy => by
  have h : (P ((extChartAt 𝓘(ℝ, E) c).symm y)).1 ∈ X.sections := by
    rw [hX]
    exact (P _).2
  refine (((h.2 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hy)).congr_of_eventuallyEq
    ?_).contDiffWithinAt
  filter_upwards [(continuousAt_extChartAt_symm'' hy).eventually
    (hP _ ((extChartAt 𝓘(ℝ, E) c).map_target hy))] with z hz
  exact congrArg _ hz

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
/-- Functions that agree near a point have the same differential there. -/
theorem mvfderiv_congr {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv 𝓘(ℝ, E) f x = mvfderiv 𝓘(ℝ, E) g x :=
  ContinuousLinearMap.ext fun v =>
    congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ => L v) h.mfderiv_eq

/-- **The coefficients of an operator of first order.** -/
theorem exists_coefficients [FiniteDimensional ℝ F] (hf : ∀ x, X.fibre x = ⊤)
    (hX : X.sections = contMDiffSections 𝓘(ℝ, E) ℝ F V) (v : Basis ι ℝ E)
    {σ : ∀ x : M, (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ] V x →ₗ[ℝ] V x}
    (hσ : ∀ f s x, (commutatorFun D f s).1 x = σ x (mvfderiv 𝓘(ℝ, E) f x) (s.1 x)) (c : M) :
    ∃ (a : ι → E → F →L[ℝ] F) (b : E → F →L[ℝ] F),
      (∀ i, ContDiffOn ℝ ∞ (a i) (extChartAt 𝓘(ℝ, E) c).target) ∧
      ContDiffOn ℝ ∞ b (extChartAt 𝓘(ℝ, E) c).target ∧
      ∀ s, ∀ y ∈ (extChartAt 𝓘(ℝ, E) c).target, X.reading c (D s).1 y =
        (∑ i, a i y (fderiv ℝ (X.reading c s.1) y (v i))) + b y (X.reading c s.1 y) := by
  classical
  have hloc : ∀ {s t : contMDiffSections 𝓘(ℝ, E) ℝ F V} {x : M}, (∀ᶠ z in 𝓝 x, s.1 z = t.1 z) →
      (D s).1 x = (D t).1 x := fun {s t x} h => by
    have h0 := (isPrincipalSymbol_of_commutator hσ).1.apply_eq_zero_of_eventuallyEq (s := s - t)
      (h.mono fun z hz => sub_eq_zero.2 hz)
    rw [map_sub] at h0
    exact sub_eq_zero.1 h0
  let f := Module.finBasis ℝ F
  let φ := fun k => LinearMap.toContinuousLinearMap (f.coord k)
  let r := fun i => LinearMap.toContinuousLinearMap (v.coord i)
  have hS : ∀ x, ∃ S : Fin (finrank ℝ F) → contMDiffSections 𝓘(ℝ, E) ℝ F V,
      x ∈ (extChartAt 𝓘(ℝ, E) c).source → ∀ k, ∀ᶠ z in 𝓝 x, (S k).1 z = X.vector c z (f k) := by
    intro x
    by_cases hx : x ∈ (extChartAt 𝓘(ℝ, E) c).source
    · choose S hS h using fun k => exists_section_eq (X := X) hx (f k)
      exact ⟨fun k => ⟨S k, hX ▸ hS k⟩, fun _ => h⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  have hH : ∀ x, ∃ H : ι → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, x ∈ (extChartAt 𝓘(ℝ, E) c).source →
      ∀ i, ∀ᶠ z in 𝓝 x, H i z = r i (extChartAt 𝓘(ℝ, E) c z) := by
    intro x
    by_cases hx : x ∈ (extChartAt 𝓘(ℝ, E) c).source
    · choose H hH using fun i => exists_function_eq hx (r i).contDiff.contDiffOn
      exact ⟨H, fun _ => hH⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose S hS using hS
  choose H hH using hH
  let P := fun i k x => commutatorFun D (H x i) (S x k)
  refine ⟨fun i y => ∑ k, (φ k).smulRight (X.reading c (P i k ((extChartAt 𝓘(ℝ, E) c).symm y)).1 y),
    fun y => ∑ k, (φ k).smulRight (X.reading c (D (S ((extChartAt 𝓘(ℝ, E) c).symm y) k)).1 y),
    fun i => ContDiffOn.sum fun k _ => ?_, ContDiffOn.sum fun k _ => ?_, fun s y hy => ?_⟩
  · refine (ContinuousLinearMap.smulRightL ℝ F F (φ k)).contDiff.comp_contDiffOn
      (contDiffOn_reading hX (P := P i k) fun x hx => ?_)
    filter_upwards [(isOpen_extChartAt_source c).mem_nhds hx, (hH x hx i).eventually_nhds,
      hS x hx k] with z hz hzH hzS
    rw [hσ, hσ, hzS, (hS z hz k).self_of_nhds, mvfderiv_congr (g := H x i)]
    filter_upwards [hzH, hH z hz i] with t h1 h2
    rw [h1, h2]
  · refine (ContinuousLinearMap.smulRightL ℝ F F (φ k)).contDiff.comp_contDiffOn
      (contDiffOn_reading hX (P := fun x => D (S x k)) fun x hx => ?_)
    filter_upwards [(isOpen_extChartAt_source c).mem_nhds hx, (hS x hx k).eventually_nhds]
      with z hz hzS
    refine hloc ?_
    filter_upwards [hzS, hS z hz k] with t h1 h2
    rw [h1, h2]
  · set x := (extChartAt 𝓘(ℝ, E) c).symm y with hxy
    have hx : x ∈ (extChartAt 𝓘(ℝ, E) c).source := (extChartAt 𝓘(ℝ, E) c).map_target hy
    have hyx : extChartAt 𝓘(ℝ, E) c x = y := (extChartAt 𝓘(ℝ, E) c).right_inv hy
    have hs : s.1 ∈ X.sections := by
      rw [hX]
      exact s.2
    have hder : ∀ (q : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (w : E → ℝ),
        (∀ᶠ z in 𝓝 x, q z = w (extChartAt 𝓘(ℝ, E) c z)) → ∀ e : E, mvfderiv 𝓘(ℝ, E) q x
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x e) = fderiv ℝ w y e := by
      intro q w h e
      have h0 := fderiv_comp_symm hx q
      rw [hyx] at h0
      refine (DFunLike.congr_fun (h0.congr_of_eventuallyEq ?_).fderiv e).symm
      filter_upwards [(isOpen_extChartAt_target c).mem_nhds hy,
        (continuousAt_extChartAt_symm'' hy).eventually h] with z hz hz'
      rw [hz', (extChartAt 𝓘(ℝ, E) c).right_inv hz]
    choose g hg using fun k => exists_function_eq hx ((φ k).contDiff.comp_contDiffOn (hs.2 c))
    have h1 : (D s).1 x = ∑ k, (D (contMDiffSections.smulFun (g k) (S x k))).1 x := by
      rw [hloc (t := ∑ k, contMDiffSections.smulFun (g k) (S x k)), map_sum, Submodule.coe_sum,
        Finset.sum_apply]
      filter_upwards [(isOpen_extChartAt_source c).mem_nhds hx, eventually_all.2 hg,
        eventually_all.2 (hS x hx)] with z hz hzg hzS
      rw [Submodule.coe_sum, Finset.sum_apply, ← X.vector_coord c z hz (s.1 z) (hf z ▸ trivial),
        ← f.sum_repr (X.coord c z (s.1 z)), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, ← hzS]
      refine congrArg (· • _) ?_
      rw [hzg, Function.comp_apply, reading_apply hz]
      rfl
    have h2 : ∀ k, mvfderiv 𝓘(ℝ, E) (g k) x = ∑ i, φ k (fderiv ℝ (X.reading c s.1) y (v i)) •
        mvfderiv 𝓘(ℝ, E) (H x i) x := by
      intro k
      refine sub_eq_zero.1 (DualMetric.eq_zero_of_apply v (c := c) (by simpa using hx) fun j => ?_)
      have hd : DifferentiableAt ℝ (X.reading c s.1) y :=
        ((hs.2 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hy)).differentiableAt (by simp)
      have h4 : ∀ i, mvfderiv 𝓘(ℝ, E) (H x i) x ((trivializationAt E (TangentSpace 𝓘(ℝ, E))
          c).symmL ℝ x (v j)) = if i = j then 1 else 0 := fun i => by
        rw [hder (H x i) (r i) (hH x hx i), ContinuousLinearMap.fderiv]
        simp [r, Finsupp.single_apply, eq_comm]
      have h5 : ∀ w : TangentSpace 𝓘(ℝ, E) x, (∑ i, φ k (fderiv ℝ (X.reading c s.1) y (v i)) •
          mvfderiv 𝓘(ℝ, E) (H x i) x) w = ∑ i, φ k (fderiv ℝ (X.reading c s.1) y (v i)) •
            mvfderiv 𝓘(ℝ, E) (H x i) x w := fun w => sum_apply _ _ _
      refine sub_eq_zero.2 ((hder (g k) _ (hg k) (v j)).trans (Eq.trans ?_ (h5 _).symm))
      rw [fderiv_comp _ (φ k).differentiableAt hd, ContinuousLinearMap.fderiv]
      simp only [h4]
      simp
    have h3 : ∀ k, (D (contMDiffSections.smulFun (g k) (S x k))).1 x =
        g k x • (D (S x k)).1 x + ∑ i, φ k (fderiv ℝ (X.reading c s.1) y (v i)) •
          (P i k x).1 x := by
      intro k
      have h4 : (commutatorFun D (g k) (S x k)).1 x =
        (D (contMDiffSections.smulFun (g k) (S x k))).1 x - g k x • (D (S x k)).1 x := rfl
      rw [← sub_eq_iff_eq_add', ← h4, hσ, h2, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, ← hσ]
    show X.coord c x ((D s).1 x) = _
    rw [h1]
    simp only [h3, map_sum, map_add, map_smul, Finset.sum_add_distrib, sum_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [add_comm, Finset.sum_comm]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_)
    rw [(hg k).self_of_nhds, hyx]
    rfl

end Published3.Links.SymbolReadings
