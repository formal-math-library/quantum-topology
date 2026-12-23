/-
The tangent space of the irreducible locus at the class of a representation as the space of
crossed homomorphisms modulo the principal ones.
-/
import Canon.Lemmas.SU2Rep.FreeTraceCharts
import Canon.Lemmas.SU2Rep.LocusDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The tangent space of the irreducible locus

Let `Γ` be a group whose irreducible classes lie in charts by `n` trace functions and whose
irreducible representations have `h¹ = n`, for instance a free group or the group of a closed
surface.  At an irreducible representation `ρ` with class `x` a crossed homomorphism `f` gives a
tangent vector at `x`, the one along which every trace function `δ` has the derivative
`Re tr (f δ * ρ δ)`; every tangent vector arises so, and `f` gives `0` exactly when it is
principal.

## Main definitions

* `SU2Rep.HasTangentCharts Γ n`: the hypothesis on the group.
* `SU2Rep.traceTangent ρ γ`: the linear map `f ↦ (Re tr (f (γ i) * ρ (γ i)))_i`.
* `SU2Rep.tangentOfCocycle hρ`: the tangent vector at the class of `ρ` given by a function on
  `Γ`.

## Main results

* `SU2Rep.hasTangentCharts_of_freeGroupBasis`, `SU2Rep.IsStandardGenerators.hasTangentCharts`.
* `SU2Rep.contMDiff_traceCoord_locus`: trace coordinates are smooth.
* `SU2Rep.HasTangentCharts.mfderiv_traceCoord`: their derivative along a crossed homomorphism.
* `SU2Rep.HasTangentCharts.exists_tangentOfCocycle_eq`,
  `SU2Rep.HasTangentCharts.tangentOfCocycle_eq_zero_iff`.
-/

open Matrix Topology Module
open scoped Manifold ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- The real number `Re tr (f δ * ρ δ)`, the derivative of the trace function of `δ` along `f`,
as a linear form in the function `f`. -/
noncomputable def traceForm₁ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (δ : Γ) :
    (Γ → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ :=
  Complex.reLm ∘ₗ (Matrix.traceLinearMap (Fin 2) ℝ ℂ) ∘ₗ (LinearMap.mulRight ℝ (ρ δ).1) ∘ₗ
    LinearMap.proj δ

/-- The linear map that sends a function `f` on `Γ` to the derivatives along `f` of the trace
functions of `γ 0, …, γ (n - 1)`. -/
noncomputable def traceTangent (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Fin n → Γ) :
    (Γ → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun i => traceForm₁ ρ (γ i)

/-- The components of `traceTangent`. -/
theorem traceTangent_apply (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Fin n → Γ)
    (f : Γ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    traceTangent ρ γ f i = ((f (γ i) * (ρ (γ i)).1).trace).re := rfl

/-- Principal crossed homomorphisms change no trace function. -/
theorem traceTangent_eq_zero_of_mem_coboundaries {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (γ : Fin n → Γ) {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ coboundaries ρ) :
    traceTangent ρ γ f = 0 :=
  PiLp.ext fun i => re_trace_mul_eq_zero_of_mem_coboundaries hf (γ i)

/-- The class of a representation lies in the irreducible locus exactly when the representation is
irreducible. -/
theorem mk_mem_irreducibleLocus_iff {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} :
    RepSpace.mk ρ ∈ irreducibleLocus Γ ↔ IsIrreducible ρ := by
  refine ⟨fun ⟨σ, hσ, hirr⟩ => ?_, fun h => ⟨ρ, rfl, h⟩⟩
  obtain ⟨A, rfl⟩ := Quotient.exact hσ
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute σ).1 hirr
  refine (forall_invariant_iff_exists_not_commute _).2 ⟨γ, δ, fun e => hne ?_⟩
  have e' : MulAut.conj A (σ γ * σ δ) = MulAut.conj A (σ δ * σ γ) := by
    rw [map_mul, map_mul]
    exact e
  exact (MulAut.conj A).injective e'

/-- A chart by trace functions, conjugated so that it passes through a given representation of
one of its classes. -/
theorem TraceChart.exists_through (c : TraceChart Γ n)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ c.image) :
    ∃ c' : TraceChart Γ n, c'.γ = c.γ ∧ c'.V = c.V ∧ c'.σ (c.coord (RepSpace.mk ρ)) = ρ ∧
      c'.image = c.image := by
  obtain ⟨A, hA⟩ : ∃ A, conj A (c.σ (c.coord (RepSpace.mk ρ))) = ρ :=
    Quotient.exact (c.mk_coord hρ)
  have hmk : ∀ y, RepSpace.mk (conj A (c.σ y)) = RepSpace.mk (c.σ y) := fun y =>
    (Quotient.sound (s := conjSetoid Γ) ⟨A, rfl⟩).symm
  have himage : {x : RepSpace Γ | ∃ y ∈ c.V, x = RepSpace.mk (conj A (c.σ y))} = c.image := by
    simp only [hmk]
    rfl
  refine ⟨⟨c.V, fun y => conj A (c.σ y), c.γ, c.isOpen_V, fun δ p q => ?_, fun y hy => ?_,
    fun y hy j => ?_, himage ▸ c.isOpen_image⟩, rfl, rfl, hA, himage⟩
  · exact contDiffOn_su2_mul (U := fun y => A * c.σ y δ) (W := fun _ => A⁻¹)
      (contDiffOn_su2_mul (U := fun _ => A) (fun _ _ => contDiffOn_const)
        fun p q => c.contDiffOn δ p q) (fun _ _ => contDiffOn_const) p q
  · rw [← mk_mem_irreducibleLocus_iff, hmk]
    exact mk_mem_irreducibleLocus_iff.2 (c.isIrreducible y hy)
  · change ((A * c.σ y (c.γ j) * A⁻¹).1.trace).re = y j
    rw [trace_conj]
    exact c.re_trace y hy j

variable (Γ) in
/-- The hypothesis under which the tangent spaces of the irreducible locus of `Γ` are read off
crossed homomorphisms: the irreducible classes lie in charts by `n` trace functions, and at
irreducible representations the crossed homomorphisms form a finite-dimensional space whose
quotient by the principal ones has dimension `n`. -/
structure HasTangentCharts (n : ℕ) : Prop where
  /-- Every irreducible class lies in the image of a chart by `n` trace functions. -/
  exists_chart : ∀ x ∈ irreducibleLocus Γ, ∃ c : TraceChart Γ n, x ∈ c.image
  /-- The crossed homomorphisms form a finite-dimensional space. -/
  finite_cocycles : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, Module.Finite ℝ (cocycles ρ)
  /-- At an irreducible representation `h¹ = n`. -/
  h1_eq : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, IsIrreducible ρ → h1 ρ = n

/-- Free groups on finitely many generators satisfy the hypothesis, with `n = 3 m - 3`. -/
theorem hasTangentCharts_of_freeGroupBasis {g : ℕ} (x : FreeGroupBasis (Fin g) Γ) :
    HasTangentCharts Γ (3 * g - 3) where
  exists_chart := by
    have key : ∀ m : ℕ, m = Fintype.card (Fin g) → ∀ c ∈ irreducibleLocus Γ,
        ∃ t : TraceChart Γ (3 * m - 3), c ∈ t.image := by
      rintro m rfl _ ⟨ρ₀, rfl, h₀⟩
      exact exists_traceChart_of_freeGroupBasis x h₀
    exact key g (Fintype.card_fin g).symm
  finite_cocycles := finite_cocycles_of_freeGroupBasis x
  h1_eq ρ h := by
    rw [h1_of_freeGroupBasis x h, Fintype.card_fin]

/-- Surface groups satisfy the hypothesis, with `n = 6 g - 6`. -/
theorem IsStandardGenerators.hasTangentCharts {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) : HasTangentCharts Γ (6 * g - 6) where
  exists_chart x hx := by
    obtain ⟨c, hc⟩ := hab.exists_atlas
    rw [← hc] at hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
    exact ⟨c m, hm⟩
  finite_cocycles := hab.finite_cocycles
  h1_eq _ h := hab.h1_eq h

/-- The irreducible locus of a group with tangent charts is a smooth manifold in trace
coordinates. -/
theorem HasTangentCharts.hasTraceCharts (hΓ : HasTangentCharts Γ n) : HasTraceCharts Γ n :=
  hasTraceCharts_of_forall_exists_traceChart hΓ.exists_chart

/-! ### Smoothness of trace coordinates -/

section Smooth

variable [HasTraceCharts Γ n]

/-- The preferred chart at a class is a trace chart. -/
theorem isTraceChart_chartAt_locus (x : irreducibleLocus Γ) :
    HasTraceCharts.IsTraceChart (chartAt (EuclideanSpace ℝ (Fin n)) x) :=
  chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x

/-- Trace coordinates are smooth functions on the irreducible locus. -/
theorem contMDiff_traceCoord_locus {k : ℕ} (γ : Fin k → Γ) :
    ContMDiff (𝓡 n) (𝓡 k) ∞ (traceCoord γ) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (continuous_repSpaceTrace (γ i)).comp continuous_subtype_val)).continuousAt, ?_⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he := isTraceChart_chartAt_locus (n := n) x
  have hmem : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  exact ((contDiffOn_euclidean.2 fun i => he.2 (γ i)).contDiffAt
    (e.open_target.mem_nhds hmem)).contDiffWithinAt

/-- Elements of `Γ` whose trace functions are the coordinates of the preferred chart at a
class. -/
noncomputable def chartWords (x : irreducibleLocus Γ) : Fin n → Γ :=
  (isTraceChart_chartAt_locus (n := n) x).1.choose

/-- The preferred chart at a class is given by the trace functions of its words. -/
theorem chartAt_eq_traceCoord (x : irreducibleLocus Γ) {z : irreducibleLocus Γ}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :
    chartAt (EuclideanSpace ℝ (Fin n)) x z = traceCoord (chartWords (n := n) x) z :=
  (isTraceChart_chartAt_locus (n := n) x).1.choose_spec z hz

/-- The tangent vector at the class of an irreducible representation `ρ` given by a function `f`
on `Γ`: its coordinates in the preferred chart are the derivatives along `f` of the coordinate
trace functions. -/
noncomputable def tangentOfCocycle {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) :
    (Γ → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ]
      TangentSpace (𝓡 n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ) :=
  traceTangent ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩)

end Smooth

/-! ### Derivatives along the chart through a representation -/

namespace TraceChart

variable (c : TraceChart Γ n)

/-- The tangents of a chart are crossed homomorphisms. -/
theorem tangentCocycle_mem {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ c.V) (i : Fin n) :
    tangentCocycle c.σ y i ∈ cocycles (c.σ y) :=
  tangentCocycle_mem_cocycles c.σ (fun δ p q => c.differentiableAt hy δ p q) i

/-- The tangents of a chart are dual to the differentials of its coordinate trace functions. -/
theorem traceTangent_tangentCocycle {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ c.V) (i : Fin n) :
    traceTangent (c.σ y) c.γ (tangentCocycle c.σ y i) = EuclideanSpace.single i 1 := by
  refine PiLp.ext fun j => ?_
  rw [traceTangent_apply,
    ← fderiv_re_trace c.σ (fun δ p q => c.differentiableAt hy δ p q) i (c.γ j)]
  have h : (fun z => ((c.σ z (c.γ j)).1.trace).re) =ᶠ[𝓝 y]
      fun z : EuclideanSpace ℝ (Fin n) => z j := by
    filter_upwards [c.isOpen_V.mem_nhds hy] with z hz
    exact c.re_trace z hz j
  rw [h.fderiv_eq]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).fderiv

/-- A crossed homomorphism at a representation of a chart differs by a principal one from the
combination of the tangents of the chart with its derivatives of the coordinates. -/
theorem sub_sum_smul_tangentCocycle_mem (hΓ : HasTangentCharts Γ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ c.V) {f : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles (c.σ y)) :
    f - ∑ i, traceTangent (c.σ y) c.γ f i • tangentCocycle c.σ y i ∈ coboundaries (c.σ y) := by
  have := hΓ.finite_cocycles (c.σ y)
  let T : cocycles (c.σ y) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (traceTangent (c.σ y) c.γ).comp (cocycles (c.σ y)).subtype
  have hsurj : Function.Surjective T := by
    intro v
    refine ⟨∑ i, v i • ⟨_, c.tangentCocycle_mem hy i⟩, ?_⟩
    rw [map_sum]
    simp only [map_smul]
    calc ∑ i, v i • T ⟨_, c.tangentCocycle_mem hy i⟩ = ∑ i, v i • EuclideanSpace.single i 1 :=
          Finset.sum_congr rfl fun i _ => congrArg (v i • ·) (c.traceTangent_tangentCocycle hy i)
      _ = v := by simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have hle : (coboundaries (c.σ y)).submoduleOf (cocycles (c.σ y)) ≤ LinearMap.ker T :=
    fun u hu => traceTangent_eq_zero_of_mem_coboundaries c.γ hu
  have hker : LinearMap.ker T = (coboundaries (c.σ y)).submoduleOf (cocycles (c.σ y)) := by
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_euclideanSpace_fin] at h1
    have h2 := h1_add_finrank_coboundaries (c.σ y)
    rw [hΓ.h1_eq _ (c.isIrreducible y hy)] at h2
    rw [(Submodule.submoduleOfEquivOfLe (coboundaries_le_cocycles (c.σ y))).finrank_eq]
    omega
  have hw : f - ∑ i, traceTangent (c.σ y) c.γ f i • tangentCocycle c.σ y i ∈
      cocycles (c.σ y) :=
    Submodule.sub_mem _ hf (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (c.tangentCocycle_mem hy i))
  have h0 : T ⟨_, hw⟩ = 0 := by
    change traceTangent (c.σ y) c.γ (f - ∑ i, _) = 0
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, c.traceTangent_tangentCocycle hy]
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (traceTangent (c.σ y) c.γ f)).symm
  have h1 : (⟨_, hw⟩ : cocycles (c.σ y)) ∈ LinearMap.ker T := h0
  rw [hker] at h1
  exact h1

/-- The derivative of a trace function along a crossed homomorphism is the derivative of the
trace function along the chart, in the direction of the derivatives of the coordinates. -/
theorem re_trace_eq_fderiv (hΓ : HasTangentCharts Γ n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ c.V) {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles (c.σ y)) (δ : Γ) :
    ((f δ * (c.σ y δ).1).trace).re =
      fderiv ℝ (fun z => ((c.σ z δ).1.trace).re) y (traceTangent (c.σ y) c.γ f) := by
  have h := re_trace_mul_eq_zero_of_mem_coboundaries
    (c.sub_sum_smul_tangentCocycle_mem hΓ hy hf) δ
  have h' : traceForm₁ (c.σ y) δ
      (f - ∑ i, traceTangent (c.σ y) c.γ f i • tangentCocycle c.σ y i) = 0 := h
  rw [map_sub, map_sum, sub_eq_zero] at h'
  simp only [map_smul] at h'
  have hv := congrArg (fderiv ℝ (fun z => ((c.σ z δ).1.trace).re) y)
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (traceTangent (c.σ y) c.γ f))
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr] at hv
  rw [← hv]
  refine h'.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [fderiv_re_trace c.σ (fun δ p q => c.differentiableAt hy δ p q) i δ]
  rfl

end TraceChart

/-! ### The tangent space of the locus -/

namespace HasTangentCharts

variable [HasTraceCharts Γ n] {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- The derivative of trace coordinates along a crossed homomorphism. -/
theorem mfderiv_traceCoord (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) {k : ℕ} (γ : Fin k → Γ)
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ) :
    mfderiv (𝓡 n) (𝓡 k) (traceCoord γ) ⟨RepSpace.mk ρ, hρ⟩ (tangentOfCocycle hρ f) =
      traceTangent ρ γ f := by
  obtain ⟨c₀, hc₀⟩ := hΓ.exists_chart _ hρ
  obtain ⟨c, y₀, hy, hσ⟩ : ∃ (c : TraceChart Γ n) (y₀ : EuclideanSpace ℝ (Fin n)),
      y₀ ∈ c.V ∧ c.σ y₀ = ρ := by
    obtain ⟨c, -, hV, hσ, -⟩ := c₀.exists_through hc₀
    exact ⟨c, _, hV ▸ c₀.coord_mem hc₀, hσ⟩
  subst hσ
  classical
  set ξ : irreducibleLocus Γ := ⟨RepSpace.mk (c.σ y₀), hρ⟩ with hξ
  set e := chartAt (EuclideanSpace ℝ (Fin n)) ξ with he
  set cls : EuclideanSpace ℝ (Fin n) → irreducibleLocus Γ := fun z =>
    if hz : z ∈ c.V then ⟨RepSpace.mk (c.σ z), mk_mem_irreducibleLocus_iff.2 (c.isIrreducible z hz)⟩
    else ξ with hcls
  have hcls_val : ∀ z ∈ c.V, (cls z).1 = RepSpace.mk (c.σ z) := fun z hz => by
    rw [hcls]
    simp only [dif_pos hz]
  have hcls₀ : cls y₀ = ξ := Subtype.ext (hcls_val y₀ hy)
  have hcont : ContinuousOn cls c.V := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact c.continuousOn_mk.congr hcls_val
  have hev : ∀ᶠ z in 𝓝 y₀, z ∈ c.V ∧ cls z ∈ e.source := by
    have h1 : ∀ᶠ z in 𝓝 y₀, z ∈ c.V := c.isOpen_V.mem_nhds hy
    refine h1.and ?_
    refine (hcont.continuousAt (c.isOpen_V.mem_nhds hy)).preimage_mem_nhds
      (e.open_source.mem_nhds ?_)
    rw [hcls₀]
    exact mem_chart_source _ ξ
  set H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z => WithLp.toLp 2 fun j => ((c.σ z (chartWords (n := n) ξ j)).1.trace).re with hH
  have hdρ : ∀ δ p q, DifferentiableAt ℝ (fun z => (c.σ z δ).1 p q) y₀ :=
    fun δ p q => c.differentiableAt hy δ p q
  have htd : ∀ δ, DifferentiableAt ℝ (fun z => ((c.σ z δ).1.trace).re) y₀ := fun δ =>
    ((contDiffOn_re_trace c.contDiffOn δ).contDiffAt (c.isOpen_V.mem_nhds hy)).differentiableAt
      (by simp)
  have hHd : DifferentiableAt ℝ H y₀ := differentiableAt_euclidean.2 fun j => htd _
  have hHy : H y₀ = e ξ := by
    rw [he, chartAt_eq_traceCoord ξ (mem_chart_source _ ξ)]
    rfl
  have heH : ∀ᶠ z in 𝓝 y₀, e.symm (H z) = cls z := by
    filter_upwards [hev] with z hz
    have h1 : H z = e (cls z) := by
      rw [he, chartAt_eq_traceCoord ξ hz.2]
      refine PiLp.ext fun j => ?_
      change _ = RepSpace.trace _ (cls z).1
      rw [hcls_val z hz.1, repSpaceTrace_mk]
    rw [h1, e.left_inv hz.2]
  set v := traceTangent (c.σ y₀) c.γ f with hv
  have hDH : fderiv ℝ H y₀ v = traceTangent (c.σ y₀) (chartWords (n := n) ξ) f := by
    refine PiLp.ext fun j => ?_
    have h1 : fderiv ℝ (fun z => H z j) y₀ v = fderiv ℝ H y₀ v j := by
      have h2 := ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp y₀
        hHd.hasFDerivAt).fderiv
      exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) h2
    rw [← h1, traceTangent_apply, c.re_trace_eq_fderiv hΓ hy hf, hH]
  have hGd : DifferentiableAt ℝ (fun w => traceCoord γ (e.symm w)) (e ξ) :=
    (contDiffOn_euclidean.2 fun i =>
      (isTraceChart_chartAt_locus (n := n) ξ).2 (γ i)).contDiffAt
      (e.open_target.mem_nhds (e.map_source (mem_chart_source _ ξ))) |>.differentiableAt (by simp)
  have hmd : MDifferentiableAt (𝓡 n) (𝓡 k) (traceCoord γ) ξ :=
    (contMDiff_traceCoord_locus (n := n) γ).mdifferentiableAt (by simp)
  have hkey : (mfderiv (𝓡 n) (𝓡 k) (traceCoord γ) ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] _) =
      fderiv ℝ (fun w => traceCoord γ (e.symm w)) (e ξ) := by
    refine hmd.mfderiv.trans ?_
    simp only [writtenInExtChartAt, extChartAt, mfld_simps, fderivWithin_univ]
    rfl
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
    L (traceTangent (c.σ y₀) (chartWords (n := n) ξ) f)) hkey).trans ?_
  change fderiv ℝ (fun w => traceCoord γ (e.symm w)) (e ξ)
    (traceTangent (c.σ y₀) (chartWords (n := n) ξ) f) = _
  rw [← hDH]
  refine PiLp.ext fun i => ?_
  rw [traceTangent_apply, c.re_trace_eq_fderiv hΓ hy hf]
  have hcomp : (fun z => ((c.σ z (γ i)).1.trace).re) =ᶠ[𝓝 y₀]
      fun z => traceCoord γ (e.symm (H z)) i := by
    filter_upwards [heH, hev] with z hz hz'
    change _ = RepSpace.trace (γ i) (e.symm (H z)).1
    rw [hz, hcls_val z hz'.1, repSpaceTrace_mk]
  rw [hcomp.fderiv_eq, ← hv]
  rw [← hHy] at hGd ⊢
  have h2 := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).hasFDerivAt.comp y₀
    (hGd.hasFDerivAt.comp y₀ hHd.hasFDerivAt)).fderiv
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) h2).symm

/-- A crossed homomorphism gives the zero tangent vector exactly when it is principal. -/
theorem tangentOfCocycle_eq_zero_iff (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) {f : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles ρ) : tangentOfCocycle (n := n) hρ f = 0 ↔ f ∈ coboundaries ρ := by
  refine ⟨fun h0 => ?_, fun h => traceTangent_eq_zero_of_mem_coboundaries _ h⟩
  obtain ⟨γ₀, δ₀, hne⟩ :=
    (forall_invariant_iff_exists_not_commute ρ).1 (mk_mem_irreducibleLocus_iff.1 hρ)
  refine mem_coboundaries_of_re_trace_eq_zero hne hf fun δ => ?_
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0)
    (hΓ.mfderiv_traceCoord hρ (fun _ : Fin 1 => δ) hf)
  rw [h0, map_zero, traceTangent_apply] at h1
  exact h1.symm

/-- Every tangent vector at the class of an irreducible representation is given by a crossed
homomorphism. -/
theorem exists_tangentOfCocycle_eq (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (v : TangentSpace (𝓡 n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ)) :
    ∃ f ∈ cocycles ρ, tangentOfCocycle hρ f = v := by
  have := hΓ.finite_cocycles ρ
  let T : cocycles ρ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (traceTangent ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩)).comp (cocycles ρ).subtype
  have hker : LinearMap.ker T = (coboundaries ρ).submoduleOf (cocycles ρ) := by
    ext u
    exact hΓ.tangentOfCocycle_eq_zero_iff hρ u.2
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := h1_add_finrank_coboundaries ρ
    rw [hΓ.h1_eq _ (mk_mem_irreducibleLocus_iff.1 hρ)] at h2
    rw [hker, (Submodule.submoduleOfEquivOfLe (coboundaries_le_cocycles ρ)).finrank_eq] at h1
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨u, hu⟩ := hsurj v
  exact ⟨u.1, u.2, hu⟩

end HasTangentCharts

end SU2Rep
