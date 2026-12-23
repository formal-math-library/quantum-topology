/-
The finite-dimensional immersion criterion, and smooth curves defined on the circle.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

section

/-!
# Immersion criterion for finite-dimensional manifolds without boundary

Mathlib defines `Manifold.IsImmersionAt` by a normal form in charts and does not yet relate it to
the differential. This file proves the classical criterion in the setting needed for curves and
surfaces in 3-manifolds: real manifolds modelled on finite-dimensional normed spaces, without
boundary (model with corners `𝓘(ℝ, E)`).

## Main results

* `Manifold.exists_straightening`: the analytic core (inverse function theorem): a `C^n` map with
  injective derivative at a point becomes a linear inclusion after a local `C^n` change of
  coordinates in the codomain.
* `Manifold.isImmersionAt_of_injective_mfderiv`: a map which is `C^n` near `x` with injective
  `mfderiv` at `x` is an immersion at `x`.
* `Manifold.isImmersion_of_injective_mfderiv`: the global version.
* `Manifold.isSmoothEmbedding_of_injective_mfderiv`: an injective `C^n` map with injective
  differentials from a compact manifold to a Hausdorff manifold is a smooth embedding.
* `Manifold.IsImmersionAt.injective_mfderiv`: conversely, the differential of an immersion is
  injective; hence `Manifold.isImmersion_iff_injective_mfderiv` and
  `Manifold.isSmoothEmbedding_iff_injective_mfderiv`.
-/

open Set Function
open scoped Topology ContDiff Manifold

namespace Manifold

section Charts

variable {E E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E'' N]

/-- For manifolds without boundary modelled on normed spaces, the differential of `f` at `x` is
the Fréchet derivative of `f` read in the preferred charts at `x` and `f x`. -/
lemma mfderiv_eq_fderiv_chart {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E'') f x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x =
      fderiv ℝ ((chartAt E'' (f x)) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) := by
  rw [h.mfderiv]
  simp [writtenInExtChartAt]
  rfl

end Charts

section Converse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E'' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E'' N] {n : ℕ∞ω}

/-- The differential of an immersion (in Mathlib's chart-based sense, between manifolds without
boundary modelled on normed spaces) is injective. -/
theorem IsImmersionAtOfComplement.injective_mfderiv [IsManifold 𝓘(𝕜, E) n M]
    [IsManifold 𝓘(𝕜, E'') n N] (hn : n ≠ 0) {f : M → N} {x : M}
    (h : IsImmersionAtOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, E'') n f x) :
    Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x) := by
  have h1 : (1 : ℕ∞ω) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  set φ := h.domChart with hφ
  set ψ := h.codChart with hψ
  have hx : x ∈ φ.source := h.mem_domChart_source
  have hfx : f x ∈ ψ.source := h.mem_codChart_source
  have hφm : φ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1 h.domChart_mem_maximalAtlas
  have hψm : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E'') 1 N :=
    IsManifold.maximalAtlas_subset_of_le h1 h.codChart_mem_maximalAtlas
  have hφd : φ.MDifferentiable 𝓘(𝕜, E) 𝓘(𝕜, E) :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas hφm hy).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas hφm hy).mdifferentiableWithinAt⟩
  have hfd : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E'') f x := h.contMDiffAt.mdifferentiableAt hn
  have hψd : MDifferentiableAt 𝓘(𝕜, E'') 𝓘(𝕜, E'') ψ (f x) :=
    mdifferentiableAt_of_mem_maximalAtlas hψm hfx
  -- the linear inclusion `u ↦ equiv (u, 0)`
  let ι : E →L[𝕜] E'' := (h.equiv : (E × F) →L[𝕜] E'').comp (ContinuousLinearMap.inl 𝕜 E F)
  have hι : Injective ι := fun u v huv => by
    have := h.equiv.injective huv
    simpa using this
  -- the identity `ψ ∘ f = ι ∘ φ` near `x`
  have heq : (ψ ∘ f) =ᶠ[𝓝 x] (ι ∘ φ) := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    have hu : φ y ∈ (φ.extend 𝓘(𝕜, E)).target := by
      simpa using φ.map_source hy
    have := h.writtenInCharts hu
    have hy' : h.domChart.symm (φ y) = y := φ.left_inv hy
    simpa [ι, hy'] using this
  have hcomp1 : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') (ψ ∘ f) x =
      (mfderiv 𝓘(𝕜, E'') 𝓘(𝕜, E'') ψ (f x)).comp (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x) :=
    mfderiv_comp x hψd hfd
  have hιd : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E'') ι (φ x) :=
    ι.contMDiff.mdifferentiableAt (n := 1) one_ne_zero
  have hcomp2 : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') (ι ∘ φ) x =
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') ι (φ x)).comp (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) φ x) :=
    mfderiv_comp x hιd (hφd.mdifferentiableAt hx)
  have hιf : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') ι (φ x) = ι := by
    rw [mfderiv_eq_fderiv]; exact ι.fderiv
  intro v w hvw
  have key : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') (ψ ∘ f) x v = mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') (ψ ∘ f) x w := by
    rw [hcomp1]
    show (mfderiv 𝓘(𝕜, E'') 𝓘(𝕜, E'') ψ (f x)) ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x) v) =
      (mfderiv 𝓘(𝕜, E'') 𝓘(𝕜, E'') ψ (f x)) ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x) w)
    rw [hvw]
  rw [heq.mfderiv_eq, hcomp2, hιf] at key
  exact hφd.mfderiv_injective hx (hι key)


/-- The differential of an immersion at a point is injective. -/
theorem IsImmersionAt.injective_mfderiv [IsManifold 𝓘(𝕜, E) n M]
    [IsManifold 𝓘(𝕜, E'') n N] (hn : n ≠ 0) {f : M → N} {x : M}
    (h : IsImmersionAt 𝓘(𝕜, E) 𝓘(𝕜, E'') n f x) :
    Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x) := by
  obtain ⟨F, _, _, hF⟩ := h
  exact hF.injective_mfderiv hn

/-- Every differential of an immersion is injective. -/
theorem IsImmersion.injective_mfderiv [IsManifold 𝓘(𝕜, E) n M]
    [IsManifold 𝓘(𝕜, E'') n N] (hn : n ≠ 0) {f : M → N}
    (h : IsImmersion 𝓘(𝕜, E) 𝓘(𝕜, E'') n f) (x : M) :
    Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x) :=
  (h.isImmersionAt x).injective_mfderiv hn

end Converse

variable {E E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']

/-- An injective continuous linear map `A` between finite-dimensional real normed spaces,
together with a complement `q` of its range, gives the continuous linear equivalence
`(u, v) ↦ A u + v` from `E × q` onto the codomain. -/
noncomputable def coprodComplEquiv (A : E →L[ℝ] E'') (hA : Injective A)
    (q : Submodule ℝ E'') (hq : IsCompl (LinearMap.range (A : E →ₗ[ℝ] E'')) q) :
    (E × q) ≃L[ℝ] E'' :=
  (LinearEquiv.ofBijective ((A : E →ₗ[ℝ] E'').coprod q.subtype) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨u, v⟩ h
      simp only [LinearMap.coprod_apply, ContinuousLinearMap.coe_coe, Submodule.subtype_apply] at h
      have h1 : A u ∈ LinearMap.range (A : E →ₗ[ℝ] E'') := ⟨u, rfl⟩
      have h2 : A u ∈ q := by
        have : A u = -(v : E'') := eq_neg_of_add_eq_zero_left h
        rw [this]; exact q.neg_mem v.2
      have h3 : A u = 0 := by
        have := hq.disjoint.le_bot (show A u ∈ LinearMap.range (A : E →ₗ[ℝ] E'') ⊓ q from ⟨h1, h2⟩)
        simpa using this
      have hu : u = 0 := hA (by simpa using h3)
      have hv : (v : E'') = 0 := by simpa [h3] using h
      ext <;> simp [hu, hv]
    · rw [← LinearMap.range_eq_top, LinearMap.range_coprod]
      simpa using hq.sup_eq_top)).toContinuousLinearEquiv

/-- The equivalence `coprodComplEquiv` is `(u, v) ↦ A u + v`. -/
@[simp]
lemma coprodComplEquiv_apply (A : E →L[ℝ] E'') (hA : Injective A)
    (q : Submodule ℝ E'') (hq : IsCompl (LinearMap.range (A : E →ₗ[ℝ] E'')) q) (p : E × q) :
    coprodComplEquiv A hA q hq p = A p.1 + (p.2 : E'') := rfl

/-- Local straightening of a map with injective derivative (the analytic core of the immersion
theorem). If `g` is `C^n` (`n ≠ 0`) on an open set `U` of a finite-dimensional space and its
derivative at `a ∈ U` is injective, then there are a complement `q` of the range of that
derivative, a linear equivalence `L : E × q ≃ E''` and a `C^n` local diffeomorphism `Θ` of the
codomain such that `Θ (g u) = L (u, 0)` for all `u` in a neighbourhood `V ⊆ U` of `a`. -/
theorem exists_straightening {n : ℕ∞ω} (hn : n ≠ 0) {g : E → E''} {U : Set E} (hU : IsOpen U)
    {a : E} (ha : a ∈ U) (hg : ContDiffOn ℝ n g U) (hinj : Injective (fderiv ℝ g a)) :
    ∃ (q : Submodule ℝ E'') (_ : IsCompl (LinearMap.range (fderiv ℝ g a : E →ₗ[ℝ] E'')) q)
      (L : (E × q) ≃L[ℝ] E'') (Θ : OpenPartialHomeomorph E'' E'')
      (V : Set E), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ n Θ Θ.source ∧
        ContDiffOn ℝ n Θ.symm Θ.target ∧ ∀ u ∈ V, g u ∈ Θ.source ∧ Θ (g u) = L (u, 0) := by
  classical
  set A : E →L[ℝ] E'' := fderiv ℝ g a with hA
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range (A : E →ₗ[ℝ] E''))
  let L : (E × q) ≃L[ℝ] E'' := coprodComplEquiv A hinj q hq
  -- the auxiliary map `G (u, v) = g u + v`
  let G : E × q → E'' := fun p => g p.1 + (p.2 : E'')
  have hUq : IsOpen (U ×ˢ (univ : Set q)) := hU.prod isOpen_univ
  have hG : ContDiffOn ℝ n G (U ×ˢ (univ : Set q)) := by
    refine ContDiffOn.add (hg.comp contDiff_fst.contDiffOn fun p hp => hp.1) ?_
    exact (q.subtypeL.contDiff.comp contDiff_snd).contDiffOn
  have hgd : HasFDerivAt g A a :=
    ((hg.contDiffAt (hU.mem_nhds ha)).differentiableAt hn).hasFDerivAt
  have hGd : HasFDerivAt G (L : (E × q) →L[ℝ] E'') (a, 0) := by
    have h1 : HasFDerivAt (fun p : E × q => g p.1)
        (A.comp (ContinuousLinearMap.fst ℝ E q)) (a, 0) :=
      hgd.comp (a, (0 : q)) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : E × q => (p.2 : E''))
        (q.subtypeL.comp (ContinuousLinearMap.snd ℝ E q)) (a, 0) :=
      q.subtypeL.hasFDerivAt.comp (a, (0 : q)) hasFDerivAt_snd
    have hL : (L : (E × q) →L[ℝ] E'') = A.comp (ContinuousLinearMap.fst ℝ E q) +
        q.subtypeL.comp (ContinuousLinearMap.snd ℝ E q) := by
      ext p <;> simp [L]
    rw [hL]
    exact h1.add h2
  have hGa : ContDiffAt ℝ n G (a, 0) := hG.contDiffAt (hUq.mem_nhds ⟨ha, mem_univ _⟩)
  let Γ₀ : OpenPartialHomeomorph (E × q) E'' := hGa.toOpenPartialHomeomorph G hGd hn
  -- the open set on which the derivative of `G` is invertible
  let W : Set (E × q) := Γ₀.source ∩ ((U ×ˢ (univ : Set q)) ∩
    (fderiv ℝ G) ⁻¹' range ((↑) : ((E × q) ≃L[ℝ] E'') → (E × q) →L[ℝ] E''))
  have hWopen : IsOpen W := by
    refine Γ₀.open_source.inter ?_
    exact (hG.continuousOn_fderiv_of_isOpen hUq
      (ENat.one_le_iff_ne_zero_withTop.mpr hn)).isOpen_inter_preimage hUq
        (ContinuousLinearEquiv.isOpen)
  have haW : (a, (0 : q)) ∈ W := by
    refine ⟨hGa.mem_toOpenPartialHomeomorph_source hGd hn, ⟨ha, mem_univ _⟩, ?_⟩
    exact ⟨L, hGd.fderiv.symm⟩
  let Γ : OpenPartialHomeomorph (E × q) E'' := Γ₀.restrOpen W hWopen
  have hΓsrc : Γ.source = W := by
    simp only [Γ, OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr inter_subset_left
  have hΓcoe : (Γ : E × q → E'') = G := rfl
  have hΓsymm : ContDiffOn ℝ n Γ.symm Γ.target := by
    intro y hy
    have hy' : Γ.symm y ∈ W := hΓsrc ▸ Γ.map_target hy
    obtain ⟨f', hf'⟩ := hy'.2.2
    have hd : HasFDerivAt Γ (f' : (E × q) →L[ℝ] E'') (Γ.symm y) := by
      rw [hf']
      exact ((hG.contDiffAt (hUq.mem_nhds hy'.2.1)).differentiableAt hn).hasFDerivAt
    exact (Γ.contDiffAt_symm hy hd (hG.contDiffAt (hUq.mem_nhds hy'.2.1))).contDiffWithinAt
  let Θ : OpenPartialHomeomorph E'' E'' := Γ.symm.trans L.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨q, hq, L, Θ, U ∩ (fun u => (u, (0 : q))) ⁻¹' W, ?_, ⟨ha, haW⟩, inter_subset_left,
    ?_, ?_, ?_⟩
  · exact hU.inter (hWopen.preimage (by fun_prop))
  · have : Θ.source = Γ.target := by simp [Θ]
    rw [this]
    exact L.contDiff.comp_contDiffOn hΓsymm
  · have hsub : ∀ z ∈ Θ.target, L.symm z ∈ U ×ˢ (univ : Set q) := by
      intro z hz
      have : L.symm z ∈ Γ.source := by
        simpa [Θ] using hz
      rw [hΓsrc] at this
      exact this.2.1
    exact (hG.comp L.symm.contDiff.contDiffOn hsub)
  · intro u hu
    have huW : (u, (0 : q)) ∈ Γ.source := hΓsrc ▸ hu.2
    have hgu : g u = Γ (u, 0) := by simp [hΓcoe, G]
    refine ⟨?_, ?_⟩
    · have : Θ.source = Γ.target := by simp [Θ]
      rw [this, hgu]; exact Γ.map_source huW
    · show L (Γ.symm (g u)) = L (u, 0)
      rw [hgu, Γ.left_inv huW]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E'' N]

/-- **Immersion criterion, with a prescribed complement.** Let `f : M → N` be a map between
finite-dimensional real manifolds without boundary which is `C^n` (`n ≠ 0`) near `x` and whose
differential at `x` is injective. Then `f` is an immersion at `x` in the sense of Mathlib, with
respect to any complement `F` of the right dimension. -/
theorem isImmersionAtOfComplement_of_injective_mfderiv {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [IsManifold 𝓘(ℝ, E'') n N] (hn : n ≠ 0)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ E'')
    {f : M → N} {x : M} {s : Set M} (hs : s ∈ 𝓝 x)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E'') n f s)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x)) :
    IsImmersionAtOfComplement F 𝓘(ℝ, E) 𝓘(ℝ, E'') n f x := by
  set φ₀ := chartAt E x with hφ₀
  set ψ₀ := chartAt E'' (f x) with hψ₀
  have hfx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E'') n f x := hf.contMDiffAt hs
  have hcont : ContinuousOn f (interior s) := hf.continuousOn.mono interior_subset
  -- the open set of `M` on which everything is defined
  let U₀ : Set M := φ₀.source ∩ (interior s ∩ f ⁻¹' ψ₀.source)
  have hU₀ : IsOpen U₀ :=
    φ₀.open_source.inter (hcont.isOpen_inter_preimage isOpen_interior ψ₀.open_source)
  have hxU₀ : x ∈ U₀ :=
    ⟨mem_chart_source E x, mem_interior_iff_mem_nhds.mpr hs, mem_chart_source E'' (f x)⟩
  let U : Set E := φ₀.target ∩ φ₀.symm ⁻¹' U₀
  have hU : IsOpen U := φ₀.isOpen_inter_preimage_symm hU₀
  let a : E := φ₀ x
  have haU : a ∈ U := ⟨φ₀.map_source (mem_chart_source E x), by
    simpa [a, φ₀.left_inv (mem_chart_source E x)] using hxU₀⟩
  let g : E → E'' := ψ₀ ∘ f ∘ φ₀.symm
  have hg : ContDiffOn ℝ n g U := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n φ₀.symm U :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x)).mono inter_subset_left
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E'') n (f ∘ φ₀.symm) U :=
      hf.comp h1 fun u hu => show φ₀.symm u ∈ s from interior_subset hu.2.2.1
    exact (contMDiffOn_chart (I := 𝓘(ℝ, E'')) (x := f x)).comp h2 fun u hu => hu.2.2.2
  have hginj : Injective (fderiv ℝ g a) := by
    have := mfderiv_eq_fderiv_chart (hfx.mdifferentiableAt hn)
    rw [this] at hinj
    exact hinj
  obtain ⟨q, hq, L, Θ, V, hVo, haV, hVU, hΘ, hΘs, hV⟩ :=
    exists_straightening hn hU haU hg hginj
  -- the new charts
  let s' : Set M := φ₀.source ∩ φ₀ ⁻¹' V
  have hs' : IsOpen s' := φ₀.isOpen_inter_preimage hVo
  let φ : OpenPartialHomeomorph M E := φ₀.restr s'
  let ψ : OpenPartialHomeomorph N E'' := ψ₀.trans Θ
  have hxφ : x ∈ φ.source := by
    simp only [φ, OpenPartialHomeomorph.restr_source, hs'.interior_eq]
    exact ⟨mem_chart_source E x, mem_chart_source E x, haV⟩
  have hga : g a = ψ₀ (f x) := by
    simp [g, a, φ₀.left_inv (mem_chart_source E x)]
  have hfxψ : f x ∈ ψ.source := by
    simp only [ψ, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source E'' (f x), by
      show ψ₀ (f x) ∈ Θ.source
      rw [← hga]; exact (hV a haV).1⟩
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M :=
    restr_mem_maximalAtlas (contDiffGroupoid n 𝓘(ℝ, E)) (IsManifold.chart_mem_maximalAtlas x) hs'
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E'') n N := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · have h1 : ContMDiffOn 𝓘(ℝ, E'') 𝓘(ℝ, E'') n Θ Θ.source :=
        contMDiffOn_iff_contDiffOn.mpr hΘ
      exact h1.comp ((contMDiffOn_chart (I := 𝓘(ℝ, E'')) (x := f x)).mono (by
        simp only [ψ, OpenPartialHomeomorph.trans_source]; exact inter_subset_left)) (by
        simp only [ψ, OpenPartialHomeomorph.trans_source]; exact fun y hy => hy.2)
    · have h1 : ContMDiffOn 𝓘(ℝ, E'') 𝓘(ℝ, E'') n Θ.symm Θ.target :=
        contMDiffOn_iff_contDiffOn.mpr hΘs
      have h2 := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E'')) (n := n) (x := f x))
      exact h2.comp (h1.mono (by
        simp only [ψ, OpenPartialHomeomorph.trans_target]; exact inter_subset_left)) (by
        simp only [ψ, OpenPartialHomeomorph.trans_target]; exact fun y hy => hy.2)
  have key : IsImmersionAtOfComplement q 𝓘(ℝ, E) 𝓘(ℝ, E'') n f x := by
    refine IsImmersionAtOfComplement.mk_of_continuousAt hfx.continuousAt L φ ψ hxφ hfxψ hφ hψ ?_
    intro u hu
    have hu' : u ∈ φ.target := by simpa using hu
    have huV : u ∈ V := by
      have : φ₀.symm u ∈ s' := by
        have := φ.map_target hu'
        simp only [φ, OpenPartialHomeomorph.restr_source, hs'.interior_eq] at this
        exact this.2
      have hut : u ∈ φ₀.target := by
        simp only [φ, OpenPartialHomeomorph.restr_target] at hu'
        exact hu'.1
      simpa [φ₀.right_inv hut] using this.2
    have := (hV u huV).2
    simpa [φ, ψ, g] using this
  -- transfer to the prescribed complement, which has the same dimension as `q`
  have hdim : Module.finrank ℝ q = Module.finrank ℝ F := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hq
    have h2 : Module.finrank ℝ (LinearMap.range (fderiv ℝ g a : E →ₗ[ℝ] E'')) =
        Module.finrank ℝ E := LinearMap.finrank_range_of_inj hginj
    omega
  exact key.trans_F (ContinuousLinearEquiv.ofFinrankEq hdim)

omit [FiniteDimensional ℝ E] in
/-- If some differential of a map between manifolds modelled on `E` and `E''` is injective, then
`dim E ≤ dim E''`. -/
lemma finrank_le_of_injective_mfderiv {f : M → N} {x : M}
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x)) :
    Module.finrank ℝ E ≤ Module.finrank ℝ E'' := by
  let A : E →L[ℝ] E'' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x
  have hA : Injective A := hinj
  exact LinearMap.finrank_le_finrank_of_injective (f := (A : E →ₗ[ℝ] E'')) hA

/-- **Immersion criterion.** A map between finite-dimensional real manifolds without boundary
which is `C^n` (`n ≠ 0`) near `x` and whose differential at `x` is injective is an immersion at
`x` in the sense of Mathlib (it is a linear inclusion in suitable charts). -/
theorem isImmersionAt_of_injective_mfderiv {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [IsManifold 𝓘(ℝ, E'') n N] (hn : n ≠ 0) {f : M → N} {x : M} {s : Set M} (hs : s ∈ 𝓝 x)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E'') n f s)
    (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x)) :
    IsImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, E'') n f x := by
  have hle : Module.finrank ℝ E ≤ Module.finrank ℝ E'' :=
    finrank_le_of_injective_mfderiv hinj
  exact (isImmersionAtOfComplement_of_injective_mfderiv hn
    (Fin (Module.finrank ℝ E'' - Module.finrank ℝ E) → ℝ)
    (by simp; exact Nat.add_sub_of_le hle) hs hf hinj).isImmersionAt

/-- **Immersion criterion, global form.** A `C^n` map (`n ≠ 0`) between finite-dimensional real
manifolds without boundary all of whose differentials are injective is an immersion in the sense
of Mathlib. -/
theorem isImmersion_of_injective_mfderiv {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [IsManifold 𝓘(ℝ, E'') n N] (hn : n ≠ 0) {f : M → N}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E'') n f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x)) :
    IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E'') n f := by
  suffices h : IsImmersionOfComplement
      (Fin (Module.finrank ℝ E'' - Module.finrank ℝ E) → ℝ)
      𝓘(ℝ, E) 𝓘(ℝ, E'') n f from h.isImmersion
  intro x
  have hle : Module.finrank ℝ E ≤ Module.finrank ℝ E'' :=
    finrank_le_of_injective_mfderiv (hinj x)
  exact isImmersionAtOfComplement_of_injective_mfderiv hn _ (by simp; exact Nat.add_sub_of_le hle)
      Filter.univ_mem
    hf.contMDiffOn (hinj x)

/-- **Embedding criterion.** An injective `C^n` map (`n ≠ 0`) with injective differentials from
a compact finite-dimensional manifold without boundary into a Hausdorff one is a smooth
embedding in the sense of Mathlib. -/
theorem isSmoothEmbedding_of_injective_mfderiv {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [IsManifold 𝓘(ℝ, E'') n N] [CompactSpace M] [T2Space N] (hn : n ≠ 0) {f : M → N}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E'') n f) (hf' : Injective f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x)) :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E'') n f :=
  ⟨isImmersion_of_injective_mfderiv hn hf hinj,
    (hf.continuous.isClosedEmbedding hf').isEmbedding⟩

/-- On finite-dimensional real manifolds without boundary, a map that is `C^n` (`n ≠ 0`) is an
immersion in the sense of Mathlib if and only if all its differentials are injective. -/
theorem isImmersion_iff_injective_mfderiv {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [IsManifold 𝓘(ℝ, E'') n N] (hn : n ≠ 0) {f : M → N} :
    IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E'') n f ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E'') n f ∧ ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x) :=
  ⟨fun h => ⟨h.contMDiff, h.injective_mfderiv hn⟩,
    fun h => isImmersion_of_injective_mfderiv hn h.1 h.2⟩

/-- **Smooth embeddings of compact manifolds.** For a compact finite-dimensional real manifold
without boundary `M` and a Hausdorff one `N`, a map `f : M → N` is a `C^n` smooth embedding in
the sense of Mathlib (`n ≠ 0`) if and only if it is `C^n`, injective, and all its differentials
are injective. -/
theorem isSmoothEmbedding_iff_injective_mfderiv {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [IsManifold 𝓘(ℝ, E'') n N] [CompactSpace M] [T2Space N] (hn : n ≠ 0) {f : M → N} :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E'') n f ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E'') n f ∧ Injective f ∧
        ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x) :=
  ⟨fun h => ⟨h.contMDiff, h.isEmbedding.injective, h.isImmersion.injective_mfderiv hn⟩,
    fun h => isSmoothEmbedding_of_injective_mfderiv hn h.1 h.2.1 h.2.2⟩

end Manifold


end

section

/-!
# Periodic curves and maps of the circle

A `2π`-periodic curve `γ : ℝ → N` in a manifold descends to a map `Circle → N` along
`Circle.exp : t ↦ exp (i t)`. This file shows that the descent is as smooth as `γ`, relates the
differentials of the two maps, and concludes that a smooth periodic curve with nowhere vanishing
differential that is injective modulo `2π` is the same thing as a smooth embedding of the circle
in the sense of Mathlib.

## Main definitions and results

* `Manifold.circleDescent γ`: the map `z ↦ γ (arg z)` of the circle.
* `Manifold.contMDiff_circleDescent`: the descent of a `C^n` periodic curve is `C^n`.
* `Manifold.isSmoothEmbedding_circleDescent`: the descent of a regular periodic curve which is
  injective modulo `2π` is a smooth embedding of the circle.
* `Manifold.IsSmoothEmbedding.comp_circleExp`: conversely, a smooth embedding `e` of the circle
  gives the regular periodic curve `e ∘ Circle.exp`, injective modulo `2π`.
-/

open Set Function
open scoped Topology ContDiff Manifold Real

namespace Manifold

/-- The inclusion of the unit circle into the complex plane is smooth. -/
lemma contMDiff_circle_coe {n : ℕ∞ω} :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) n (fun z : Circle => (z : ℂ)) :=
  haveI := finrank_real_complex_fact'
  contMDiff_coe_sphere (E := ℂ)

/-- The argument is a smooth real function on the slit plane. -/
lemma contDiffAt_arg {n : ℕ∞ω} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ n Complex.arg w := by
  have h1 : ContDiffAt ℝ n Complex.log w := (Complex.contDiffAt_log hw).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ n (fun z : ℂ => (Complex.log z).im) w :=
    Complex.imCLM.contDiff.contDiffAt.comp w h1
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (Complex.log_im z).symm)

/-- Two real numbers with the same image on the circle have the same image under a
`2π`-periodic map. -/
lemma eq_of_circleExp_eq {N : Type*} {γ : ℝ → N} (hγ : Periodic γ (2 * π)) {s t : ℝ}
    (h : Circle.exp s = Circle.exp t) : γ s = γ t := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.mp h
  exact hγ.int_mul m t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The descent of a curve `γ : ℝ → N` to the unit circle: the point `z` of the circle is sent to
`γ (arg z)`. For a `2π`-periodic curve this is the map induced on `ℝ / 2πℤ`, identified with the
circle by `t ↦ exp (i t)`. -/
noncomputable def circleDescent {N : Type*} (γ : ℝ → N) (z : Circle) : N := γ (Complex.arg z)

/-- The descent of a periodic curve, composed with `t ↦ exp (i t)`, is the curve. -/
lemma circleDescent_exp {N : Type*} {γ : ℝ → N} (hγ : Periodic γ (2 * π)) (t : ℝ) :
    circleDescent γ (Circle.exp t) = γ t :=
  eq_of_circleExp_eq hγ (Circle.exp_arg _)

/-- The descent of `e ∘ exp` is `e`. -/
lemma circleDescent_comp_exp {N : Type*} (e : Circle → N) :
    circleDescent (e ∘ Circle.exp) = e := by
  funext z
  simp [circleDescent, Circle.exp_arg]

/-- The range of the descent of a periodic curve is the range of the curve. -/
lemma range_circleDescent {N : Type*} {γ : ℝ → N} (hγ : Periodic γ (2 * π)) :
    range (circleDescent γ) = range γ := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨Circle.exp t, circleDescent_exp hγ t⟩

/-- A smooth local section of `t ↦ exp (i t)` near `z₀`, defined on the whole circle: it is a
section everywhere and smooth near `z₀`. -/
noncomputable def circleSection (z₀ : Circle) (z : Circle) : ℝ :=
  Complex.arg ((z : ℂ) * (z₀ : ℂ)⁻¹) + Complex.arg z₀

lemma circleExp_circleSection (z₀ z : Circle) : Circle.exp (circleSection z₀ z) = z := by
  have h : ((z : ℂ) * (z₀ : ℂ)⁻¹) = ((z / z₀ : Circle) : ℂ) := by simp [div_eq_mul_inv]
  rw [circleSection, Circle.exp_add, h, Circle.exp_arg, Circle.exp_arg]
  simp

lemma contMDiffAt_circleSection {n : ℕ∞ω} (z₀ : Circle) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) n (circleSection z₀) z₀ := by
  have h1 : ContDiffAt ℝ n (fun w : ℂ => Complex.arg (w * (z₀ : ℂ)⁻¹) + Complex.arg z₀)
      (z₀ : ℂ) := by
    have hmem : (z₀ : ℂ) * (z₀ : ℂ)⁻¹ ∈ Complex.slitPlane := by
      rw [mul_inv_cancel₀ z₀.coe_ne_zero]; exact Complex.one_mem_slitPlane
    have h2 : ContDiffAt ℝ n (fun w : ℂ => w * (z₀ : ℂ)⁻¹) (z₀ : ℂ) :=
      (contDiff_id.mul contDiff_const).contDiffAt
    exact ((contDiffAt_arg hmem).comp (z₀ : ℂ) h2).add contDiffAt_const
  exact h1.contMDiffAt.comp z₀ (contMDiff_circle_coe z₀)

/-- The descent of a periodic curve is the curve composed with any of the local sections. -/
lemma circleDescent_eq_comp_circleSection {N : Type*} {γ : ℝ → N} (hγ : Periodic γ (2 * π))
    (z₀ : Circle) : circleDescent γ = γ ∘ circleSection z₀ := by
  funext z
  exact eq_of_circleExp_eq hγ ((Circle.exp_arg z).trans (circleExp_circleSection z₀ z).symm)

/-- The descent to the circle of a `C^n` periodic curve is `C^n`. -/
theorem contMDiff_circleDescent {n : ℕ∞ω} {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) J n γ)
    (hper : Periodic γ (2 * π)) : ContMDiff (𝓡 1) J n (circleDescent γ) := by
  intro z₀
  rw [circleDescent_eq_comp_circleSection hper z₀]
  exact (hγ _).comp z₀ (contMDiffAt_circleSection z₀)


/-- A non-zero continuous linear map out of a one-dimensional space is injective. -/
lemma injective_of_ne_zero_of_finrank_eq_one {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (hV : Module.finrank ℝ V = 1)
    {A : V →L[ℝ] W} (hA : A ≠ 0) : Injective A := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hV
  have hAv : A v ≠ 0 := by
    intro h0
    apply hA
    ext w
    obtain ⟨c, rfl⟩ := hspan w
    simp [h0]
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨c, rfl⟩ := hspan w
  rw [map_smul, smul_eq_zero] at hw
  rcases hw with hc | hw
  · simp [hc]
  · exact absurd hw hAv

/-- The differential of `t ↦ exp (i t)`, as a map from the line to the circle, vanishes
nowhere. -/
lemma mfderiv_circleExp_ne_zero (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t ≠ 0 := by
  intro h0
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp t) :=
    (contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) t =
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := mfderiv_comp t hc he
  rw [h0, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at h1
  have h2 : HasDerivAt ((fun z : Circle => (z : ℂ)) ∘ Circle.exp)
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    have : ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) =
        fun s : ℝ => Complex.exp (s * Complex.I) := by
      funext s; simp [Circle.coe_exp]
    rw [this]
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact (Complex.hasDerivAt_exp _).comp t h3
  have h4 := h2.hasFDerivAt.fderiv
  rw [h1] at h4
  have h5 := congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) h4
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h5
  exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero h5.symm

/-- The chain rule for a differentiable map on the circle composed with `t ↦ exp (i t)`, with
the tangent spaces written as the model vector spaces. -/
lemma mfderiv_comp_circleExp {e : Circle → N} {t : ℝ}
    (he : MDifferentiableAt (𝓡 1) J e (Circle.exp t)) :
    ∃ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] E) (B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      A = mfderiv (𝓡 1) J e (Circle.exp t) ∧ B = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t ∧
        mfderiv 𝓘(ℝ, ℝ) J (e ∘ Circle.exp) t = A.comp B := by
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  exact ⟨_, _, rfl, rfl, mfderiv_comp t he hexp⟩

/-- If a curve `γ` is the composition of a differentiable map `e` on the circle with
`t ↦ exp (i t)`, and the differential of `γ` at `t` is non-zero, then the differential of `e` at
`exp (i t)` is injective. -/
lemma injective_mfderiv_of_comp_circleExp {e : Circle → N} {t : ℝ}
    (he : MDifferentiableAt (𝓡 1) J e (Circle.exp t))
    (h : mfderiv 𝓘(ℝ, ℝ) J (e ∘ Circle.exp) t ≠ 0) :
    Injective (mfderiv (𝓡 1) J e (Circle.exp t)) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := mfderiv_comp_circleExp he
  rw [← hA]
  refine injective_of_ne_zero_of_finrank_eq_one (V := EuclideanSpace ℝ (Fin 1)) (A := A)
    (by simp) ?_
  intro h0
  apply h
  rw [hAB, h0]
  exact ContinuousLinearMap.zero_comp B

/-- If the differential of a differentiable map `e` on the circle is injective at `exp (i t)`,
then the differential of the curve `e ∘ exp (i ·)` at `t` is non-zero. -/
lemma mfderiv_comp_circleExp_ne_zero {e : Circle → N} {t : ℝ}
    (he : MDifferentiableAt (𝓡 1) J e (Circle.exp t))
    (h : Injective (mfderiv (𝓡 1) J e (Circle.exp t))) :
    mfderiv 𝓘(ℝ, ℝ) J (e ∘ Circle.exp) t ≠ 0 := by
  obtain ⟨A, B, hA, hB, hAB⟩ := mfderiv_comp_circleExp he
  rw [← hA] at h
  intro h0
  apply mfderiv_circleExp_ne_zero t
  rw [hAB] at h0
  rw [← hB]
  refine ContinuousLinearMap.ext fun v => ?_
  apply h
  have h1 : A (B v) = 0 := congrArg (fun C : ℝ →L[ℝ] E => C v) h0
  exact h1.trans (map_zero A).symm


section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]

/-- The descent of a periodic curve that is injective modulo `2π` is injective. -/
lemma injective_circleDescent {N : Type*} {γ : ℝ → N}
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π)) : Injective (circleDescent γ) := by
  intro z w h
  obtain ⟨k, hk⟩ := hinj _ _ h
  rw [← Circle.exp_arg z, ← Circle.exp_arg w]
  exact Circle.exp_eq_exp.mpr ⟨k, by linarith⟩

/-- **Closed curves as embedded circles.** Let `γ : ℝ → N` be a `C^n` curve (`n ≠ 0`) in a
finite-dimensional Hausdorff manifold without boundary which is `2π`-periodic, has nowhere
vanishing differential, and takes equal values only at parameters that differ by a multiple of
`2π`. Then its descent to the unit circle is a smooth embedding in the sense of Mathlib. -/
theorem isSmoothEmbedding_circleDescent {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n N] [T2Space N]
    (hn : n ≠ 0) {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n γ)
    (hper : Periodic γ (2 * π)) (hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π)) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) n (circleDescent γ) := by
  have : IsManifold (𝓡 1) n Circle := IsManifold.of_le (n := ω) le_top
  have hsm : ContMDiff (𝓡 1) 𝓘(ℝ, E) n (circleDescent γ) := contMDiff_circleDescent hγ hper
  refine isSmoothEmbedding_of_injective_mfderiv hn hsm (injective_circleDescent hinj) fun z => ?_
  have hcomp : circleDescent γ ∘ Circle.exp = γ := funext (circleDescent_exp hper)
  have h1 := injective_mfderiv_of_comp_circleExp (e := circleDescent γ) (t := Complex.arg z)
    (hsm.mdifferentiableAt hn) (by rw [hcomp]; exact hd _)
  rwa [Circle.exp_arg] at h1

omit [FiniteDimensional ℝ E] in
/-- **Embedded circles as closed curves.** If `e` is a `C^n` smooth embedding (`n ≠ 0`) of the
unit circle in a finite-dimensional manifold without boundary, then the curve
`t ↦ e (exp (i t))` is `C^n`, `2π`-periodic, has nowhere vanishing differential, and takes
equal values only at parameters that differ by a multiple of `2π`. -/
theorem IsSmoothEmbedding.comp_circleExp {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n N] (hn : n ≠ 0)
    {e : Circle → N} (he : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) n e) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n (e ∘ Circle.exp) ∧ Periodic (e ∘ Circle.exp) (2 * π) ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ Circle.exp) t ≠ 0) ∧
        ∀ s t, (e ∘ Circle.exp) s = (e ∘ Circle.exp) t → ∃ k : ℤ, s - t = k * (2 * π) := by
  have : IsManifold (𝓡 1) n Circle := IsManifold.of_le (n := ω) le_top
  refine ⟨he.contMDiff.comp contMDiff_circleExp, Circle.periodic_exp.comp e, fun t => ?_,
    fun s t h => ?_⟩
  · exact mfderiv_comp_circleExp_ne_zero (he.contMDiff.mdifferentiableAt hn)
      (he.isImmersion.injective_mfderiv hn _)
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (he.isEmbedding.injective h)
    exact ⟨m, by linarith⟩

end Embedding

end Manifold


end
