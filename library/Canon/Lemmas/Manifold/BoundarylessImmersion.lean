/-
The immersion criterion for manifolds without boundary over any models.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Immersions of manifolds without boundary

`Canon.Lemmas.Manifold.ImmersionCriterion` shows that a smooth map with injective differentials is
an immersion in the sense of Mathlib when the manifolds are modelled on vector spaces.  Here the
models are any models without boundary.

## Main results

* `Manifold.Boundaryless.isImmersion_of_injective_mfderiv`: a smooth map with injective
  differentials is an immersion.
* `Manifold.Boundaryless.isSmoothEmbedding_of_injective_mfderiv`: if it is also injective and the
  source is compact, it is a smooth embedding.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Manifold.Boundaryless

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- **Immersion criterion at a point.** -/
theorem isImmersionAtOfComplement_of_injective_mfderiv (hn : n ≠ 0) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ E') {f : M → N}
    (hf : ContMDiff I J n f) {x : M} (hinj : Injective (mfderiv I J f x)) :
    IsImmersionAtOfComplement F I J n f x := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  set e₀ := extChartAt I x with he₀
  set φ₀ := chartAt H x with hφ₀
  set ψ := chartAt H' (f x)
  set a := e₀ x
  set g := writtenInExtChartAt I J x f
  set D := e₀.target ∩ e₀.symm ⁻¹' (f ⁻¹' ψ.source)
  have hg : ContDiffOn ℝ n g D := by
    have h := (contMDiffOn_iff.1 (hf.contMDiffOn (s := univ))).2 x (f x)
    refine (h.congr fun y hy => rfl).mono fun y hy => ⟨hy.1, mem_univ _, ?_⟩
    show f (e₀.symm y) ∈ (extChartAt J (f x)).source
    rw [extChartAt_source]
    exact hy.2
  have hDo : IsOpen D := (continuousOn_extChartAt_symm (I := I) x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) (ψ.open_source.preimage hf.continuous)
  have haD : a ∈ D := ⟨mem_extChartAt_target x, by
    show f (e₀.symm (e₀ x)) ∈ ψ.source
    rw [e₀.left_inv (mem_extChartAt_source x)]
    exact mem_chart_source H' (f x)⟩
  have hginj : Injective (fderiv ℝ g a) := by
    have h := hinj
    rw [(hf.mdifferentiableAt hn).mfderiv, I.range_eq_univ, fderivWithin_univ] at h
    exact h
  obtain ⟨q, hq, L, Θ, V, hV, haV, -, hΘ, hΘs, hVeq⟩ :=
    exists_straightening (n := n) hn hDo haD hg hginj
  -- the charts of the normal form
  let s : Set M := e₀.source ∩ e₀ ⁻¹' V
  have hs : IsOpen s := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) hV
  let φ := φ₀.restr s
  let ψ' := ψ.trans (J.toHomeomorph.toOpenPartialHomeomorph.trans
    (Θ.trans J.toHomeomorph.symm.toOpenPartialHomeomorph))
  have hxφ : x ∈ φ.source := by
    simp only [φ, OpenPartialHomeomorph.restr_source, hs.interior_eq]
    exact ⟨mem_chart_source _ x, mem_extChartAt_source x, haV⟩
  have hga : g a = J (ψ (f x)) := by
    show J (ψ (f (e₀.symm (e₀ x)))) = J (ψ (f x))
    rw [e₀.left_inv (mem_extChartAt_source x)]
  have hsrc : ∀ y, y ∈ ψ'.source ↔ y ∈ ψ.source ∧ J (ψ y) ∈ Θ.source := fun y => by
    simp [ψ']
  have htgt : ∀ z, z ∈ ψ'.target ↔ J z ∈ Θ.target ∧ J.symm (Θ.symm (J z)) ∈ ψ.target := fun z => by
    simp [ψ']
  have hfx : f x ∈ ψ'.source := (hsrc _).2 ⟨mem_chart_source H' (f x), hga ▸ (hVeq a haV).1⟩
  have hJs : ContMDiff 𝓘(ℝ, E') J n J.symm := by
    rw [← contMDiffOn_univ, ← J.range_eq_univ]
    exact J.contMDiffOn_symm
  have hψ' : ψ' ∈ IsManifold.maximalAtlas J n N := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact hJs.comp_contMDiffOn ((contMDiffOn_iff_contDiffOn.2 hΘ).comp
        (J.contMDiff.comp_contMDiffOn ((contMDiffOn_chart (I := J) (x := f x)).mono
          fun y hy => ((hsrc y).1 hy).1)) fun y hy => ((hsrc y).1 hy).2)
    · exact (contMDiffOn_chart_symm (I := J) (x := f x)).comp (hJs.comp_contMDiffOn
        ((contMDiffOn_iff_contDiffOn.2 hΘs).comp J.contMDiff.contMDiffOn
          fun z hz => ((htgt z).1 hz).1)) fun z hz => ((htgt z).1 hz).2
  have key : IsImmersionAtOfComplement q I J n f x := by
    refine IsImmersionAtOfComplement.mk_of_continuousAt hf.continuous.continuousAt L φ ψ' hxφ hfx
      (restr_mem_maximalAtlas (contDiffGroupoid n I) (IsManifold.chart_mem_maximalAtlas x) hs)
      hψ' fun u hu => ?_
    rw [OpenPartialHomeomorph.extend_target] at hu
    have hut : I.symm u ∈ φ₀.target := by
      have := hu.1
      simp only [φ, OpenPartialHomeomorph.restr_target] at this
      exact this.1
    have huV : u ∈ V := by
      have h := φ.map_target hu.1
      simp only [φ, OpenPartialHomeomorph.restr_source, hs.interior_eq] at h
      have h' : e₀ (φ₀.symm (I.symm u)) ∈ V := h.2.2
      rwa [he₀, extChartAt_coe, Function.comp_apply, ← hφ₀, φ₀.right_inv hut,
        I.right_inv hu.2] at h'
    show J (J.symm (Θ (J (ψ (f (φ₀.symm (I.symm u))))))) = L (u, 0)
    rw [J.right_inv (by rw [J.range_eq_univ]; exact mem_univ _)]
    exact (hVeq u huV).2
  refine key.trans_F (ContinuousLinearEquiv.ofFinrankEq ?_)
  have h1 := Submodule.finrank_add_eq_of_isCompl hq
  rw [LinearMap.finrank_range_of_inj hginj] at h1
  omega

/-- **Immersion criterion.** A smooth map between manifolds without boundary whose differentials are
injective is an immersion. -/
theorem isImmersion_of_injective_mfderiv (hn : n ≠ 0) {f : M → N} (hf : ContMDiff I J n f)
    (hinj : ∀ x, Injective (mfderiv I J f x)) : IsImmersion I J n f := by
  suffices h : IsImmersionOfComplement
      (Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ) I J n f from h.isImmersion
  refine fun x => isImmersionAtOfComplement_of_injective_mfderiv hn _ ?_ hf (hinj x)
  let D : E →ₗ[ℝ] E' := (mfderiv I J f x).toLinearMap
  have h : Module.finrank ℝ E ≤ Module.finrank ℝ E' :=
    LinearMap.finrank_le_finrank_of_injective (f := D) (hinj x)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- **Embedding criterion.** An injective smooth map of a closed manifold whose differentials are
injective is a smooth embedding. -/
theorem isSmoothEmbedding_of_injective_mfderiv [CompactSpace M] [T2Space N] (hn : n ≠ 0) {f : M → N}
    (hf : ContMDiff I J n f) (hf' : Injective f) (hinj : ∀ x, Injective (mfderiv I J f x)) :
    IsSmoothEmbedding I J n f :=
  ⟨isImmersion_of_injective_mfderiv hn hf hinj, (hf.continuous.isClosedEmbedding hf').isEmbedding⟩

end Manifold.Boundaryless
