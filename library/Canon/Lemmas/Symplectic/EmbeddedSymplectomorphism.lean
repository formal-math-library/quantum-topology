/-
Exact symplectomorphisms of an embedded exact symplectic manifold.
-/
import Canon.Lemmas.Symplectic.EmbeddedIsotopy

/-!
# Exact symplectomorphisms of an embedded symplectic manifold

A symplectic manifold with a primitive of its form that is embedded in a Hermitian vector space, so
that both forms are restrictions from the space, has the same exact symplectomorphisms as its image.
By `EmbeddedKahler.exists_isSmoothEmbedding_symplecticForm` every exact symplectic manifold has such
an embedding.

## Main result

* `EmbeddedKahler.isExactSymplectomorphism_range_iff`
-/

open Filter Function Manifold Set Topology
open scoped ContDiff

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E₀ H₀} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H₀ M] {ι : M → E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness on the image of an embedding is smoothness on the manifold. -/
private theorem contDiffOn_range_iff (hι : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ ι) {f : E → F} {u : M → F}
    (h : ∀ x, f (ι x) = u x) : ContDiffOn ℝ ∞ f (range ι) ↔ ContMDiff I 𝓘(ℝ, F) ∞ u := by
  obtain rfl : f ∘ ι = u := funext h
  refine ⟨fun hf => contMDiffOn_univ.1 (hf.contMDiffOn.comp hι.contMDiff.contMDiffOn fun x _ =>
    mem_range_self x), ?_⟩
  rintro h _ ⟨x, rfl⟩
  obtain ⟨U, hU, r, hr, hre⟩ := hι.exists_localLeftInverse x
  have h1 : ContDiffAt ℝ ∞ (fun y => f (ι (r y))) (ι x) :=
    contMDiffAt_iff_contDiffAt.1 (h.contMDiffAt.comp (ι x) (hr.contMDiffAt hU))
  refine h1.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_range_self x)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU]
  rintro _ ⟨y, rfl⟩ hy
  exact congrArg f (congrArg ι (hre y hy).symm)

/-- A map to a manifold is smooth if its composition with an embedding is. -/
private theorem contMDiff_of_comp (hι : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ ι) {φ : M → M}
    (h : ContMDiff I 𝓘(ℝ, E) ∞ (ι ∘ φ)) : ContMDiff I I ∞ φ := by
  intro x
  obtain ⟨U, hU, r, hr, hre⟩ := hι.exists_localLeftInverse (φ x)
  refine ((hr.contMDiffAt hU).comp x h.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [h.continuous.continuousAt.preimage_mem_nhds hU] with y hy
  exact (hre (φ y) hy).symm

variable [IsManifold I ∞ M]

/-- **Exact symplectomorphisms of exact symplectic manifolds.**  Let the symplectic manifold
`(M, σ)` with the one-form `θ` be embedded by `ι` in a Hermitian space whose symplectic form
restricts to `σ` and whose Liouville form restricts to `θ`.  A map `φ` of `M` is an exact
symplectomorphism of the image exactly when it is a diffeomorphism with `φ^* σ = σ` such that
`φ^* θ - θ` is the differential of a function. -/
theorem isExactSymplectomorphism_range_iff (σ : SymplecticForm I M)
    {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hι : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ ι)
    (hY : IsSymplecticSubmanifold (range ι))
    (hσ : ∀ x v w, σ.toFun x ![v, w] =
      @symplecticForm E _ _ (mfderiv I 𝓘(ℝ, E) ι x v) (mfderiv I 𝓘(ℝ, E) ι x w))
    (hθ : ∀ x v, θ x ![v] = liouvilleForm (ι x) (mfderiv I 𝓘(ℝ, E) ι x v))
    {f : E → E} {φ : M → M} (hφ : ∀ x, f (ι x) = ι (φ x)) :
    IsExactSymplectomorphism (range ι) f ↔
      (∃ Φ : M ≃ₘ^∞⟮I, I⟯ M, ⇑Φ = φ) ∧
      (∀ x v w, σ.toFun (φ x) ![mfderiv I I φ x v, mfderiv I I φ x w] = σ.toFun x ![v, w]) ∧
      ∃ k : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ k ∧
        ∀ x v, θ (φ x) ![mfderiv I I φ x v] - θ x ![v] = mfderiv I 𝓘(ℝ, ℝ) k x v := by
  have hιd (x) : MDifferentiableAt I 𝓘(ℝ, E) ι x := (hι.contMDiff x).mdifferentiableAt (by simp)
  have hf : ContDiffOn ℝ ∞ f (range ι) ↔ ContMDiff I I ∞ φ :=
    (contDiffOn_range_iff hι hφ).trans ⟨contMDiff_of_comp hι, hι.contMDiff.comp⟩
  have key (h : ContMDiff I I ∞ φ) (x : M) (v : TangentSpace I x) :
      mfderiv I 𝓘(ℝ, E) ι (φ x) (mfderiv I I φ x v) =
        fderivWithin ℝ f (range ι) (ι x) (mfderiv I 𝓘(ℝ, E) ι x v) := by
    rw [fderivWithin_range_mfderiv hι ((hf.2 h _ (mem_range_self x)).differentiableWithinAt
      (by simp)) v, show f ∘ ι = ι ∘ φ from funext hφ,
      mfderiv_comp x (hιd _) ((h x).mdifferentiableAt (by simp))]
    rfl
  constructor
  · intro h
    have hs := hf.1 h.contDiffOn
    have hbij : Bijective φ := by
      refine ⟨fun x y hxy => hι.isEmbedding.injective
        (h.bijOn.injOn (mem_range_self x) (mem_range_self y) ?_), fun y => ?_⟩
      · rw [hφ, hφ, hxy]
      · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h.bijOn.surjOn (mem_range_self y)
        exact ⟨x, hι.isEmbedding.injective ((hφ x).symm.trans hx)⟩
    obtain ⟨g, hg, hgs⟩ := h.exists_inverse
    obtain ⟨k, hk, hkd⟩ := h.exists_primitive
    have hgφ (x : M) : g (ι x) = ι ((Equiv.ofBijective φ hbij).symm x) := by
      obtain ⟨y, rfl⟩ := hbij.2 x
      rw [← hφ, hg.1 (mem_range_self y)]
      exact congrArg ι ((Equiv.ofBijective φ hbij).symm_apply_apply y).symm
    refine ⟨⟨⟨.ofBijective φ hbij, hs, contMDiff_of_comp hι ((contDiffOn_range_iff hι hgφ).1 hgs)⟩,
      rfl⟩, fun x v w => ?_, k ∘ ι, (contDiffOn_range_iff hι fun _ => rfl).1 hk, fun x v => ?_⟩
    · rw [hσ, hσ, key hs, key hs]
      exact h.symplecticForm_map _ (mem_range_self x) _ ((mem_tangent_range_iff_mfderiv hι).2
        ⟨v, rfl⟩) _ ((mem_tangent_range_iff_mfderiv hι).2 ⟨w, rfl⟩)
    · rw [hθ, hθ, key hs, ← hφ, hkd _ (mem_range_self x) _
        ((mem_tangent_range_iff_mfderiv hι).2 ⟨v, rfl⟩)]
      exact fderivWithin_range_mfderiv hι
        ((hk _ (mem_range_self x)).differentiableWithinAt (by simp)) v
  · rintro ⟨⟨Φ, rfl⟩, hω, k, hk, hkd⟩
    have hs := Φ.contMDiff
    have hg (u : M → E) (x : M) : extend ι u 0 (ι x) = u x :=
      hι.isEmbedding.injective.extend_apply _ _ _
    have hk' (x : M) : extend ι k 0 (ι x) = k x := hι.isEmbedding.injective.extend_apply _ _ _
    have hks := (contDiffOn_range_iff hι hk').2 hk
    refine ⟨hY, hf.2 hs, ⟨extend ι (ι ∘ Φ.symm) 0, ⟨?_, ?_⟩,
      (contDiffOn_range_iff hι (hg _)).2 (hι.contMDiff.comp Φ.symm.contMDiff)⟩, ?_,
      ⟨extend ι k 0, hks, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rintro _ ⟨x, rfl⟩
      rw [hφ, hg, comp_apply, Φ.symm_apply_apply]
    · rintro _ ⟨x, rfl⟩
      rw [hg, comp_apply, hφ, Φ.apply_symm_apply]
    · rintro _ ⟨x, rfl⟩ _ hv _ hw
      obtain ⟨v, rfl⟩ := (mem_tangent_range_iff_mfderiv hι).1 hv
      obtain ⟨w, rfl⟩ := (mem_tangent_range_iff_mfderiv hι).1 hw
      rw [← key hs, ← key hs, ← hσ, ← hσ, hω]
    · rintro _ ⟨x, rfl⟩ _ hv
      obtain ⟨v, rfl⟩ := (mem_tangent_range_iff_mfderiv hι).1 hv
      rw [← key hs, hφ, ← hθ, ← hθ, hkd, fderivWithin_range_mfderiv hι
        ((hks _ (mem_range_self x)).differentiableWithinAt (by simp)) v,
        show extend ι k 0 ∘ ι = k from funext hk']
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (hφ x).symm⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      rw [hφ, hφ] at hxy
      rw [Φ.injective (hι.isEmbedding.injective hxy)]
    · rintro _ ⟨y, rfl⟩
      exact ⟨_, mem_range_self (Φ.symm y), by rw [hφ, Φ.apply_symm_apply]⟩

end EmbeddedKahler
