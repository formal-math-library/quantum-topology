import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Descent of a manifold structure along a surjective local homeomorphism

If any two points of a manifold with the same image under a surjective local homeomorphism `f`
are related by a smooth local lift of `f`, then the target of `f` has a manifold structure for
which `f` is a local diffeomorphism. Gluing manifolds along open pieces is the case where the
source is the disjoint union of the pieces.
-/

open scoped Manifold Topology ContDiff
open Function Set Topology

namespace Canon

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {M X : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace X]

/-- Local smooth lifts: two points with the same image under `f` are connected by a map that is
`C^n` at the first one and commutes with `f` near it. -/
def HasSmoothLifts (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (f : M → X) : Prop :=
  ∀ u v : M, f u = f v → ∃ g : M → M, ContMDiffAt I I n g u ∧ g u = v ∧ f ∘ g =ᶠ[𝓝 u] f

variable {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} {f : M → X}

omit [TopologicalSpace X] in
/-- An injective map has smooth lifts. -/
theorem _root_.Function.Injective.hasSmoothLifts (hf : Injective f) : HasSmoothLifts I n f :=
  fun _ _ huv ↦ ⟨id, contMDiffAt_id, hf huv, .rfl⟩

omit [TopologicalSpace X] in
/-- Smooth lifts for two pieces and the transitions from the second to the first give smooth
lifts for their disjoint union. -/
theorem HasSmoothLifts.sumElim {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    {f' : M' → X} (h : HasSmoothLifts I n f) (h' : HasSmoothLifts I n f')
    (hg : ∀ b a, f' b = f a →
      ∃ g : M' → M, IsLocalDiffeomorphAt I I n g b ∧ g b = a ∧ f ∘ g =ᶠ[𝓝 b] f') :
    HasSmoothLifts I n (Sum.elim f f') := by
  have inl : ∀ (g : M → M ⊕ M') (a : M), ContMDiffAt I I n g a →
      Sum.elim f f' ∘ g =ᶠ[𝓝 a] f → ∃ g' : M ⊕ M' → M ⊕ M',
        ContMDiffAt I I n g' (Sum.inl a) ∧ g' (Sum.inl a) = g a ∧
        Sum.elim f f' ∘ g' =ᶠ[𝓝 (Sum.inl a)] Sum.elim f f' := fun g a hga hgf ↦ by
    refine ⟨Sum.elim g Sum.inr, (isLocalDiffeomorph_inl a).contMDiffAt_comp_iff_o.1 hga, rfl, ?_⟩
    rw [← IsOpenEmbedding.inl.map_nhds_eq a, Filter.EventuallyEq, Filter.eventually_map]
    exact hgf
  have inr : ∀ (g : M' → M ⊕ M') (b : M'), ContMDiffAt I I n g b →
      Sum.elim f f' ∘ g =ᶠ[𝓝 b] f' → ∃ g' : M ⊕ M' → M ⊕ M',
        ContMDiffAt I I n g' (Sum.inr b) ∧ g' (Sum.inr b) = g b ∧
        Sum.elim f f' ∘ g' =ᶠ[𝓝 (Sum.inr b)] Sum.elim f f' := fun g b hgb hgf ↦ by
    refine ⟨Sum.elim Sum.inl g, (isLocalDiffeomorph_inr b).contMDiffAt_comp_iff_o.1 hgb, rfl, ?_⟩
    rw [← IsOpenEmbedding.inr.map_nhds_eq b, Filter.EventuallyEq, Filter.eventually_map]
    exact hgf
  rintro (a | b) (a' | b') e
  · obtain ⟨g, hg₁, rfl, hg₂⟩ := h a a' e
    exact inl (Sum.inl ∘ g) a (ContMDiff.inl.contMDiffAt.comp a hg₁) hg₂
  · obtain ⟨g, hg₁, rfl, hg₂⟩ := hg b' a e.symm
    have h₁ : ContMDiffAt I I n hg₁.localInverse (g b') := hg₁.localInverse_contMDiffAt
    have h₂ : f' ∘ hg₁.localInverse =ᶠ[𝓝 (g b')] f := by
      filter_upwards [hg₁.localInverse_eventuallyEq_right, h₁.continuousAt.tendsto.eventually
        (by rwa [hg₁.localInverse_left_inv hg₁.localInverse_mem_target])] with z hz₁ hz₂
      exact hz₂.symm.trans (congrArg f hz₁)
    obtain ⟨g', hg'₁, hg'₂, hg'₃⟩ := inl (Sum.inr ∘ hg₁.localInverse) (g b')
      (ContMDiff.inr.contMDiffAt.comp _ h₁) h₂
    exact ⟨g', hg'₁, hg'₂.trans (congrArg Sum.inr
      (hg₁.localInverse_left_inv hg₁.localInverse_mem_target)), hg'₃⟩
  · obtain ⟨g, hg₁, rfl, hg₂⟩ := hg b a' e
    exact inr (Sum.inl ∘ g) b (ContMDiff.inl.contMDiffAt.comp b hg₁.contMDiffAt) hg₂
  · obtain ⟨g, hg₁, rfl, hg₂⟩ := h' b b' e
    exact inr (Sum.inr ∘ g) b (ContMDiff.inr.contMDiffAt.comp b hg₁) hg₂

namespace HasSmoothLifts

variable (h : HasSmoothLifts I n f) (hf : IsLocalHomeomorph f) (hs : Surjective f)
include h

/-- A local inverse of `f`, precomposed with `f`, is `C^n`. -/
theorem contMDiffAt_localInverseAt_comp {v w : M} (hw : f w ∈ (hf.localInverseAt v).source) :
    ContMDiffAt I I n (hf.localInverseAt v ∘ f) w := by
  obtain ⟨g, hg, hgw, hgf⟩ :=
    h w (hf.localInverseAt v (f w)) (hf.apply_localInverseAt_of_mem hw).symm
  refine hg.congr_of_eventuallyEq ?_
  have h₁ : ∀ᶠ z in 𝓝 w, g z ∈ (hf.localInverseAt v).target :=
    hg.continuousAt.preimage_mem_nhds <| (hf.localInverseAt v).open_target.mem_nhds <|
      hgw ▸ (hf.localInverseAt v).map_source hw
  have h₂ : ∀ᶠ z in 𝓝 w, f z ∈ (hf.localInverseAt v).source :=
    hf.continuous.continuousAt.preimage_mem_nhds ((hf.localInverseAt v).open_source.mem_nhds hw)
  filter_upwards [h₁, h₂, hgf] with z h₁ h₂ h₃
  exact hf.injOn_localInverseAt_target ((hf.localInverseAt v).map_source h₂) h₁
    ((hf.apply_localInverseAt_of_mem h₂).trans h₃.symm)

/-- The descended atlas is `C^n`. -/
theorem isManifold [IsManifold I n M] :
    letI := hf.chartedSpace (H := H) hs
    IsManifold I n X := by
  let _ := hf.chartedSpace (H := H) hs
  apply isManifold_of_contDiffOn
  rintro e e' ⟨q, rfl⟩ ⟨q', rfl⟩
  rw [← contMDiffOn_iff_contDiffOn]
  generalize hs.hasRightInverse.choose q = u
  generalize hs.hasRightInverse.choose q' = v
  refine I.contMDiff.comp_contMDiffOn
    (ContMDiffOn.comp (t := (((hf.localInverseAt u).trans (chartAt H u)).symm.trans
      ((hf.localInverseAt v).trans (chartAt H v))).source) ?_
      (I.contMDiffOn_symm.mono inter_subset_right) inter_subset_left)
  rintro z ⟨⟨hz₁, hz₂⟩, hz₃, hz₄⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
    hf.localInverseAt_symm]
  simp only [mfld_simps, hf.localInverseAt_symm] at hz₁ hz₃ hz₄
  exact (((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas v) hz₄).comp
    ((chartAt H u).symm z) (h.contMDiffAt_localInverseAt_comp hf hz₃)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas u) hz₁) :)

/-- For the descended structure, `f` is a local diffeomorphism. -/
theorem isLocalDiffeomorph [IsManifold I n M] :
    letI := hf.chartedSpace (H := H) hs
    IsLocalDiffeomorph I I n f := by
  let _ := hf.chartedSpace (H := H) hs
  have := h.isManifold hf hs
  have key : ∀ q : X, ∃ (v : M) (e : OpenPartialHomeomorph X H),
      e ∈ IsManifold.maximalAtlas I n X ∧ q ∈ e.source ∧
        e = (hf.localInverseAt v).trans (chartAt H v) :=
    fun q ↦ ⟨_, _, IsManifold.chart_mem_maximalAtlas q, mem_chart_source H q, rfl⟩
  have hsmooth : ContMDiff I I n f := fun w ↦ by
    obtain ⟨v, e, he, hq, hev⟩ := key (f w)
    obtain ⟨h₁, h₂⟩ : f w ∈ (hf.localInverseAt v).source ∧
        hf.localInverseAt v (f w) ∈ (chartAt H v).source := by
      simpa [hev] using hq
    have h₃ : ContMDiffAt I I n (e ∘ f) w := by
      have := (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas v) h₂).comp w
        (h.contMDiffAt_localInverseAt_comp hf h₁)
      simpa [hev, Function.comp_assoc] using this
    refine ((contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hq)).comp w
      h₃).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hq)]
      with z hz
    exact (e.left_inv hz).symm
  intro u
  refine ⟨{ toPartialEquiv := (hf.localInverseAt u).symm.toPartialEquiv
            open_source := (hf.localInverseAt u).open_target
            open_target := (hf.localInverseAt u).open_source
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, hf.self_mem_localInverseAt_target, ?_⟩
  · exact hsmooth.contMDiffOn.congr fun z _ ↦ congrFun (hf.localInverseAt_symm u) z
  · intro q hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨v, e, he, hqe, hev⟩ := key q
    have hq' : q ∈ (hf.localInverseAt u).source := hq
    obtain ⟨h₁, h₂⟩ : q ∈ (hf.localInverseAt v).source ∧
        hf.localInverseAt v q ∈ (chartAt H v).source := by
      simpa [hev] using hqe
    have h₃ : ContMDiffAt I I n (hf.localInverseAt v) q := by
      have h₄ : e q = chartAt H v (hf.localInverseAt v q) := by simp [hev]
      have h₅ := contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas v)
        ((chartAt H v).map_source h₂) (I := I) (n := n)
      rw [← h₄] at h₅
      refine (h₅.comp q (contMDiffAt_of_mem_maximalAtlas he hqe)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hqe] with y hy
      have : y ∈ (hf.localInverseAt v).source ∧
          hf.localInverseAt v y ∈ (chartAt H v).source := by simpa [hev] using hy
      simpa [hev] using ((chartAt H v).left_inv this.2).symm
    have h₆ : ContMDiffAt I I n (hf.localInverseAt u ∘ f) (hf.localInverseAt v q) :=
      h.contMDiffAt_localInverseAt_comp hf (by rwa [hf.apply_localInverseAt_of_mem h₁])
    refine (h₆.comp q h₃).congr_of_eventuallyEq ?_
    filter_upwards [(hf.localInverseAt v).open_source.mem_nhds h₁] with y hy
    exact congrArg (hf.localInverseAt u) (hf.apply_localInverseAt_of_mem hy).symm
  · exact fun z _ ↦ (congrFun (hf.localInverseAt_symm u) z).symm

end HasSmoothLifts

end Canon
