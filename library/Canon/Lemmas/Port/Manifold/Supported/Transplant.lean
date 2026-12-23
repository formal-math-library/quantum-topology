import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphisms of a model space carried along a partial chart

A diffeomorphism of a normed space that is the identity outside a compact part of the domain of a
partial diffeomorphism into a manifold is carried by it to a diffeomorphism of the manifold that
is the identity outside the image of that part.

## Main results

* `Port.exists_diffeomorph_transplant`, `Port.exists_diffeomorph_transplant_family`
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Port

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

open Classical in
/-- A self-map of the domain of a partial homeomorphism, carried along it and extended by the
identity. -/
def transplant (e : OpenPartialHomeomorph V M) (f : V → V) (y : M) : M :=
  if y ∈ e.target then e (f (e.symm y)) else y

variable {e : OpenPartialHomeomorph V M} {f g : V → V} {C : Set V}

omit [NormedSpace ℝ V] [T2Space M] in
/-- The carried map on the image of the domain. -/
theorem transplant_apply {p : V} (hp : p ∈ e.source) : transplant e f (e p) = e (f p) := by
  rw [transplant, if_pos (e.map_source hp), e.left_inv hp]

omit [NormedSpace ℝ V] [T2Space M] in
/-- A map fixed outside a part of the domain is carried to one fixed outside its image. -/
theorem transplant_of_notMem (hC : ∀ p ∉ C, f p = p) {y : M} (hy : y ∉ e '' C) :
    transplant e f y = y := by
  rw [transplant]
  split_ifs with h
  · rw [hC _ fun hc => hy ⟨_, hc, e.right_inv h⟩, e.right_inv h]
  · rfl

omit [NormedSpace ℝ V] [T2Space M] in
/-- A map fixed outside a part of the domain, with a left inverse of that kind, keeps the
domain. -/
theorem apply_mem_source (hCs : C ⊆ e.source) (hg : ∀ p ∉ C, g p = p) (hgf : ∀ p, g (f p) = p)
    {p : V} (hp : p ∈ e.source) : f p ∈ e.source := by
  by_contra h
  have e1 : g (f p) = f p := hg _ fun hc => h (hCs hc)
  rw [hgf] at e1
  exact h (e1 ▸ hp)

omit [NormedSpace ℝ V] [T2Space M] in
/-- Carried maps compose. -/
theorem transplant_transplant (hCs : C ⊆ e.source) (hg : ∀ p ∉ C, g p = p)
    (hgf : ∀ p, g (f p) = p) (y : M) : transplant e g (transplant e f y) = y := by
  by_cases h : y ∈ e.target
  · conv_lhs => rw [← e.right_inv h]
    rw [transplant_apply (e.map_target h),
      transplant_apply (apply_mem_source hCs hg hgf (e.map_target h)), hgf, e.right_inv h]
  · simp [transplant, h]

/-- A smooth map fixed outside a compact part of the domain is carried to a smooth map. -/
theorem contMDiff_transplant (he : ContMDiffOn 𝓘(ℝ, V) I ∞ e e.source)
    (he' : ContMDiffOn I 𝓘(ℝ, V) ∞ e.symm e.target) (hf : ContDiff ℝ ∞ f) (hC : IsCompact C)
    (hCs : C ⊆ e.source) (hfC : ∀ p ∉ C, f p = p) (hfs : MapsTo f e.source e.source) :
    ContMDiff I I ∞ (transplant e f) := by
  intro y
  by_cases hy : y ∈ e.target
  · refine (((he.contMDiffAt (e.open_source.mem_nhds (hfs (e.map_target hy)))).comp y
      (hf.contMDiff.contMDiffAt.comp y
        (he'.contMDiffAt (e.open_target.mem_nhds hy))))).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    simp [transplant, hz]
  · have hcl : IsClosed (e '' C) := (hC.image_of_continuousOn (e.continuousOn.mono hCs)).isClosed
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds fun h => hy (by
      obtain ⟨p, hp, rfl⟩ := h
      exact e.map_source (hCs hp))] with z hz
    exact transplant_of_notMem hfC hz

/-- A diffeomorphism of the space fixed outside a compact part of the domain of a partial
diffeomorphism is carried to a diffeomorphism of the manifold fixed outside its image. -/
theorem exists_diffeomorph_transplant (he : ContMDiffOn 𝓘(ℝ, V) I ∞ e e.source)
    (he' : ContMDiffOn I 𝓘(ℝ, V) ∞ e.symm e.target) (g : V ≃ₘ[ℝ] V) (hC : IsCompact C)
    (hCs : C ⊆ e.source) (hgC : ∀ p ∉ C, g p = p) :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ M,
      (∀ p ∈ e.source, Φ (e p) = e (g p)) ∧ ∀ y ∉ e '' C, Φ y = y := by
  have hgC' : ∀ p ∉ C, g.symm p = p := fun p hp => by
    conv_lhs => rw [← hgC p hp]
    exact g.symm_apply_apply p
  exact ⟨⟨⟨transplant e g, transplant e g.symm,
      transplant_transplant hCs hgC' g.symm_apply_apply,
      transplant_transplant hCs hgC g.apply_symm_apply⟩,
    contMDiff_transplant he he' g.contDiff hC hCs hgC
      fun _ hp => apply_mem_source hCs hgC' g.symm_apply_apply hp,
    contMDiff_transplant he he' g.symm.contDiff hC hCs hgC'
      fun _ hp => apply_mem_source hCs hgC g.apply_symm_apply hp⟩,
    fun _ hp => transplant_apply hp, fun _ hy => transplant_of_notMem hgC hy⟩

end Port

end
