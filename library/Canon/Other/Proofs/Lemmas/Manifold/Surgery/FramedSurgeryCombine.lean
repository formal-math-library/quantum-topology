import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# Surgery done in two steps is surgery on the whole link

If surgery on one part of a framed link gives `N`, and surgery in `N` on the other part, carried
there by the gluing map, gives `N'`, then surgery on the whole link gives `N'`. Together with the
existence of a sublink surgery this makes surgeries on disjoint parts independent.

## Main results

* `Canon.IsFramedSurgeryGluing.combine`
* `Canon.IsFramedSurgery.sum_iff_of_gluing_self`
-/

noncomputable section

open Topology Set Filter
open scoped Manifold ContDiff

namespace Canon

variable {M N N' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] {o : ManifoldOrientation (𝓡 3) M}
  {o₁ : ManifoldOrientation (𝓡 3) N} {o₂ : ManifoldOrientation (𝓡 3) N'} [T2Space M] [T2Space N]
  {κ μ : Type*} {τ : κ → Circle × ℂ → M} {τ' : μ → Circle × ℂ → M}
  {σ : κ → Circle × ℂ → N} {ψ : M → N} {σ₂ : μ → Circle × ℂ → N'} {φ : N → N'}

/-- Surgery on a link followed by surgery on further components, carried over by the gluing map,
is surgery on the whole link. -/
theorem IsFramedSurgeryGluing.combine (hlink : IsFramedLinkTubes o (Sum.elim τ τ'))
    (h₁ : IsFramedSurgeryGluing o o₁ τ σ ψ)
    (h₂ : IsFramedSurgeryGluing o₁ o₂ (fun b => ψ ∘ τ' b) σ₂ φ) :
    IsFramedSurgeryGluing o o₂ (Sum.elim τ τ')
      (Sum.elim (fun a => φ ∘ σ a) σ₂) (φ ∘ ψ) := by
  set U : Set M := (⋃ a, coreCircle (τ a))ᶜ
  set V : Set M := (⋃ c, coreCircle (Sum.elim τ τ' c))ᶜ
  set W : Set N := (⋃ b, coreCircle (ψ ∘ τ' b))ᶜ
  have hτ' : ∀ b, range (τ' b) ⊆ U := fun b p hp hm => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hlink.disjoint (i := .inr b) (j := .inl a) Sum.inr_ne_inl) hp
      (coreCircle_subset_range _ ha)
  have hVU : V ⊆ U := compl_subset_compl.2 (iUnion_subset fun a =>
    subset_iUnion_of_subset (Sum.inl a) subset_rfl)
  have hVW : ∀ p ∈ V, ψ p ∈ W := fun p hp hm => by
    obtain ⟨b, z, hz⟩ := mem_iUnion.1 hm
    exact hp (mem_iUnion.2 ⟨.inr b, z,
      h₁.injOn (hτ' b (mem_range_self _)) (hVU hp) hz⟩)
  have hUV : ∀ p ∈ U, ψ p ∈ W → p ∈ V := fun p hp hw hm => by
    obtain ⟨a | b, z, hz⟩ := mem_iUnion.1 hm
    · exact hp (mem_iUnion.2 ⟨a, z, hz⟩)
    · exact hw (mem_iUnion.2 ⟨b, z, congrArg ψ hz⟩)
  have hσW : ∀ a q, σ a q ∈ W := fun a q hm => by
    obtain ⟨b, z, hz⟩ := mem_iUnion.1 hm
    by_cases hq : q.2 = 0
    · refine h₁.map_notMem_core (hτ' b (mem_range_self (z, 0))) a ⟨q.1, ?_⟩
      show σ a (q.1, 0) = ψ _
      rw [show (q.1, (0 : ℂ)) = q from Prod.ext rfl hq.symm]
      exact hz.symm
    · rw [h₁.newTube_eq a hq] at hz
      have e := h₁.injOn (hτ' b (mem_range_self _))
        (fun hm => by
          obtain ⟨a', ha'⟩ := mem_iUnion.1 hm
          exact h₁.notMem_core a a' (exchangeCircles_snd_ne_zero hq) ha') hz
      exact disjoint_left.1 (hlink.disjoint (i := .inr b) (j := .inl a) Sum.inr_ne_inl)
        ⟨_, e⟩ (mem_range_self _)
  have hloc : ∀ p ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ ψ) p := fun p hp =>
    (h₁.isLocalDiffeomorphAt (hVU hp)).comp _ _ (h₂.isLocalDiffeomorphAt (hVW p hp))
  have hnew : ∀ a, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (φ ∘ σ a) := fun a q =>
    (h₁.newTube_isLocalDiffeomorph a q).comp _ _ (h₂.isLocalDiffeomorphAt (hσW a q))
  refine
    { link := hlink
      newTube_isOpenEmbedding := ?_
      newTube_isLocalDiffeomorph := ?_
      newTube_disjoint := ?_
      contMDiffOn := fun p hp => (hloc p hp).contMDiffAt.contMDiffWithinAt
      injOn := fun p hp q hq e =>
        h₁.injOn (hVU hp) (hVU hq) (h₂.injOn (hVW p hp) (hVW q hq) e)
      image_compl := ?_
      orientation := fun p hp => ?_
      gluing := ?_ }
  · rintro (a | b)
    · exact IsLocalHomeomorph.isOpenEmbedding_of_injective (hnew a).isLocalHomeomorph fun p q e =>
        (h₁.newTube_isOpenEmbedding a).injective (h₂.injOn (hσW a p) (hσW a q) e)
    · exact h₂.newTube_isOpenEmbedding b
  · rintro (a | b)
    · exact hnew a
    · exact h₂.newTube_isLocalDiffeomorph b
  · have hab : ∀ a b, Disjoint (coreCircle (φ ∘ σ a)) (coreCircle (σ₂ b)) := fun a b => by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ hm
      exact h₂.map_notMem_core (hσW a (z, 0)) b hm
    rintro (a | b) (a' | b') hne
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact hne (congrArg _ (h₁.newTube_eq_core (h₂.injOn (hσW a' _) (hσW a _) hw)).1.symm)
    · exact hab a b'
    · exact (hab a' b).symm
    · exact h₂.newTube_disjoint fun e => hne (congrArg _ e)
  · ext w
    constructor
    · rintro ⟨p, hp, rfl⟩ hm
      obtain ⟨a | b, hc⟩ := mem_iUnion.1 hm
      · obtain ⟨z, hz⟩ := hc
        exact h₁.map_notMem_core (hVU hp) a ⟨z, h₂.injOn (hσW a _) (hVW p hp) hz⟩
      · exact h₂.map_notMem_core (hVW p hp) b hc
    · intro hw
      have hw₂ : w ∈ (⋃ b, coreCircle (σ₂ b))ᶜ := fun hm => by
        obtain ⟨b, hb⟩ := mem_iUnion.1 hm
        exact hw (mem_iUnion.2 ⟨.inr b, hb⟩)
      obtain ⟨y, hy, rfl⟩ := h₂.image_compl.ge hw₂
      have hy₁ : y ∈ (⋃ a, coreCircle (σ a))ᶜ := fun hm => by
        obtain ⟨a, z, hz⟩ := mem_iUnion.1 hm
        exact hw (mem_iUnion.2 ⟨.inl a, z, congrArg φ hz⟩)
      obtain ⟨p, hp, rfl⟩ := h₁.image_compl.ge hy₁
      exact ⟨p, hUV p hp hy, rfl⟩
  · have hp' : p ∈ V := fun hm => by obtain ⟨c, hc⟩ := mem_iUnion.1 hm; exact hp c hc
    exact (h₂.preservesOrientationAt (hVW p hp')).comp (h₁.preservesOrientationAt (hVU hp'))
      ((h₂.isLocalDiffeomorphAt (hVW p hp')).mdifferentiableAt (by simp))
      ((h₁.isLocalDiffeomorphAt (hVU hp')).mdifferentiableAt (by simp))
  · rintro (a | b) z x hx
    · exact congrArg φ (h₁.gluing a z x hx)
    · exact h₂.gluing b z x hx

/-- Components whose surgery gives the manifold back by a map which fixes the others may be
dropped. -/
theorem IsFramedSurgery.sum_iff_of_gluing_self {σ' : κ → Circle × ℂ → M} {g : M → M}
    (hlink : IsFramedLinkTubes o (Sum.elim τ τ')) (h₁ : IsFramedSurgeryGluing o o τ σ' g)
    (hfix : ∀ b q, g (τ' b q) = τ' b q) :
    IsFramedSurgery o o₂ (Sum.elim τ τ') ↔ IsFramedSurgery o o₂ τ' := by
  have e : (fun b => g ∘ τ' b) = τ' := funext fun b => funext (hfix b)
  constructor
  · rintro ⟨σ₂', φ', h₂⟩
    obtain ⟨χ, hχ⟩ := h₁.sublink h₂
    exact ⟨_, χ, e ▸ hχ⟩
  · rintro ⟨σ₂', φ', h₂⟩
    exact ⟨_, _, h₁.combine hlink (e.symm ▸ h₂)⟩

end Canon
