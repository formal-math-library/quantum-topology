/-
Exteriors of different tubes cut along one surface.
-/
import Canon.Lemmas.StatementNotions.StateSurfaceGuts.BicollarUnique
import Canon.Lemmas.StatementNotions.StateSurfaceGuts.Slit

/-!
# The cut exterior does not depend on the tubes

Let the exteriors of two systems of tubes about the same cores be cut along one surface that each
tube meets in one sheet.  The two manifolds, with their parts over the surface, are homeomorphic:
both are the ambient space slit along the surface, where the parts of the boundary over the tubes
are bicollars of the cores.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_homeomorph_of_isTubeCut`
-/

open Set Filter Topology TopManifold

namespace StatementNotions.StateSurfaceGuts

variable {S X X' C C' : Type*} [TopologicalSpace S] [T2Space S] [TopologicalSpace X]
  [CompactSpace X] [TopologicalSpace X'] [CompactSpace X'] [TopologicalSpace C] [CompactSpace C]
  [TopologicalSpace C'] [CompactSpace C'] {n : ℕ} [NeZero n] {F : Set S} {T : C × ℂ → S}
  {T' : C' × ℂ → S} {p : X → S} {p' : X' → S} {A : C × Icc (-1 : ℝ) 1 → X}
  {A' : C' × Icc (-1 : ℝ) 1 → X'} {a : C × ℝ → boundary n X} {a' : C' × ℝ → boundary n X'}

omit [T2Space S] [CompactSpace X] [CompactSpace C] in
/-- The part over the surface is the part of the boundary outside the open annuli. -/
theorem IsTubeCut.preimage_eq (h : IsTubeCut n F T p A)
    (haA : ∀ z : C × Icc (-1 : ℝ) 1, (a (z.1, z.2) : X) = A z) :
    p ⁻¹' F = boundary n X \ Subtype.val '' (a '' (univ ×ˢ Ioo (-1) 1)) := by
  refine Subset.antisymm (fun x hx => ⟨h.boundary_eq.superset (Or.inl hx), ?_⟩) fun x hx => ?_
  · rintro ⟨_, ⟨⟨c, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩
    rw [haA (c, ⟨s, Ioo_subset_Icc_self hs⟩), h.annulus_mem_iff] at hx
    exact (abs_lt.2 hs).ne hx
  · rcases h.boundary_eq.subset hx.1 with hx' | ⟨z, rfl⟩
    · exact hx'
    · refine (h.annulus_mem_iff z).2 ((abs_le.2 z.2.2).eq_of_not_lt fun hlt => hx.2 ?_)
      exact ⟨_, ⟨(z.1, z.2), ⟨trivial, abs_lt.1 hlt⟩, rfl⟩, haA z⟩

/-- The centre of a bicollar that prolongs an annulus. -/
private theorem image_center {X C : Type*} {B : Set X} {A : C × Icc (-1 : ℝ) 1 → X} {a : C × ℝ → B}
    (haA : ∀ z : C × Icc (-1 : ℝ) 1, (a (z.1, z.2) : X) = A z) :
    Subtype.val '' (a '' (univ ×ˢ {0})) = A '' {z | (z.2 : ℝ) = 0} := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨c, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩, rfl⟩
    exact ⟨(c, ⟨0, by norm_num⟩), rfl, (haA (c, ⟨0, by norm_num⟩)).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨(z.1, z.2), ⟨trivial, hz⟩, rfl⟩, haA z⟩

/-- **The cut exterior does not depend on the tubes.** -/
theorem exists_homeomorph_of_isTubeCut (hX : IsTopologicalManifold n X)
    (hX' : IsTopologicalManifold n X') (h : IsTubeCut n F T p A) (h' : IsTubeCut n F T' p' A')
    (hcore : T '' {a | a.2 = 0} = T' '' {a | a.2 = 0}) (ha : IsOpenEmbedding a)
    (ha' : IsOpenEmbedding a') (haA : ∀ z : C × Icc (-1 : ℝ) 1, (a (z.1, z.2) : X) = A z)
    (haA' : ∀ z : C' × Icc (-1 : ℝ) 1, (a' (z.1, z.2) : X') = A' z)
    (hcon : ∀ x : X, ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsPreconnected (V \ boundary n X))
    (hcon' : ∀ x : X', ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsPreconnected (V \ boundary n X')) :
    ∃ e : X ≃ₜ X', e '' (p ⁻¹' F) = p' ⁻¹' F := by
  obtain ⟨Ψ, hΨ, hΨc⟩ := h.exists_isSlit hX
  obtain ⟨Ψ', hΨ', hΨc'⟩ := h'.exists_isSlit hX'
  obtain ⟨g, hg⟩ := hΨ.exists_homeomorph hX hX' hΨ' hcon hcon'
  have hgB : ∀ x, g x ∈ boundary n X' ↔ x ∈ boundary n X := fun x => by
    rw [← hΨ'.preimage_eq, ← hΨ.preimage_eq, mem_preimage, mem_preimage, hg]
  let gB : boundary n X ≃ₜ boundary n X' := g.subtype fun x => (hgB x).symm
  -- the two bicollars have one centre
  have hzero : a' '' (univ ×ˢ {0}) = (gB ∘ a) '' (univ ×ˢ {0}) := by
    refine Subtype.val_injective.image_injective ?_
    have h1 : Subtype.val '' ((gB ∘ a) '' (univ ×ˢ {0})) =
        g '' (Subtype.val '' (a '' (univ ×ˢ {0}))) := by
      simp only [← image_comp]
      rfl
    rw [h1, image_center haA, image_center haA', ← hΨc, ← hΨc', hcore, g.image_eq_preimage_symm]
    ext x
    rw [mem_preimage, mem_preimage, mem_preimage, ← hg, g.apply_symm_apply]
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_bicollar hX' (gB.isOpenEmbedding.comp ha) ha' hzero
  refine ⟨g.trans ψ, ?_⟩
  rw [h.preimage_eq haA, h'.preimage_eq haA', image_sdiff (g.trans ψ).injective,
    image_boundary, ← hψ]
  congr 1
  simp only [← image_comp]
  rfl

end StatementNotions.StateSurfaceGuts
