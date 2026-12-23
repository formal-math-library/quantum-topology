import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Meaning

/-!
# The closed sides of a glued manifold

A manifold glued from the two widened sides of a side by a map of the surface: its closed side and
the outside with the frontier are carried back onto those of the side it is glued from.

## Main results

* `IsSideCollar.exists_partialDiffeomorph_of_isGlueData`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {M N : ClosedOrientedManifold 3}

/-- An injective local diffeomorphism on an open piece, read backwards as a map to the manifold. -/
theorem exists_partialDiffeomorph_of_piece (P : TopologicalSpace.Opens M.carrier) [Nonempty P]
    {j : P → N.carrier} (hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j) (hi : Injective j) :
    ∃ Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) N.carrier M.carrier ∞,
      range j ⊆ Ψ.source ∧ ∀ a, Ψ (j a) = a.1 := by
  refine ⟨(hl.toPartialDiffeomorphOfInjective hi).symm.trans
    (P.isLocalDiffeomorph_val.toPartialDiffeomorphOfInjective Subtype.val_injective), ?_,
    fun a => congrArg Subtype.val (leftInverse_invFun hi a)⟩
  rintro _ ⟨a, rfl⟩
  refine ⟨?_, ?_⟩
  · change j a ∈ (hl.toPartialDiffeomorphOfInjective hi).target
    simp [IsLocalDiffeomorph.toPartialDiffeomorphOfInjective]
  · simp [IsLocalDiffeomorph.toPartialDiffeomorphOfInjective]

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] {C : F × ℝ → M.carrier} {V : Set M.carrier} {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}

/-- The glued manifold has the side `U` of the first piece; the closed sides of `U` go back to those
of `V`, the collar of `U` to that of `V` carried by the gluing map on the first and to that of `V`
on the second. -/
theorem IsSideCollar.exists_partialDiffeomorph_of_isGlueData [Nonempty F] (h : IsSideCollar C V)
    {jA : h.lowPiece → N.carrier} {jB : h.highPiece → N.carrier}
    (g : IsGlueData (M.orientation.restrict h.lowPiece) (M.orientation.restrict h.highPiece)
      h.lowEnd h.highEnd (φ : F → F) jA jB) :
    ∃ P₁ P₂ : PartialDiffeomorph (𝓡 3) (𝓡 3) N.carrier M.carrier ∞,
      closure (jA '' (Subtype.val ⁻¹' V)) ⊆ P₁.source ∧
      P₁ '' closure (jA '' (Subtype.val ⁻¹' V)) = closure V ∧
      (jA '' (Subtype.val ⁻¹' V))ᶜ ⊆ P₂.source ∧
      P₂ '' (jA '' (Subtype.val ⁻¹' V))ᶜ = Vᶜ ∧
      (∀ p t, jA (h.lowEnd (φ p, t)) ∈ P₁.source ∧ P₁ (jA (h.lowEnd (φ p, t))) = C (φ p, t)) ∧
      ∀ p t, jA (h.lowEnd (φ p, t)) ∈ P₂.source ∧ P₂ (jA (h.lowEnd (φ p, t))) = C (p, t) := by
  have : Nonempty h.lowPiece := ⟨h.lowEnd (Classical.arbitrary F, 0)⟩
  have : Nonempty h.highPiece := ⟨h.highEnd (Classical.arbitrary F, 0)⟩
  obtain ⟨P₁, hs₁, hP₁⟩ := exists_partialDiffeomorph_of_piece h.lowPiece g.isLocalDiffeomorph_left
    g.injective_left
  obtain ⟨P₂, hs₂, hP₂⟩ := exists_partialDiffeomorph_of_piece h.highPiece
    g.isLocalDiffeomorph_right g.injective_right
  obtain ⟨hside, hout⟩ := h.exists_isSideCollar_of_isGlueData g
  set U := jA '' (Subtype.val ⁻¹' V)
  have hlink : ∀ p t, jB (h.highEnd (p, -t)) = jA (h.lowEnd (φ p, t)) := fun p t =>
    ((g.eq_iff _ _).2 ⟨p, -t, rfl, by rw [neg_neg]⟩).symm
  have hlowPiece : closure V ⊆ (h.lowPiece : Set M.carrier) := fun x hx => by
    rw [closure_eq_self_union_frontier, h.frontier_eq] at hx
    exact hx.imp id fun hx => image_subset_range _ _ hx
  have hhighPiece : Vᶜ ⊆ (h.highPiece : Set M.carrier) := fun x hx => by
    by_cases hc : x ∈ closure V
    · rw [closure_eq_self_union_frontier, h.frontier_eq] at hc
      exact .inr (image_subset_range _ _ (hc.resolve_left hx))
    · exact .inl hc
  have hU₁ : closure U = jA '' (Subtype.val ⁻¹' closure V) := by
    rw [closure_eq_self_union_frontier, closure_eq_self_union_frontier V, hside.frontier_eq,
      h.frontier_eq, preimage_union, image_union]
    congr 1
    ext y
    constructor
    · rintro ⟨⟨p, t⟩, ht, rfl⟩
      exact ⟨h.lowEnd (φ p, t), ⟨(φ p, t), ⟨mem_univ _, ht.2⟩, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨⟨q, t⟩, ht, hq⟩, rfl⟩
      refine ⟨(φ.symm q, t), ⟨mem_univ _, ht.2⟩, congrArg jA ?_⟩
      simp only [φ.apply_symm_apply]
      exact Subtype.ext hq
  have hU₂ : Uᶜ = jB '' (Subtype.val ⁻¹' Vᶜ) := by
    ext y
    constructor
    · intro hy
      rcases eq_univ_iff_forall.1 g.cover y with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have ha : a.1 ∉ V := fun ha => hy ⟨a, ha, rfl⟩
        obtain ⟨⟨q, t⟩, hq⟩ := a.2.resolve_left ha
        have hqt : ¬t < 0 := fun ht => ha (hq ▸ (h.mem_iff q t).2 ht)
        refine ⟨h.highEnd (φ.symm q, -t), fun hv => hqt ((h.mem_iff (φ.symm q) t).1 ?_), ?_⟩
        · simpa [IsSideCollar.highEnd] using hv
        · rw [hlink, φ.apply_symm_apply]
          exact congrArg jA (Subtype.ext hq)
      · refine ⟨b, fun hb => ?_, rfl⟩
        obtain ⟨⟨p, t⟩, hp⟩ := b.2.resolve_left fun hb' => hb' (subset_closure hb)
        refine hy ⟨h.lowEnd (φ p, t), (h.mem_iff (φ p) t).2 ((h.mem_iff p t).1 (hp ▸ hb)), ?_⟩
        rw [← hlink]
        exact congrArg jB (Subtype.ext (by simpa [IsSideCollar.highEnd] using hp))
    · rintro ⟨b, hb, rfl⟩ hU
      by_cases hc : b.1 ∈ closure V
      · rw [closure_eq_self_union_frontier, h.frontier_eq] at hc
        obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, hp⟩ := hc.resolve_left hb
        have e : b = h.highEnd (p, -0) := Subtype.ext
          (by simpa [IsSideCollar.highEnd] using hp.symm)
        rw [e, hlink] at hU
        exact lt_irrefl (0 : ℝ) ((hside.mem_iff p 0).1 hU)
      · exact hout ⟨b, hc, rfl⟩ (subset_closure hU)
  refine ⟨P₁, P₂, hU₁ ▸ (image_subset_range _ _).trans hs₁, ?_,
    hU₂ ▸ (image_subset_range _ _).trans hs₂, ?_,
    fun p t => ⟨hs₁ (mem_range_self _), hP₁ _⟩, fun p t => ?_⟩
  · rw [hU₁, image_image]
    simp only [hP₁]
    exact image_preimage_eq_of_subset fun x hx => ⟨⟨x, hlowPiece hx⟩, rfl⟩
  · rw [hU₂, image_image]
    simp only [hP₂]
    exact image_preimage_eq_of_subset fun x hx => ⟨⟨x, hhighPiece hx⟩, rfl⟩
  · rw [← hlink]
    exact ⟨hs₂ (mem_range_self _), (hP₂ _).trans (by simp [IsSideCollar.highEnd])⟩

end Canon
