/-
Two-sided collars of the Heegaard surface of a Heegaard splitting: the collar separates the
interiors of the two handlebodies, and its level zero is the Heegaard surface.
-/
import Canon.Lemmas.WRT.HeegaardCollar
import Canon.Lemmas.Manifold3.Heegaard

/-!
# Two-sided collars of a Heegaard surface

Let `U₁` and `U₂` be open subsets of a manifold `N` whose closed complements form a Heegaard
splitting of genus `g`, the handlebodies being the complements of `U₂` and of `U₁`, and let
`B : S × ℝ → N` be an injective local diffeomorphism which sends the level `0` onto the Heegaard
surface, the complement of `U₁ ∪ U₂`, the negative heights into `U₁` and the positive heights
into `U₂`.

Then `U₁` and `U₂` are disjoint and `B` separates them in the sense of `WRT.IsSplittingCollar`:
a point of the collar lies in `U₁` exactly at negative heights and in `U₂` exactly at positive
heights.  The surface `S` is homeomorphic to the Heegaard surface by `p ↦ B (p, 0)`; so it is
compact and connected, and homeomorphic to the standard closed surface of genus `g`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

/-- The complements of the two pieces of a Heegaard splitting are disjoint: the pieces cover
the space. -/
theorem IsHeegaardSplitting.disjoint_compl {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} (h : IsHeegaardSplitting g H₁ H₂) : Disjoint H₁ᶜ H₂ᶜ := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have hx : x ∈ H₁ ∪ H₂ := by
    rw [h.union_eq_univ]
    exact Set.mem_univ x
  rcases hx with hx | hx
  · exact h1 hx
  · exact h2 hx

end Manifold3

namespace WRT

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {oS : Manifold.Orientation J S} {oR : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ))}
  {oN : Manifold.Orientation I N} {B : S × ℝ → N} {U₁ U₂ : TopologicalSpace.Opens N} {g : ℕ}

/-- A two-sided collar of the Heegaard surface of a Heegaard splitting separates the interiors
of the two handlebodies: if the closed complements of the open subsets `U₁` and `U₂` form a
Heegaard splitting, and the collar sends the level `0` onto the complement of `U₁ ∪ U₂`, the
negative heights into `U₁` and the positive heights into `U₂`, then a point of the collar lies
in `U₁` exactly at negative heights and in `U₂` exactly at positive heights. -/
theorem IsSplittingCollar.of_isHeegaardSplitting
    (hH : Manifold3.IsHeegaardSplitting g (U₂ : Set N)ᶜ (U₁ : Set N)ᶜ)
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B) (hinj : Function.Injective B)
    (hpres : (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).Preserves oN B)
    (h0 : B '' (Set.univ ×ˢ {0}) = ((U₁ : Set N) ∪ U₂)ᶜ)
    (h1 : ∀ p t, t < 0 → B (p, t) ∈ U₁) (h2 : ∀ p t, 0 < t → B (p, t) ∈ U₂) :
    IsSplittingCollar oS oR oN B U₁ U₂ := by
  have hd : Disjoint (U₁ : Set N) (U₂ : Set N) := by
    have h := hH.disjoint_compl.symm
    rwa [compl_compl, compl_compl] at h
  have hzero : ∀ p, B (p, 0) ∉ (U₁ : Set N) ∪ (U₂ : Set N) := by
    intro p
    have hp : B (p, 0) ∈ B '' (Set.univ ×ˢ {0}) := Set.mem_image_of_mem B (by simp)
    rw [h0] at hp
    exact hp
  exact
    { isLocalDiffeomorph := hB
      injective := hinj
      preserves := hpres
      mem_left_iff := fun p t => by
        refine ⟨fun hm => ?_, h1 p t⟩
        by_contra hlt
        rcases eq_or_lt_of_le (not_lt.1 hlt) with e | e
        · exact hzero p (Or.inl (e ▸ hm))
        · exact Set.disjoint_left.1 hd hm (h2 p t e)
      mem_right_iff := fun p t => by
        refine ⟨fun hm => ?_, h2 p t⟩
        by_contra hlt
        rcases eq_or_lt_of_le (not_lt.1 hlt) with e | e
        · exact hzero p (Or.inr (e ▸ hm))
        · exact Set.disjoint_left.1 hd (h1 p t e) hm
      disjoint := hd }

omit [FiniteDimensional ℝ F] [IsManifold J ∞ S] [IsManifold I ∞ N] [T2Space N] in
/-- The level `0` of a two-sided collar is a homeomorphism of the surface onto the Heegaard
surface, the common part of the two closed sides, when the collar sends this level onto the
complement of the two open sides. -/
theorem exists_homeomorph_inter_of_bicollar
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B) (hinj : Function.Injective B)
    (h0 : B '' (Set.univ ×ˢ {0}) = ((U₁ : Set N) ∪ U₂)ᶜ) :
    ∃ e : S ≃ₜ ((U₂ : Set N)ᶜ ∩ (U₁ : Set N)ᶜ : Set N), ∀ p, (e p : N) = B (p, 0) := by
  have hemb : Topology.IsOpenEmbedding B :=
    .of_continuous_injective_isOpenMap hB.contMDiff.continuous hinj hB.isOpenMap
  have hr : Set.range (fun p : S => B (p, 0)) = (U₂ : Set N)ᶜ ∩ (U₁ : Set N)ᶜ := by
    rw [← Set.compl_union, Set.union_comm, ← h0]
    ext x
    simp
  exact ⟨(hemb.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.trans
    (Homeomorph.setCongr hr), fun _ => rfl⟩

omit [FiniteDimensional ℝ F] [IsManifold J ∞ S] [IsManifold I ∞ N] in
/-- A surface with a two-sided collar onto a neighbourhood of the Heegaard surface of a
Heegaard splitting of genus `g` is compact and connected, and it is homeomorphic to the standard
closed surface of genus `g`. -/
theorem compactSpace_of_bicollar
    (hH : Manifold3.IsHeegaardSplitting g (U₂ : Set N)ᶜ (U₁ : Set N)ᶜ)
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B) (hinj : Function.Injective B)
    (h0 : B '' (Set.univ ×ˢ {0}) = ((U₁ : Set N) ∪ U₂)ᶜ) :
    CompactSpace S ∧ ConnectedSpace S ∧ Nonempty (S ≃ₜ Surface.standard g) := by
  obtain ⟨e, -⟩ := exists_homeomorph_inter_of_bicollar hB hinj h0
  have hc : CompactSpace ((U₂ : Set N)ᶜ ∩ (U₁ : Set N)ᶜ : Set N) :=
    isCompact_iff_compactSpace.1 (hH.isCompact_fst.inter_right hH.isClosed_snd)
  have hn : ConnectedSpace ((U₂ : Set N)ᶜ ∩ (U₁ : Set N)ᶜ : Set N) :=
    isConnected_iff_connectedSpace.1 hH.isConnected_inter
  obtain ⟨e'⟩ := hH.nonempty_homeomorph_inter_standard
  exact ⟨e.symm.compactSpace, e.symm.surjective.connectedSpace e.symm.continuous,
    ⟨e.trans e'⟩⟩

end WRT
