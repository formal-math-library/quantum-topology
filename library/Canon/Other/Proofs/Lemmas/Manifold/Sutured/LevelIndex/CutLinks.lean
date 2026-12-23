import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutCurves

/-!
# Faces joined by link circles

A set of faces of the two patterns of a cut level that is closed under link circles and has no
other curves than clean ones and link circles fills the faces of the uncut pattern that it meets,
and these have trivial curves alone.

## Main results

* `Canon.Sutured.IsCutLevel.omitted_of_links`
-/

noncomputable section

open Set Function Topology

namespace Canon.Sutured.IsCutLevel

variable {N : Type*} [TopologicalSpace N] [T2Space N] {p : Pattern N} {q : Bool → Pattern N}
  {L : Set N}

/-- Faces closed under link circles, all whose other curves are clean, hold all faces in the face
of the uncut pattern that they meet, and this face is omitted. -/
theorem omitted_of_links (h : IsCutLevel p q L) {A : Set (Bool × Set N)}
    (hA : ∀ g ∈ A, g.2 ∈ (q g.1).faces L)
    (hlink : ∀ g ∈ A, ∀ γ ∈ linkCircles p q L, γ ⊆ g.2 → ∀ F ∈ (q !g.1).faces L, γ ⊆ F →
      (!g.1, F) ∈ A)
    (hcurves : ∀ g ∈ A, ∀ c ∈ (q g.1).curves L, c ⊆ g.2 →
      p.IsClean L c ∨ c ∈ linkCircles p q L)
    {g₀ : Bool × Set N} (hg₀ : g₀ ∈ A) :
    ∃ G ∈ p.faces L \ p.kept L, g₀.2 ⊆ G ∧
      ∀ g : Bool × Set N, g.2 ∈ (q g.1).faces L → g.2 ⊆ G → g ∈ A := by
  -- a point of a face in `A` on the edge of its pattern is on a clean curve or a link circle
  have hedge : ∀ g ∈ A, ∀ x ∈ g.2, x ∈ (q g.1).edge →
      ∃ c, x ∈ c ∧ c ∈ (q g.1).curves L ∧ c ⊆ g.2 ∧ (p.IsClean L c ∨ c ∈ linkCircles p q L) := by
    intro g hg x hx hxe
    obtain ⟨u, hu, hue⟩ := hA g hg
    have hxL : x ∈ L := (connectedComponentIn_subset _ _ (hue ▸ hx)).2
    refine ⟨connectedComponentIn ((q g.1).edge ∩ L) x, mem_connectedComponentIn ⟨hxe, hxL⟩,
      mem_image_of_mem _ ⟨hxe, hxL⟩, ?_⟩
    have hsub : connectedComponentIn ((q g.1).edge ∩ L) x ⊆ g.2 := by
      rw [← hue, connectedComponentIn_eq (hue ▸ hx : x ∈ connectedComponentIn _ u)]
      exact connectedComponentIn_mono x (inter_subset_inter_left _ (h.edge_subset_side _))
    exact ⟨hsub, hcurves g hg _ (mem_image_of_mem _ ⟨hxe, hxL⟩) hsub⟩
  -- two faces at one point are both in `A` or both outside
  have hmeet : ∀ g ∈ A, ∀ g' : Bool × Set N, g'.2 ∈ (q g'.1).faces L →
      ∀ x ∈ g.2, x ∈ g'.2 → g' ∈ A := by
    rintro ⟨b, F⟩ hg ⟨b', F'⟩ hg' x hx hx'
    by_cases hb : b' = b
    · subst hb
      obtain rfl : F' = F := Pattern.eq_of_mem_faces L hg' (hA _ hg) hx' hx
      exact hg
    obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
    have hgA := hA _ hg
    dsimp only at hgA hg' hx hx'
    obtain ⟨u, -, rfl⟩ := hgA
    obtain ⟨v, hv, rfl⟩ := hg'
    have hs : x ∈ sheet q := mem_sheet (connectedComponentIn_subset _ _ hx).1
      (connectedComponentIn_subset _ _ hx').1
    obtain ⟨c, hxc, -, hsub, hcl | hl⟩ := hedge _ hg x hx (h.sheet_subset_edge b hs)
    · exact absurd hs (disjoint_left.1 (h.disjoint_sheet_of_isClean hcl).1 hxc)
    refine hlink _ hg c hl hsub _ ⟨v, hv, rfl⟩ ?_
    obtain ⟨w, -, rfl⟩ := hl.1
    rw [connectedComponentIn_eq hxc, connectedComponentIn_eq hx']
    exact connectedComponentIn_mono x (inter_subset_inter_left _ (sheet_subset_side _))
  have hL : IsClosed L := by
    obtain ⟨e⟩ := h.sphere
    have := e.symm.compactSpace
    exact (isCompact_iff_compactSpace.2 this).isClosed
  have hclosed : ∀ b, ∀ F ∈ (q b).faces L, IsClosed F := by
    rintro b _ ⟨z, hz, rfl⟩
    exact closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hz))
        (closure_minimal (connectedComponentIn_subset _ _) ((h.isClosed_side b).inter hL)))
  have hfin : {g : Bool × Set N | g.2 ∈ (q g.1).faces L}.Finite :=
    (finite_univ.prod ((h.finite_curves false).2.union (h.finite_curves true).2)).subset
      fun g hg => ⟨mem_univ _, by cases hb : g.1 <;> simp_all⟩
  obtain ⟨x₀, hx₀, hg₀e⟩ := hA g₀ hg₀
  have hxg : x₀ ∈ g₀.2 := hg₀e ▸ mem_connectedComponentIn hx₀
  have hxp : x₀ ∈ p.side ∩ L := ⟨h.side_subset _ hx₀.1, hx₀.2⟩
  set G := connectedComponentIn (p.side ∩ L) x₀
  -- the faces in `A` fill the face of the uncut pattern
  have hG : G ⊆ ⋃ g ∈ A, g.2 := by
    have hU : IsClosed (⋃ g ∈ A, g.2) := (hfin.subset hA).isClosed_biUnion
      fun g hg => hclosed _ _ (hA g hg)
    have hV : IsClosed (⋃ g ∈ {g : Bool × Set N | g.2 ∈ (q g.1).faces L} \ A, g.2) :=
      (hfin.subset sdiff_subset).isClosed_biUnion fun g hg => hclosed _ _ hg.1
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn)
      _ _ hU hV ?_ ?_).resolve_right fun hsub => ?_
    · intro x hx
      obtain ⟨hxs, hxL⟩ := connectedComponentIn_subset _ _ hx
      rw [← h.union_side] at hxs
      obtain ⟨b, hb⟩ : ∃ b, x ∈ (q b).side := hxs.elim (⟨false, ·⟩) (⟨true, ·⟩)
      have hmem := mem_connectedComponentIn (show x ∈ (q b).side ∩ L from ⟨hb, hxL⟩)
      by_cases hA' : (b, connectedComponentIn ((q b).side ∩ L) x) ∈ A
      · exact Or.inl (mem_biUnion hA' hmem)
      · refine Or.inr ?_
        simp only [mem_iUnion]
        exact ⟨(b, _), ⟨⟨x, ⟨hb, hxL⟩, rfl⟩, hA'⟩, hmem⟩
    · rw [eq_empty_iff_forall_notMem]
      rintro x ⟨-, hxU, hxV⟩
      simp only [mem_iUnion] at hxU hxV
      obtain ⟨g, hg, hxg⟩ := hxU
      obtain ⟨g', ⟨hg', hgA⟩, hxg'⟩ := hxV
      exact hgA (hmeet g hg g' hg' x hxg hxg')
    · obtain ⟨g', ⟨hg', hgA⟩, hxg'⟩ :=
        (mem_iUnion₂.1 (hsub (mem_connectedComponentIn hxp))).imp fun g h => by simpa using h
      exact hgA (hmeet g₀ hg₀ g' hg' x₀ hxg hxg')
  refine ⟨G, ⟨⟨x₀, hxp, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨-, c, ⟨hc, hct⟩, hsub⟩
    obtain ⟨y, hy, rfl⟩ := hc
    obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 (hG (hsub (mem_connectedComponentIn hy)))
    obtain ⟨u, hu, hue⟩ := hA g hg
    have hys : y ∈ (q g.1).side := (connectedComponentIn_subset _ _ (hue ▸ hyg)).1
    obtain ⟨c, hyc, -, -, hcl | hl⟩ :=
      hedge g hg y hyg (by rw [h.edge_eq]; exact Or.inl ⟨hy.1, hys⟩)
    · obtain ⟨w, -, rfl⟩ := hcl.1
      exact hct (connectedComponentIn_eq hyc ▸ hcl.2)
    · exact disjoint_left.1 hl.2.1 hyc hy.1
  · rw [← hg₀e]
    exact connectedComponentIn_mono x₀ (inter_subset_inter_left _ (h.side_subset _))
  · rintro g hg hsub
    obtain ⟨y, hy, hye⟩ := hg
    have hyg : y ∈ g.2 := hye ▸ mem_connectedComponentIn hy
    obtain ⟨g', hg', hyg'⟩ := mem_iUnion₂.1 (hG (hsub hyg))
    exact hmeet g' hg' g ⟨y, hy, hye⟩ y hyg' hyg

end Canon.Sutured.IsCutLevel

end
