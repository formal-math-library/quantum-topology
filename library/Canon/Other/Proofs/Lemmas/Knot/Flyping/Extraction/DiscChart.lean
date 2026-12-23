import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryParity
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Chords

/-!
# Chords drawn in triangulated discs do not cross

A chart of a face is a triangulated disc in which the chords of the face are drawn as disjoint
sets of interior edges, each with its ends at its two points on the boundary, and in which the
gaps between the points are named by boundary edges. The parity of each chord relative to the
boundary then shows that the chords do not cross.

## Main definitions

* `Canon.Flyping.DiscChart`

## Main results

* `Canon.Flyping.ArcSystem.isNonCrossing_of_charts`
* `Canon.Flyping.State.isNonCrossing_of_charts`
-/

namespace Canon.Flyping

open TriangleSurface Finset

variable {G ι β : Type*} [DecidableEq β]

/-- A disc with the chords of one face drawn in it. Boundary edges are chained when their ends
are joined in triangles away from every chord. -/
structure DiscChart (before after : ι → G) (seam : G → G → Prop) (mate : ι → ι)
    (onFace : ι → Prop) (gapOn : G → Prop) (β : Type*) [DecidableEq β] where
  /-- The triangles of the disc. -/
  disc : Finset (Finset β)
  /-- The edges of each chord. -/
  chord : ι → Finset (Finset β)
  /-- The vertex of each point. -/
  point : ι → β
  /-- A boundary edge in each gap. -/
  gapEdge : G → Finset β
  /-- The boundary edge at a point towards the gap before it. -/
  sideBefore : ι → Finset β
  /-- The boundary edge at a point towards the gap after it. -/
  sideAfter : ι → Finset β
  isDisc : IsDisc disc
  onFace_mate : ∀ p, onFace (mate p) ↔ onFace p
  gapOn_before : ∀ p, gapOn (before p) ↔ onFace p
  gapOn_after : ∀ p, gapOn (after p) ↔ onFace p
  gapOn_seam : ∀ g g', seam g g' → (gapOn g ↔ gapOn g')
  chord_subset : ∀ p, onFace p → chord p ⊆ interior disc
  chord_mate : ∀ p, onFace p → chord (mate p) = chord p
  even_at : ∀ p, onFace p → ∀ v ∈ interiorVertices disc, Even ((chord p).filter (v ∈ ·)).card
  odd_at : ∀ p, onFace p → Odd ((chord p).filter (point p ∈ ·)).card
  point_mem : ∀ p, onFace p → point p ∈ vertices (chord p)
  linked : ∀ p, onFace p → Relation.ReflTransGen
    (fun v w => ∃ e ∈ chord p, v ∈ e ∧ w ∈ e) (point p) (point (mate p))
  disjoint : ∀ p q, onFace p → onFace q → q ≠ p → q ≠ mate p →
    Disjoint (vertices (chord p)) (vertices (chord q))
  gapEdge_mem : ∀ g, gapOn g → gapEdge g ∈ boundary disc
  sides : ∀ p, onFace p → sideBefore p ∈ boundary disc ∧ sideAfter p ∈ boundary disc ∧
    sideBefore p ≠ sideAfter p ∧ point p ∈ sideBefore p ∧ point p ∈ sideAfter p
  chained_before : ∀ p, onFace p → ∀ q, onFace q → ∃ v ∈ gapEdge (before p), ∃ w ∈ sideBefore p,
    v ∉ vertices (chord q) ∧
      Relation.ReflTransGen (JoinedAway disc (chord q)) v w
  chained_after : ∀ p, onFace p → ∀ q, onFace q → ∃ v ∈ gapEdge (after p), ∃ w ∈ sideAfter p,
    v ∉ vertices (chord q) ∧
      Relation.ReflTransGen (JoinedAway disc (chord q)) v w
  chained_seam : ∀ g g', seam g g' → gapOn g → ∀ q, onFace q → ∃ v ∈ gapEdge g,
    ∃ w ∈ gapEdge g', v ∉ vertices (chord q) ∧
      Relation.ReflTransGen (JoinedAway disc (chord q)) v w

namespace DiscChart

variable {before after : ι → G} {seam : G → G → Prop} {mate : ι → ι} {onFace : ι → Prop}
  {gapOn : G → Prop} (K : DiscChart before after seam mate onFace gapOn β)

include K in
/-- A chord drawn in a disc has a parity on the gaps. -/
theorem exists_parity {p : ι} (hp : onFace p) :
    ∃ x : G → ZMod 2, x (after p) = x (before p) + 1 ∧
      x (after (mate p)) = x (before (mate p)) + 1 ∧
      (∀ g g', seam g g' → x g = x g') ∧
      ∀ q, q ≠ p → q ≠ mate p →
        x (after q) = x (before q) ∧ x (before (mate q)) = x (before q) := by
  classical
  obtain ⟨ρ, hjump, hconst⟩ := K.isDisc.exists_boundary_parity (K.chord_subset p hp)
    (K.even_at p hp)
  refine ⟨fun g => if gapOn g then ρ (K.gapEdge g) else 0, ?_⟩
  have hside : ∀ r, onFace r →
      ρ (K.gapEdge (before r)) = ρ (K.sideBefore r) ∧
        ρ (K.gapEdge (after r)) = ρ (K.sideAfter r) := by
    intro r hr
    obtain ⟨v, hv, w, hw, hvn, hvw⟩ := K.chained_before r hr p hp
    obtain ⟨v', hv', w', hw', hvn', hvw'⟩ := K.chained_after r hr p hp
    exact ⟨hconst v w _ _ (K.gapEdge_mem _ ((K.gapOn_before r).2 hr)) (K.sides r hr).1 hv hw hvn
        hvw,
      hconst v' w' _ _ (K.gapEdge_mem _ ((K.gapOn_after r).2 hr)) (K.sides r hr).2.1 hv' hw' hvn'
        hvw'⟩
  have hat : ∀ r, onFace r → ρ (K.sideBefore r) + ρ (K.sideAfter r) =
      ((K.chord p).filter (K.point r ∈ ·)).card := fun r hr => by
    obtain ⟨hb, ha, hne, hrb, hra⟩ := K.sides r hr
    exact hjump _ _ _ hb ha hne hrb hra
  have hval : ∀ r, onFace r →
      (if gapOn (after r) then ρ (K.gapEdge (after r)) else 0) =
        (if gapOn (before r) then ρ (K.gapEdge (before r)) else 0) +
          ((K.chord p).filter (K.point r ∈ ·)).card := fun r hr => by
    rw [if_pos ((K.gapOn_after r).2 hr), if_pos ((K.gapOn_before r).2 hr), (hside r hr).1,
      (hside r hr).2, ← hat r hr, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hone : ∀ r, onFace r → r = p ∨ r = mate p →
      (((K.chord p).filter (K.point r ∈ ·)).card : ZMod 2) = 1 := by
    rintro r hr (rfl | rfl)
    · exact ZMod.natCast_eq_one_iff_odd.2 (K.odd_at r hr)
    · rw [← K.chord_mate p hp]
      exact ZMod.natCast_eq_one_iff_odd.2 (K.odd_at _ hr)
  refine ⟨?_, ?_, fun g g' hg => ?_, fun q hqp hqm => ?_⟩
  · beta_reduce
    rw [hval p hp, hone p hp (.inl rfl)]
  · beta_reduce
    rw [hval _ ((K.onFace_mate p).2 hp), hone _ ((K.onFace_mate p).2 hp) (.inr rfl)]
  · by_cases hon : gapOn g
    · obtain ⟨v, hv, w, hw, hvn, hvw⟩ := K.chained_seam g g' hg hon p hp
      have hon' := (K.gapOn_seam g g' hg).1 hon
      simp only [if_pos hon, if_pos hon']
      exact hconst v w _ _ (K.gapEdge_mem _ hon) (K.gapEdge_mem _ hon') hv hw hvn hvw
    · simp only [if_neg hon, if_neg fun h => hon ((K.gapOn_seam g g' hg).2 h)]
  · by_cases hq : onFace q
    swap
    · have hq' : ¬ onFace (mate q) := fun h => hq ((K.onFace_mate q).1 h)
      simp only [if_neg (fun h => hq ((K.gapOn_after q).1 h)),
        if_neg (fun h => hq ((K.gapOn_before q).1 h)),
        if_neg (fun h => hq' ((K.gapOn_before _).1 h)), and_self]
    have hqm' : onFace (mate q) := (K.onFace_mate q).2 hq
    have hdis := K.disjoint p q hp hq hqp hqm
    have away : ∀ v ∈ vertices (K.chord q), v ∉ vertices (K.chord p) :=
      fun v hv hv' => disjoint_left.1 hdis hv' hv
    have hzero : ∀ r, onFace r → K.point r ∈ vertices (K.chord q) →
        (((K.chord p).filter (K.point r ∈ ·)).card : ZMod 2) = 0 := by
      intro r hr hmem
      rw [filter_false_of_mem fun e he hre => away _ hmem (mem_vertices.2 ⟨e, he, hre⟩),
        card_empty, Nat.cast_zero]
    refine ⟨by beta_reduce; rw [hval q hq, hzero q hq (K.point_mem q hq), add_zero], ?_⟩
    simp only [if_pos ((K.gapOn_before q).2 hq), if_pos ((K.gapOn_before _).2 hqm'),
      (hside q hq).1, (hside _ hqm').1]
    refine (hconst (K.point q) (K.point (mate q)) _ _ (K.sides q hq).1 (K.sides _ hqm').1
      (K.sides q hq).2.2.2.1 (K.sides _ hqm').2.2.2.1 (away _ (K.point_mem q hq))
      (Relation.ReflTransGen.mono (fun v w ⟨e, he, hve, hwe⟩ => ?_) _ _ (K.linked q hq))).symm
    obtain ⟨t, ht, het⟩ := (mem_edges.1 (mem_sdiff.1 (K.chord_subset q hq he)).1).2
    exact ⟨away v (mem_vertices.2 ⟨e, he, hve⟩), away w (mem_vertices.2 ⟨e, he, hwe⟩), t, ht,
      het hve, het hwe⟩

end DiscChart

variable {C : Type*} [Finite C] {F : Frame C}

/-- **Chords drawn in discs do not cross** in the white faces. -/
theorem ArcSystem.isNonCrossing_of_charts (S : ArcSystem F) (gapOn : S.FaceItem → S.Gap → Prop)
    (onFace : S.FaceItem → S.FaceItem → Prop) (hself : ∀ p, onFace p p)
    (chart : ∀ p,
      DiscChart S.faceBefore S.faceAfter S.FaceSeam S.faceMate (onFace p) (gapOn p) β) :
    S.IsNonCrossing :=
  S.isNonCrossing_of_parity fun p => (chart p).exists_parity (hself p)

/-- **Chords drawn in discs do not cross** in the faces of both colours. -/
theorem State.isNonCrossing_of_charts (S : State F)
    (gapOn : S.FaceItem → S.Gap → Prop) (onFace : S.FaceItem → S.FaceItem → Prop)
    (hself : ∀ p, onFace p p)
    (white : ∀ p,
      DiscChart S.faceBefore S.faceAfter S.FaceSeam S.faceMate (onFace p) (gapOn p) β)
    (holeOn : S.HoleItem → S.Gap → Prop) (onHole : S.HoleItem → S.HoleItem → Prop)
    (hholeSelf : ∀ p, onHole p p)
    (black : ∀ p,
      DiscChart S.holeBefore S.holeAfter S.HoleSeam S.holeMate (onHole p) (holeOn p) β) :
    S.IsNonCrossing :=
  ⟨S.toArcSystem.isNonCrossing_of_charts gapOn onFace hself white,
    S.classCount_holeStep_of_parity fun p => (black p).exists_parity (hholeSelf p)⟩

end Canon.Flyping
