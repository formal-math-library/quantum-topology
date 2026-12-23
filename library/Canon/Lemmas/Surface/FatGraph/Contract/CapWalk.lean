/-
The map from the blow-up of the graph without its monogons to the blow-up of the given one.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Monogon
import Canon.Lemmas.Surface.FatGraph.Junction

/-!
# The circle of a removed monogon

When monogons are removed, their vertices are blown up into circles.  The new blow-up maps to the
old one: the darts which stay go to themselves and, at the vertex of a monogon, the segment of the
new circle which passes the loop goes round the loop, while the others have empty images.

## Main definitions

* `Surface.FatGraph.IsMonogonSet.capWord`: the images of the darts.
* `Surface.FatGraph.IsMonogonSet.capWalk`: the map of blown up graphs.

## Main results

* `Surface.FatGraph.IsMonogonSet.segmentWord_wrap`,
  `Surface.FatGraph.IsMonogonSet.segmentWord_stay`: the
  images of the segments of the new circles.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

namespace IsMonogonSet

variable {G : FatGraph} {L : Set G.Dart} (hL : G.IsMonogonSet L)

/-- The image of a segment of a circle of the new graph, read forwards. -/
def segmentWord (a : G.Dart) : List G.blowUp.Dart :=
  if h : a ∈ G.marked then [.inr (⟨a, h⟩, true)]
  else if G.OnLoop L (G.σ a) then [.inl (G.σ a)] else []

/-- The images of the darts of the new blown up graph. -/
def capWord : (G.capLoops hL).blowUp.Dart → List G.blowUp.Dart
  | .inl x => [.inl x.1]
  | .inr (a, true) => segmentWord (L := L) a.1.1
  | .inr (a, false) => G.blowUp.revWalk (segmentWord (L := L) a.1.1)

/-- The images of the vertices of the new blown up graph. -/
def capBase : (G.capLoops hL).blowUp.Dart → G.blowUp.Dart
  | .inl x => .inl x.1
  | .inr (a, true) => .inl a.1.1
  | .inr (a, false) => .inl ((G.capLoops hL).σ a.1).1

include hL

theorem not_onLoop_of_marked {a : G.Dart} (ha : a ∈ G.marked) : ¬ G.OnLoop L a := fun h => by
  obtain ⟨c, hc, hv⟩ := hL.atLoop_of_onLoop h
  exact hL.notMem_marked c hc (hv.mem_marked.2 ha)

/-- At a marked vertex of the given graph the rotation is unchanged. -/
theorem σ_val_of_marked {a : (G.capLoops hL).Dart} (ha : a.1 ∈ G.marked) :
    ((G.capLoops hL).σ a).1 = G.σ a.1 :=
  if_neg (hL.not_onLoop_of_marked ((G.σ_mem_marked _).2 ha))

omit hL in
theorem segmentWord_of_marked {a : G.Dart} (ha : a ∈ G.marked) :
    segmentWord (L := L) a = [.inr (⟨a, ha⟩, true)] :=
  dif_pos ha

/-- The segment which passes the loop `c` goes round it against its direction. -/
theorem segmentWord_wrap {a c : G.Dart} (hc : c ∈ L) (h : G.σ a = G.τ c) :
    segmentWord (L := L) a = [.inl (G.τ c)] := by
  have hon : G.OnLoop L (G.σ a) := h ▸ onLoop_τ_iff.2 (Or.inl hc)
  rw [segmentWord, dif_neg fun hm => hL.not_onLoop_of_marked ((G.σ_mem_marked _).2 hm) hon,
    if_pos hon, h]

omit hL in
theorem segmentWord_stay {a : G.Dart} (ha : a ∉ G.marked) (h : ¬ G.OnLoop L (G.σ a)) :
    segmentWord (L := L) a = [] := by
  rw [segmentWord, dif_neg ha, if_neg h]

theorem isWalk_segmentWord (a : (G.capLoops hL).Dart) :
    G.blowUp.IsWalk (.inl a.1) (segmentWord (L := L) a.1)
      (.inl ((G.capLoops hL).σ a).1) := by
  by_cases ha : a.1 ∈ G.marked
  · rw [segmentWord_of_marked ha, hL.σ_val_of_marked ha]
    exact ⟨blowUp_sameVertex_inl_inr ha, blowUp_sameVertex_inr_inl ⟨a.1, ha⟩⟩
  · have hσ : G.σ a.1 ∉ G.marked := fun h => ha ((G.σ_mem_marked _).1 h)
    by_cases h : G.OnLoop L (G.σ a.1)
    · obtain ⟨c, hc, h₁, h₂, h₃⟩ := hL.exists_of_onLoop_σ a.2 h
      rw [hL.segmentWord_wrap hc h₁]
      refine ⟨h₁ ▸ blowUp_sameVertex_inl_σ ha, ?_⟩
      rw [show ((G.capLoops hL).σ a).1 = G.σ c from (if_pos h).trans h₃]
      show G.blowUp.SameVertex (.inl (G.τ (G.τ c))) _
      rw [G.τ_τ]
      exact blowUp_sameVertex_inl_σ (hL.notMem_marked c hc)
    · rw [segmentWord_stay ha h]
      rw [show ((G.capLoops hL).σ a).1 = G.σ a.1 from if_neg h]
      exact blowUp_sameVertex_inl_σ ha

theorem capBase_σ (x : (G.capLoops hL).blowUp.Dart) :
    G.blowUp.SameVertex (hL.capBase x) (hL.capBase ((G.capLoops hL).blowUp.σ x)) := by
  rcases x with x | ⟨a, _ | _⟩
  · by_cases hx : x ∈ (G.capLoops hL).marked
    · rw [(G.capLoops hL).blowUp_σ_inl hx]
      exact SameVertex.refl _ _
    · have e : (G.capLoops hL).blowUp.σ (.inl x) = .inl ((G.capLoops hL).σ x) := dif_neg hx
      rw [e]
      have hm : x.1 ∉ G.marked := fun h => hx (Or.inl h)
      have hn : ¬ G.OnLoop L (G.σ x.1) := fun h =>
        hx (Or.inr ((atLoop_congr (sameVertex_σ x.1)).2 (hL.atLoop_of_onLoop h)))
      show G.blowUp.SameVertex _ (.inl ((G.capLoops hL).σ x).1)
      rw [show ((G.capLoops hL).σ x).1 = G.σ x.1 from if_neg hn]
      exact blowUp_sameVertex_inl_σ hm
  · exact SameVertex.refl _ _
  · show G.blowUp.SameVertex (.inl a.1.1)
      (.inl ((G.capLoops hL).σ ((G.capLoops hL).σ⁻¹ a.1)).1)
    rw [show (G.capLoops hL).σ ((G.capLoops hL).σ⁻¹ a.1) = a.1 from
      (G.capLoops hL).σ.apply_symm_apply a.1]
    exact SameVertex.refl _ _

/-- The map from the blow-up of the graph without the monogons to that of the given graph. -/
def capWalk : WalkMap (G.capLoops hL).blowUp G.blowUp where
  base := hL.capBase
  word := hL.capWord
  base_σ := hL.capBase_σ
  word_τ := by
    rintro (x | ⟨a, _ | _⟩)
    · rfl
    · exact (revWalk_revWalk _).symm
    · rfl
  isWalk := by
    rintro (x | ⟨a, _ | _⟩)
    · exact isWalk_singleton (G := G.blowUp) (.inl x.1)
    · exact (hL.isWalk_segmentWord a.1).revWalk
    · exact hL.isWalk_segmentWord a.1

end IsMonogonSet

end FatGraph

end Surface

end
