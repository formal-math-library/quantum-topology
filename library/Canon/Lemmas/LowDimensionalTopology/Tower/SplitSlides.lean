/-
Walks of a split map inside a filled set of vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.RetractedFaces
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitMap

/-!
# Split maps in a filled set

A walk of nodes, or of points of the surface, whose vertices lie in a filled set goes under a
split map to a short walk that moves to the walk of the two end vertices between the tracks of the
ends.

## Main results

* `PatternedComplex.Pattern.IsSplitMap.exists_flatWalk_in`: walks of nodes.
* `PatternedComplex.Pattern.IsSplitMap.exists_slideWalk_in`: walks of points.
* `PatternedComplex.Pattern.IsSplitMap.moves_two_sides`: the two sides of a point.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsSplitMap

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {V : Type*} {F : V → V → V → Prop}
  {X : V → V → Prop} {pos : V → V → Prop} {B K : ℕ} {f : C.Vertex → V}
  {π : C.Vertex → C.Vertex → List V} {s : Point P.count → Bool}
  {r : Point P.count → V × V} {τ : Point P.count → List V} {S : Set C.Vertex}
  (h : IsSplitMap F X pos f π B s r τ) (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
  (hπ : IsWalkMap C.CellFill F B B f π)
  (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, C.CellFill a b c)

include h hX hedge hπ hS

/-- **A walk of nodes in a filled set** goes to a walk off the marked surface that moves to the
walk of the end vertices between the tracks of the ends. -/
theorem exists_flatWalk_in (hrefl : ∀ a, F a a a) (hrev : ∀ a b, π b a = (π a b).reverse)
    {u v : P.SplitNode} {l : List P.SplitNode} (hu : l.head? = some u)
    (hv : l.getLast? = some v) (hl : l.IsChain (P.SplitStep s))
    (hlS : ∀ w ∈ l, P.nodeVertex w ∈ S) (hlen : l.length ≤ K) :
    ∃ m : List V, m.head? = some (sideValue f r u) ∧ m.getLast? = some (sideValue f r v) ∧
      m.IsChain (FlatStep F X) ∧ m.length ≤ 60 * (B + 1) * (K + 1) ∧
      MovesWithin F (60 * (B + 1) * (K + 1)) m
        (sideTrack f r τ u ++ (π (P.nodeVertex u) (P.nodeVertex v) ++
          (sideTrack f r τ v).reverse)) := by
  obtain ⟨m, hm₀, hm₁, hm, hmlen, hmove⟩ := IsShortcut.exists_walk_map (p := id)
    (r := sideValue f r) (B := 3 * B + 2) hπ
    (fun u => (h.isTrack_node hX hedge u).mono (by omega))
    (fun u v e => h.split hX hedge hrefl hrev e) hu hv hl
  have hclique := hπ.moves_of_clique hS (w := l.map P.nodeVertex) (a := P.nodeVertex u)
    (b := P.nodeVertex v) (by rw [List.head?_map, hu]; rfl) (by rw [List.getLast?_map, hv]; rfl)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hlS y hy)
  have hmove' : MovesWithin F _ m _ := (by simpa using hmove : MovesWithin F _ m _).trans
    ((hclique.append_right (sideTrack f r τ v).reverse).append_left (sideTrack f r τ u))
  refine ⟨m, hm₀, hm₁, hm, hmlen.trans ?_, hmove'.mono ?_⟩
  · nlinarith [Nat.mul_le_mul_left (3 * B + 2) hlen]
  · simp only [List.length_map]
    nlinarith [Nat.mul_le_mul_left (5 * (3 * B + 2) + 5) hlen, Nat.mul_le_mul_right (B + 1) hlen]

/-- **A walk of points in a filled set** goes to a walk in the marked surface, whose two sides
move to the walk of the end vertices between the tracks of their sides. -/
theorem exists_slideWalk_in {p q : Point P.count} {l : List (Point P.count)}
    (hp : l.head? = some p) (hq : l.getLast? = some q) (hl : l.IsChain P.SurfaceStep)
    (hlS : ∀ w ∈ l, pointVertex w ∈ S) (hlen : l.length ≤ K) :
    ∃ (k : ℕ) (m m' : List V), k ≤ 60 * (B + 1) * (K + 1) ∧ SlideWalk F X (r p) (r q) k m m' ∧
      MovesWithin F (60 * (B + 1) * (K + 1)) m
        (sideTrack f r τ (.inl (p, false)) ++ (π (pointVertex p) (pointVertex q) ++
          (sideTrack f r τ (.inl (q, false))).reverse)) ∧
      MovesWithin F (60 * (B + 1) * (K + 1)) m'
        (sideTrack f r τ (.inl (p, true)) ++ (π (pointVertex p) (pointVertex q) ++
          (sideTrack f r τ (.inl (q, true))).reverse)) := by
  obtain ⟨z, hz₀, hz₁, hz, hzlen, hzmove⟩ := IsShortcut.exists_walk_map (p := Prod.fst)
    (r := r) (B := B) hπ h.track h.surface hp hq hl
  have hclique := hπ.moves_of_clique hS (w := l.map pointVertex) (a := pointVertex p)
    (b := pointVertex q) (by rw [List.head?_map, hp]; rfl) (by rw [List.getLast?_map, hq]; rfl)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hlS y hy)
  have hfst := hzmove.trans ((hclique.append_right (τ q).reverse).append_left (τ p))
  have hwalk := exists_slideWalk_of_chain hz₀ hz₁ hz (h.cross p).1
  have h₁ := (hwalk.swap hX).moves_left hX hedge
  have h₂ := hfst.congr [(r p).2] [(r q).2]
  simp only [Prod.fst_swap, List.cons_append, List.nil_append] at h₁ h₂
  have hsnd := h₁.trans h₂
  have hb : B * l.length ≤ B * K := Nat.mul_le_mul_left B hlen
  refine ⟨z.length - 1, z.map Prod.fst, z.map Prod.snd, ?_, hwalk, hfst.mono ?_,
    (by simpa [sideTrack] using hsnd : MovesWithin F _ (z.map Prod.snd) _).mono ?_⟩
  · refine le_trans (show z.length - 1 ≤ B * l.length by omega) ?_
    nlinarith
  all_goals
    simp only [List.length_map] at *
    have : z.length - 1 ≤ B * K := by omega
    nlinarith [Nat.mul_le_mul_left (5 * B + 5) hlen, Nat.mul_le_mul_right (B + 1) hlen]

omit hX hedge hS in
/-- **The two sides of a point** are joined through its track and back. -/
theorem moves_two_sides (p : Point P.count) (b : Bool) :
    MovesWithin F (8 * (B + 1))
      [sideValue f r (.inl (p, b)), sideValue f r (.inl (p, !b))]
      (sideTrack f r τ (.inl (p, b)) ++ (π (pointVertex p) (pointVertex p) ++
        (sideTrack f r τ (.inl (p, !b))).reverse)) := by
  rw [hπ.self]
  have hback : MovesWithin F (1 + 2 * B) (τ p ++ ([f (pointVertex p)] ++ (τ p).reverse))
      [(r p).1] :=
    ((MovesWithin.repeat_join (F := F) (h.track p).last (τ p).reverse).symm).trans
      (h.track p).moves_append_reverse
  cases b
  · simpa [sideTrack, sideValue, List.append_assoc] using
      (hback.congr [] [(r p).2]).symm.mono (show 1 + 2 * B ≤ 8 * (B + 1) by omega)
  · simpa [sideTrack, sideValue, List.append_assoc] using
      (hback.congr [(r p).2] []).symm.mono (show 1 + 2 * B ≤ 8 * (B + 1) by omega)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsSplitMap
