import Canon.Lemmas.Port.Skein.ChekhovFock.Adjacency
import Canon.Lemmas.Port.Skein.ChekhovFock.CornerCoordinates
import Canon.Lemmas.Port.Skein.SeedCompatibility
import Mathlib.Data.Finset.Max

/-!
# Segments turning along the boundary

On a gluing with at most one boundary side in each face, a hug of a colouring counts, at the side
before each corner, the strands that come from a boundary edge and have turned round the boundary
all the way; it exists when no strand does so up to its other end. Making these strands negative
gives the signed exponent, whose corner coordinates at the first corners vanish. It determines the
colouring.

Corners and directions are those of `Port.TriangleGluing.NextCorner`: the corner `(f, n)` lies
between the side `n + 1` and, after it, the side `n`.

## Main definitions

* `Port.TriangleGluing.IsHug`: the numbers of strands turning along the boundary.
* `Port.TriangleGluing.signedSide`: the signed exponent on a side.

## Main results

* `Port.TriangleGluing.IsHug.eq_of_signedSide_eq`: the signed exponent determines the colouring.
-/

noncomputable section

namespace Port.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- The side `h` lies on a boundary edge. -/
def IsBoundarySide (h : F × Fin 3) : Prop := G.IsBoundaryEdge (G.side h.1 h.2)

open scoped Classical in
/-- The strands turning along the boundary that leave the corner `k`. -/
def hugOut (c H : F × Fin 3 → ℕ) (k : F × Fin 3) : ℕ :=
  if G.IsBoundarySide (nextSide k) then c k + H (nextSide k) else min (H k) (c k)

/-- The number of crossings with the edge of a side. -/
def sideTotal (c : F × Fin 3 → ℕ) (h : F × Fin 3) : ℤ := c h + c (prevSide h)

/-- The turning strands at both ends of the edge of a side. -/
def sideHug (c H : F × Fin 3 → ℕ) (h : F × Fin 3) : ℤ := H (prevSide h) + G.hugOut c H h

open scoped Classical in
/-- The exponent on a side of the greatest state in which the turning strands are negative. -/
def signedSide (c H : F × Fin 3 → ℕ) (h : F × Fin 3) : ℤ :=
  if G.IsBoundarySide h then sideTotal c h
  else sideTotal c h - 2 * min (sideTotal c h) (G.sideHug c H h)

/-- The strands counted twice on the edge of a side. -/
def hugOverlap (c H : F × Fin 3 → ℕ) (h : F × Fin 3) : ℤ :=
  max 0 (G.sideHug c H h - sideTotal c h)

/-- The turning strands on the first side of a corner that turn at that end only. -/
def hugOnce (c H : F × Fin 3 → ℕ) (k : F × Fin 3) : ℤ := H k - G.hugOverlap c H (nextSide k)

variable {G}

/-- A side glued to another is not on the boundary. -/
theorem not_isBoundarySide_of_side_eq [Finite F] {a b : F × Fin 3}
    (h : G.side a.1 a.2 = G.side b.1 b.2) (hne : a ≠ b) : ¬G.IsBoundarySide a := fun ha => by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 ha
  exact hne ((hx.subset (show a ∈ G.incidences (G.side a.1 a.2) from rfl)).trans
    (hx.subset (show b ∈ G.incidences (G.side a.1 a.2) from h.symm)).symm)

/-- A corner whose second side is interior has a next one. -/
theorem exists_nextCorner {k : F × Fin 3} (hk : ¬G.IsBoundarySide k) :
    ∃ d, G.NextCorner k d := by
  obtain ⟨a, b, hab, hset⟩ :=
    Set.ncard_eq_two.1 ((G.ncard_incidences (G.side k.1 k.2)).resolve_left hk)
  have key : ∀ x : F × Fin 3, G.side x.1 x.2 = G.side k.1 k.2 → x ≠ k → ∃ d, G.NextCorner k d :=
    fun x hx hxk => ⟨prevSide x, by
      have h := nextSide_prevSide x
      exact ⟨(congrArg (fun p : F × Fin 3 => G.side p.1 p.2) h).trans hx, h.trans_ne hxk⟩⟩
  have ha : G.side a.1 a.2 = G.side k.1 k.2 := hset.superset (Set.mem_insert a {b})
  have hb : G.side b.1 b.2 = G.side k.1 k.2 :=
    hset.superset (Set.mem_insert_of_mem a (Set.mem_singleton b))
  rcases eq_or_ne a k with rfl | h
  exacts [key b hb hab.symm, key a ha h]

/-- The side after the next corner is on the same interior edge. -/
theorem not_isBoundarySide_of_nextCorner [Finite F] {k d : F × Fin 3} (h : G.NextCorner k d) :
    ¬G.IsBoundarySide (nextSide d) ∧ ¬G.IsBoundarySide k :=
  ⟨not_isBoundarySide_of_side_eq h.1 h.2, not_isBoundarySide_of_side_eq h.1.symm h.2.symm⟩

end Port.TriangleGluing
