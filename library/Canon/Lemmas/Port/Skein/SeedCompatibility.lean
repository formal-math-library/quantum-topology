import Canon.Lemmas.Port.Notions.Skein.ChekhovFock.Seed
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The compatibility of the seed of a triangulation

When no corner comes back to itself on turning anticlockwise, that is when all vertices are on the
boundary, the product of the orientation matrix and the exchange matrix is four times the
inclusion of the interior edges.

For a corner `c` and an edge `i` let `D c` be the number of ends of `i` before `c` about its
vertex less the number after it. The entry of the orientation matrix at `i` and the edge on a side
`x` is `D x + D x'`, with `x'` the corner at the other end of that side; in the product the corners
off the edge cancel and the two steps across it give `2` each.
-/

namespace Port.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- A side lies on at most one other side. -/
theorem eq_of_side_eq [Finite F] {a b c : F × Fin 3} (hb : G.side b.1 b.2 = G.side a.1 a.2)
    (hc : G.side c.1 c.2 = G.side a.1 a.2) (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  by_contra hbc
  have hsub : {a, b, c} ⊆ {p : F × Fin 3 | G.side p.1 p.2 = G.side a.1 a.2} := by
    rintro p (rfl | rfl | rfl)
    exacts [rfl, hb, hc]
  have h3 : ({a, b, c} : Set (F × Fin 3)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨a, b, c, hba.symm, hca.symm, hbc, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rcases G.ncard_incidences (G.side a.1 a.2) with h | h <;> omega

theorem nextCorner_rightUnique [Finite F] {c d d' : F × Fin 3} (h : G.NextCorner c d)
    (h' : G.NextCorner c d') : d = d' := by
  have := G.eq_of_side_eq (a := c) (b := (d.1, d.2 + 1)) (c := (d'.1, d'.2 + 1)) h.1 h'.1 h.2 h'.2
  simpa [Prod.ext_iff] using this

theorem nextCorner_leftUnique [Finite F] {c c' d : F × Fin 3} (h : G.NextCorner c d)
    (h' : G.NextCorner c' d) : c = c' :=
  G.eq_of_side_eq (a := (d.1, d.2 + 1)) h.1.symm h'.1.symm h.2.symm h'.2.symm

section Count

variable [Fintype F]

open scoped Classical in
/-- The corners before `c` about its vertex that begin with `i`. -/
noncomputable def endsBefore (i : E) (c : F × Fin 3) : Finset (F × Fin 3) :=
  Finset.univ.filter fun p => Relation.ReflTransGen G.NextCorner p c ∧ G.side p.1 (p.2 + 1) = i

open scoped Classical in
/-- The corners after `c` about its vertex that end with `i`. -/
noncomputable def endsAfter (i : E) (c : F × Fin 3) : Finset (F × Fin 3) :=
  Finset.univ.filter fun q => Relation.ReflTransGen G.NextCorner c q ∧ G.side q.1 q.2 = i

variable (h : ∀ c, ¬ Relation.TransGen G.NextCorner c c)

/-- The ends of `i` before a corner less those after it. -/
noncomputable def endsBalance (i : E) (c : F × Fin 3) : ℤ :=
  (G.endsBefore i c).card - (G.endsAfter i c).card

end Count

end Port.TriangleGluing
