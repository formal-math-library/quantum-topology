/-
Linked triangulations in the middle of a sweep of a vertex.
-/
import Canon.Lemmas.SpineCalculus.Moves.LinkedIsotopy
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Cells

/-!
# States of a sweep

A linked triangulation is a state of the sweep of `v` by `w` at the set `X` of the star of `v` when
its tetrahedra are those of `v` split along `X`: the same corners, glued sides in one face, the same
maps on untouched tetrahedra and on the sides opposite `w`, and the given edges in the link. Then
two sides in one face are glued, which finds the tetrahedra of the next flip.

## Main definitions

* `SpineCalculus.roleEdge`: the name of an edge of a split tetrahedron.
* `SpineCalculus.SweepState`: a state of the sweep.

## Main results

* `SpineCalculus.SweepState.neighbourSide_eq`: sides in one face are glued.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {v w : M}
  {X : Finset T.Tet}

/-- An edge after the split: an old edge, the copy at `w` of an edge at `v`, or the edge between
`v` and `w`. -/
abbrev SplitEdge (T : GluedTetrahedra M) : Type :=
  (T.Edge × Bool) ⊕ Unit

open Classical in
/-- The edge between two vertices of a split tetrahedron. -/
def roleEdge : SplitRole hT v X → Fin 4 → Fin 4 → SplitEdge T
  | .inl u, a, b => .inl (edgeOf T u.1 a b, false)
  | .inr (.inl u), a, b =>
    .inl (edgeOf T u.1 a b, decide (cornerPoint hT u.1 a = v ∨ cornerPoint hT u.1 b = v))
  | .inr (.inr f), a, b =>
    if a = (T.side (f.1, false)).2 then
      if b = coneIndex hT v f.2.1 then .inr ()
      else .inl (edgeOf T (T.side (f.1, false)).1 (coneIndex hT v f.2.1) b, true)
    else if b = (T.side (f.1, false)).2 then
      if a = coneIndex hT v f.2.1 then .inr ()
      else .inl (edgeOf T (T.side (f.1, false)).1 (coneIndex hT v f.2.1) a, true)
    else .inl (edgeOf T (T.side (f.1, false)).1 a b, false)

variable (hT v w X) in
/-- A linked triangulation in the middle of the sweep of `v` by `w`: the tetrahedra of the split
along `X`, with the edges named in `L` as the link. -/
structure SweepState (L : Set (SplitEdge T)) (Y : LinkedTriangulation M) where
  /-- The tetrahedron of the split that each one is. -/
  role : Y.tri.Tet ≃ SplitRole hT v X
  /-- The names of its vertices there. -/
  num : Y.tri.Tet → Equiv.Perm (Fin 4)
  corner_eq : ∀ t a, cornerPoint Y.quasiRegular t a = roleCorner w (role t) (num t a)
  cell_eq : ∀ t a, roleCell (role (Y.tri.neighbourSide t a).1)
      (num (Y.tri.neighbourSide t a).1 (Y.tri.neighbourSide t a).2) =
    roleCell (role t) (num t a)
  map_old : ∀ t u, role t = .inl u → ∀ x,
    Y.tri.tetrahedronMap t (simplexPoint Y.quasiRegular t x) =
      T.tetrahedronMap u.1 (simplexPoint hT u.1 (renamePoint (num t) x))
  map_base : ∀ t u, role t = .inr (.inl u) → ∀ a, cornerPoint hT u.1 (num t a) = v →
    ∀ x : stdSimplex ℝ (Fin 4), x.1 a = 0 →
      Y.tri.tetrahedronMap t (simplexPoint Y.quasiRegular t x) =
        T.tetrahedronMap u.1 (simplexPoint hT u.1 (renamePoint (num t) x))
  link_iff : ∀ t a b, a ≠ b →
    (edgeOf Y.tri t a b ∈ Y.linkEdges ↔ roleEdge (role t) (num t a) (num t b) ∈ L)

namespace SweepState

variable {L : Set (SplitEdge T)} {Y : LinkedTriangulation M}

open Classical in
/-- If at most two faces of the cut contain each edge at `v`, two sides in one face are glued. -/
theorem neighbourSide_eq (S : SweepState hT v w X L Y)
    (hdeg : ∀ e : T.Edge, (univ.filter fun f => IsEdgeOfCut hT v X e f).card ≤ 2)
    {t t' : Y.tri.Tet} {a a' : Fin 4} (hne : (t, a) ≠ (t', a'))
    (h : roleCell (S.role t') (S.num t' a') = roleCell (S.role t) (S.num t a)) :
    Y.tri.neighbourSide t a = (t', a') := by
  have inj : ∀ {z z' : Y.tri.Tet × Fin 4},
      (S.role z.1, S.num z.1 z.2) = (S.role z'.1, S.num z'.1 z'.2) → z = z' := fun {z z'} hz => by
    obtain ⟨t₁, a₁⟩ := z
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
    obtain rfl : t₁ = z'.1 := S.role.injective h1
    exact Prod.ext rfl ((S.num z'.1).injective h2)
  rcases roleCell_pair hdeg (z₁ := (S.role t, S.num t a))
      (z₂ := (S.role (Y.tri.neighbourSide t a).1,
        S.num (Y.tri.neighbourSide t a).1 (Y.tri.neighbourSide t a).2))
      (z₃ := (S.role t', S.num t' a')) (S.cell_eq t a) h with h | h | h
  · exact absurd (inj (z := (t, a)) h).symm (Y.tri.neighbourSide_ne t a)
  · exact absurd (inj (z := (t, a)) (z' := (t', a')) h) hne
  · exact inj (z := Y.tri.neighbourSide t a) (z' := (t', a')) h

/-- The gluing is the one that keeps the points of the vertices. -/
theorem gluingPerm_eq (S : SweepState hT v w X L Y) {t : Y.tri.Tet} {a b c : Fin 4} (hb : b ≠ a)
    (h : roleCorner w (S.role (Y.tri.neighbourSide t a).1) (S.num (Y.tri.neighbourSide t a).1 c) =
      roleCorner w (S.role t) (S.num t b)) :
    Y.tri.gluingPerm t a b = c := by
  refine cornerPoint_injective Y.quasiRegular (Y.tri.neighbourSide t a).1 ?_
  rw [cornerPoint_neighbourSide Y.quasiRegular hb, S.corner_eq, S.corner_eq, h]

end SweepState

end SpineCalculus
