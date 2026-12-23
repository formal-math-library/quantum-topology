/-
A disc that is cut by a tree with two branch points.
-/
import Canon.Lemmas.Links3.Surface.SidePairing
import Canon.Published3.Surface.FlagSurfaceBoundary
import Mathlib.Data.Fin.VecNotation

/-!
# A disc with a tree

* `Published3.FlagSurface.DiscWithTree.disc`: a disc that is cut into four faces by a tree with two
  branch points.

The vertices `0, 1, 2, 3` are on the boundary and the vertices `4` and `5` inside the disc.  The
edges `0` and `1` lead from the vertices `0` and `1` to `4`, the edges `2` and `3` from the vertices
`2` and `3` to `5`, and the edge `4` joins `4` to `5`.  The edges `5, 6, 7, 8` make up the boundary.

This file contains lemmas and auxiliary definitions only.
-/

namespace Published3.FlagSurface.DiscWithTree

/-- The next side of the same face; the faces have the sides `0` to `2`, `3` to `6`, `7` to `9` and
`10` to `13`. -/
def next : Equiv.Perm (Fin 14) :=
  ⟨![1, 2, 0, 4, 5, 6, 3, 8, 9, 7, 11, 12, 13, 10],
    ![2, 0, 1, 6, 3, 4, 5, 9, 7, 8, 13, 10, 11, 12], by decide, by decide⟩

/-- The sides that are glued. -/
def mate : Equiv.Perm (Fin 14) :=
  ⟨![12, 1, 3, 2, 4, 7, 13, 5, 8, 10, 9, 11, 0, 6], ![12, 1, 3, 2, 4, 7, 13, 5, 8, 10, 9, 11, 0, 6],
    by decide, by decide⟩

/-- A disc that is cut into four faces by a tree. -/
def disc : FlagSurface (Fin 14 × Bool) :=
  ofSides next mate (by decide)

/-- The number of the vertex of a flag. -/
def vertex (x : Fin 14 × Bool) : Fin 6 :=
  ![4, 0, 1, 4, 1, 2, 5, 5, 2, 3, 5, 3, 0, 4] (if x.2 then next x.1 else x.1)

/-- The number of the edge of a flag. -/
def edge (x : Fin 14 × Bool) : Fin 9 :=
  ![0, 5, 1, 1, 6, 2, 4, 2, 7, 3, 3, 8, 0, 4] x.1

theorem cellOf_zero_eq_iff (x y : Fin 14 × Bool) :
    disc.cellOf 0 x = disc.cellOf 0 y ↔ vertex x = vertex y :=
  cellOf_eq_iff_of_turn (s := sideSwitch next mate) (fun _ _ => rfl) 1 2 (by decide) (by decide)
    (by decide) vertex
    ![(1, false), (2, false), (5, false), (9, false), (0, false), (6, false)] (by decide) 7
    (by decide +kernel)

theorem cellOf_one_eq_iff (x y : Fin 14 × Bool) :
    disc.cellOf 1 x = disc.cellOf 1 y ↔ edge x = edge y :=
  cellOf_eq_iff_of_turn (s := sideSwitch next mate) (fun _ _ => rfl) 0 2 (by decide) (by decide)
    (by decide) edge
    ![(0, false), (2, false), (5, false), (9, false), (6, false), (1, false), (4, false),
      (8, false), (11, false)] (by decide) 3 (by decide +kernel)

/-- The edges with numbers in `Q`. -/
def edges (Q : Finset (Fin 9)) : Set (disc.Cell 1) :=
  {c | ∃ x, disc.cellOf 1 x = c ∧ edge x ∈ Q}

theorem mem_edges {Q : Finset (Fin 9)} {x : Fin 14 × Bool} :
    disc.cellOf 1 x ∈ edges Q ↔ edge x ∈ Q :=
  ⟨fun ⟨y, hy, h⟩ => (cellOf_one_eq_iff y x).1 hy ▸ h, fun h => ⟨x, rfl, h⟩⟩

theorem ncard_edges (Q : Finset (Fin 9)) : (edges Q).ncard = Q.card :=
  (ncard_cell_of_name (S := disc) (by decide : Function.Surjective edge) cellOf_one_eq_iff
    (q := (· ∈ Q)) fun _ => mem_edges).trans (Set.ncard_coe_finset Q)

theorem ncard_vertices {p : disc.Cell 0 → Prop} {q : Fin 6 → Prop} [DecidablePred q]
    (h : ∀ x, p (disc.cellOf 0 x) ↔ q (vertex x)) : {v | p v}.ncard = (Finset.univ.filter q).card :=
  (ncard_cell_of_name (by decide : Function.Surjective vertex) cellOf_zero_eq_iff h).trans <| by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]

theorem subsingleton_vertices_iff {p : disc.Cell 0 → Prop} {q : Fin 6 → Prop}
    (h : ∀ x, p (disc.cellOf 0 x) ↔ q (vertex x)) :
    {v | p v}.Subsingleton ↔ ∀ n m, q n → q m → n = m := by
  have hs : Function.Surjective vertex := by decide
  constructor
  · intro hp n m hn hm
    obtain ⟨x, rfl⟩ := hs n
    obtain ⟨y, rfl⟩ := hs m
    exact (cellOf_zero_eq_iff x y).1 (hp ((h x).2 hn) ((h y).2 hm))
  · intro hq v hv w hw
    obtain ⟨x, rfl⟩ := disc.cellOf_surjective 0 v
    obtain ⟨y, rfl⟩ := disc.cellOf_surjective 0 w
    exact (cellOf_zero_eq_iff x y).2 (hq _ _ ((h x).1 hv) ((h y).1 hw))

theorem mem_boundary {x : Fin 14 × Bool} : x ∈ disc.boundary ↔ 5 ≤ edge x := by
  change sideSwitch next mate 2 x = x ↔ _
  revert x
  decide

theorem forall_boundary_ne_iff {x : Fin 14 × Bool} :
    (∀ y ∈ disc.boundary, disc.cellOf 0 y ≠ disc.cellOf 0 x) ↔ 4 ≤ vertex x := by
  simp only [mem_boundary, Ne, cellOf_zero_eq_iff]
  revert x
  decide +kernel

/-- The number of ends that the edges with numbers in `Q` have at the vertex `n`. -/
def ends (Q : Finset (Fin 9)) (n : Fin 6) : ℕ :=
  ((Finset.univ.filter fun x => vertex x = n ∧ edge x ∈ Q).image fun x =>
    ({x, sideSwitch next mate 2 x} : Finset _)).card

theorem ncard_ends (Q : Finset (Fin 9)) (x : Fin 14 × Bool) :
    ((fun y => ({y, disc.switch 2 y} : Set _)) ''
      {y | disc.cellOf 0 y = disc.cellOf 0 x ∧ disc.cellOf 1 y ∈ edges Q}).ncard =
        ends Q (vertex x) := by
  simp only [cellOf_zero_eq_iff, mem_edges]
  exact ncard_image_pair (sideSwitch next mate 2) _

/-- A graph is connected if all of its edges touch one of them. -/
theorem subsingleton_of_touch {Q : Finset (Fin 9)} {e : Fin 9} (he : e ∈ Q)
    (h : ∀ x, edge x ∈ Q → ∃ y z, edge y = edge x ∧ vertex y = vertex z ∧ edge z = e) :
    Subsingleton (Quot fun x y : {x // disc.cellOf 1 x ∈ edges Q} =>
      disc.cellOf 0 x.1 = disc.cellOf 0 y.1 ∨ disc.cellOf 1 x.1 = disc.cellOf 1 y.1) := by
  let r (x y : {x // disc.cellOf 1 x ∈ edges Q}) : Prop :=
    disc.cellOf 0 x.1 = disc.cellOf 0 y.1 ∨ disc.cellOf 1 x.1 = disc.cellOf 1 y.1
  have hv : ∀ x y, vertex x.1 = vertex y.1 → Quot.mk r x = Quot.mk r y := fun x y h =>
    Quot.sound (Or.inl ((cellOf_zero_eq_iff _ _).2 h))
  have he' : ∀ x y, edge x.1 = edge y.1 → Quot.mk r x = Quot.mk r y := fun x y h =>
    Quot.sound (Or.inr ((cellOf_one_eq_iff _ _).2 h))
  have key : ∀ x, ∃ z, edge z.1 = e ∧ Quot.mk r x = Quot.mk r z := fun x => by
    obtain ⟨y, z, hy, hyz, hz⟩ := h x (mem_edges.1 x.2)
    exact ⟨⟨z, mem_edges.2 (hz ▸ he)⟩, hz,
      (he' x ⟨y, mem_edges.2 (hy ▸ mem_edges.1 x.2)⟩ hy.symm).trans (hv _ _ hyz)⟩
  refine ⟨?_⟩
  rintro ⟨x⟩ ⟨y⟩
  obtain ⟨z, hz, hxz⟩ := key x
  obtain ⟨w, hw, hyw⟩ := key y
  exact hxz.trans ((he' z w (hz.trans hw.symm)).trans hyw.symm)

end Published3.FlagSurface.DiscWithTree
