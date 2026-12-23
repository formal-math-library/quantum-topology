import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Regions

/-!
# The surfaces over a layout, cut along the drawing

The triangles over a layout, each corner taken with the drawn side that precedes it round its
lattice point, form a set of triangles which is cut open along the drawing and along the vertical
segments at the crossings. Every edge lies in one or two of them, and those in one are the cut
ones: the copies of the drawn sides and of the vertical segments.

## Main definitions

* `Canon.UnorientedDiagram.Layout.cutTriangles`: the triangles cut open.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.degree_hubEdge`,
  `Canon.UnorientedDiagram.Layout.IsValid.degree_sideEdge`,
  `Canon.UnorientedDiagram.Layout.IsValid.degree_verticalEdge`: the degrees of the edges.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset TriangleSurface

variable {D : UnorientedDiagram} (P : D.Layout)

open Classical in
/-- The drawn side that precedes a quadrant at a lattice point clockwise, itself allowed. -/
def tag (v : ℤ × ℤ) (q : Fin 4) : Fin 4 :=
  if P.IsSide v q then q else if P.IsSide v (q - 1) then q - 1
  else if P.IsSide v (q - 2) then q - 2 else if P.IsSide v (q - 3) then q - 3 else 0

/-- The copy of a corner in the quadrant `q` at a point, seen from the direction `d`. -/
def cutCorner (v : ℤ × ℤ) (q d : Fin 4) : Spot D × Fin 4 := (P.spotAt v d, P.tag v q)

/-- The middle vertex of a square, cut open. -/
def cutHub (D : UnorientedDiagram) (s : ℤ × ℤ) : Spot D × Fin 4 := (hub D s, 0)

/-- The corner at which the side of a cell starts. -/
def firstCorner (a : (ℤ × ℤ) × Fin 4) : Spot D × Fin 4 :=
  P.cutCorner (cornerPoint a.1 a.2) a.2 a.2

/-- The corner at which the side of a cell ends. -/
def secondCorner (a : (ℤ × ℤ) × Fin 4) : Spot D × Fin 4 :=
  P.cutCorner (cornerPoint a.1 (a.2 + 1)) (a.2 + 1) (a.2 + 2)

/-- A triangle on the side of a square, cut open. -/
def cutTriangle (a : (ℤ × ℤ) × Fin 4) : Finset (Spot D × Fin 4) :=
  {cutHub D a.1, P.firstCorner a, P.secondCorner a}

/-- The vertical triangle in a quadrant, cut open. -/
def cutWall (k : Fin D.numCrossings × Fin 4) : Finset (Spot D × Fin 4) :=
  {cutHub D (squareAt (P.crossingPoint k.1) k.2), (.over k.1, k.2), (.under k.1, k.2)}

/-- All triangles, cut open. -/
def cutTriangles : Finset (Finset (Spot D × Fin 4)) :=
  (cells D).image P.cutTriangle ∪ univ.image P.cutWall

/-- The lattice point under a vertex other than a middle one. -/
def spotFoot : Spot D → ℤ × ℤ
  | .point v => v
  | .over c => P.crossingPoint c
  | .under c => P.crossingPoint c
  | .centre s => s
  | .apex => 0

/-- A vertex is a middle one. -/
def Spot.IsHub : Spot D → Prop
  | .centre _ => True
  | .apex => True
  | _ => False

variable {P}

/-- The point of a square at a corner. -/
theorem squareAt_cornerPoint (s : ℤ × ℤ) (q : Fin 4) : squareAt (cornerPoint s q) q = s := by
  simp [squareAt, cornerPoint]

/-- The corner of the square in a quadrant. -/
theorem cornerPoint_squareAt (v : ℤ × ℤ) (q : Fin 4) : cornerPoint (squareAt v q) q = v := by
  simp [squareAt, cornerPoint]

/-- The sides of a square go anticlockwise from corner to corner. -/
theorem cornerPoint_add_one (s : ℤ × ℤ) (q : Fin 4) :
    cornerPoint s (q + 1) = cornerPoint s q + axisVector q := by
  fin_cases q <;> simp [cornerPoint, axisVector, Prod.ext_iff]

/-- A square has four corners. -/
theorem cornerPoint_injective (s : ℤ × ℤ) : Function.Injective (cornerPoint s) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [cornerPoint, Prod.ext_iff] at h ⊢

/-- A vertex over a lattice point has its foot there. -/
theorem spotFoot_spotAt (v : ℤ × ℤ) (d : Fin 4) : P.spotFoot (P.spotAt v d) = v := by
  unfold spotAt
  split_ifs with h h'
  · exact h.choose_spec.symm
  · exact h.choose_spec.symm
  · rfl

/-- The vertices at lattice points are no middle ones. -/
theorem not_isHub_spotAt (v : ℤ × ℤ) (d : Fin 4) : ¬(P.spotAt v d).IsHub := by
  unfold spotAt
  split_ifs <;> exact id

/-- Middle vertices are middle ones. -/
theorem isHub_hub (s : ℤ × ℤ) : (hub D s).IsHub := by
  unfold hub
  split_ifs <;> exact trivial

/-- Off the crossings the direction does not matter. -/
theorem spotAt_of_forall_ne {v : ℤ × ℤ} (h : ∀ c, v ≠ P.crossingPoint c) (d : Fin 4) :
    P.spotAt v d = .point v :=
  dif_neg fun ⟨c, hc⟩ => h c hc

/-- A middle vertex is no other one. -/
theorem cutHub_ne (s : ℤ × ℤ) {x : Spot D × Fin 4} (hx : ¬x.1.IsHub) : cutHub D s ≠ x :=
  fun e => hx (e ▸ isHub_hub s)

/-- A middle vertex is no corner. -/
theorem cutHub_ne_cutCorner (s v : ℤ × ℤ) (q d : Fin 4) : cutHub D s ≠ P.cutCorner v q d :=
  cutHub_ne s (not_isHub_spotAt v d)

/-- The two middle vertices are told apart. -/
theorem hub_eq_hub {s t : ℤ × ℤ} (hs : s ∈ box D) (h : hub D t = hub D s) : t = s := by
  rw [hub, hub, if_pos hs] at h
  split_ifs at h
  exact Spot.centre.inj h

/-- At a point on the drawing every quadrant names a drawn side. -/
theorem isSide_tag {v : ℤ × ℤ} {q : Fin 4} (h : ∃ d, P.IsSide v d) :
    P.IsSide v (P.tag v q) := by
  obtain ⟨d, hd⟩ := h
  simp only [tag]
  split_ifs with h0 h1 h2 h3 <;> try assumption
  exfalso
  rcases (show d = q ∨ d = q - 1 ∨ d = q - 2 ∨ d = q - 3 by omega) with e | e | e | e <;>
    subst e <;> contradiction

/-- A quadrant that begins with a drawn side names it. -/
theorem tag_of_isSide {v : ℤ × ℤ} {q : Fin 4} (h : P.IsSide v q) : P.tag v q = q := if_pos h

/-- Across a side that is not drawn the name stays. -/
theorem tag_sub_one {v : ℤ × ℤ} {q : Fin 4} (h : ¬P.IsSide v q) :
    P.tag v (q - 1) = P.tag v q := by
  have e1 : q - 1 - 1 = q - 2 := by omega
  have e2 : q - 1 - 2 = q - 3 := by omega
  have e3 : q - 1 - 3 = q := by omega
  unfold tag
  rw [e1, e2, e3]
  simp only [h, if_false]

/-- A drawn side separates two names, unless no other side is drawn there. -/
theorem tag_sub_one_ne {v : ℤ × ℤ} {q d : Fin 4} (h : P.IsSide v q) (hd : P.IsSide v d)
    (hne : d ≠ q) : P.tag v (q - 1) ≠ P.tag v q := by
  rw [tag_of_isSide h]
  simp only [tag]
  split_ifs with h1 h2 h3 h4
  all_goals first
    | omega
    | (exfalso
       rcases (show d = q - 1 ∨ d = q - 1 - 1 ∨ d = q - 1 - 2 by omega) with e | e | e <;>
         subst e <;> contradiction)

/-- The cells are the sides of the squares of the box, and those of the squares next to it on
their sides at its border. -/
theorem mem_cells {a : (ℤ × ℤ) × Fin 4} : a ∈ cells D ↔
    a.1 ∈ box D ∨ squareAt (cornerPoint a.1 a.2) (a.2 - 1) ∈ box D := by
  obtain ⟨⟨x, y⟩, j⟩ := a
  simp only [cells, mem_filter, mem_map_equiv, Equiv.symm_symm, Equiv.prodAssoc_apply,
    mem_product, mem_Ico, mem_univ, and_true, and_iff_right_iff_imp]
  intro h
  fin_cases j <;> simp [box, squareAt, cornerPoint] at h ⊢ <;> omega

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- Drawn sides stay well inside the box. -/
theorem isSide_bounds {v : ℤ × ℤ} {d : Fin 4} (h : P.IsSide v d) :
    -2 ≤ v.1 ∧ v.1 ≤ 20 * D.numCrossings ∧ -2 ≤ v.2 ∧ v.2 ≤ 20 * D.numCrossings := by
  have hx : ∀ x : Fin D.numCrossings × Fin 4, 0 ≤ P.abscissa x ∧
      P.abscissa x ≤ 16 * (D.numCrossings : ℤ) - 4 ∧ -2 ≤ P.bottom x ∧
      P.top x ≤ 20 * (D.numCrossings : ℤ) - 4 ∧ P.bottom x + 4 ≤ P.top x := fun x => by
    have h1 := hP.column_lt x
    have h2 := hP.cap_lt x
    have h3 := hP.bottom_lt_top x
    rcases P.bottom_eq x with e | e <;> simp only [abscissa, top] at * <;> omega
  have hf : ∀ w, P.IsFlatSide w → -2 ≤ w.1 ∧ w.1 + 1 ≤ 20 * (D.numCrossings : ℤ) ∧
      -2 ≤ w.2 ∧ w.2 ≤ 20 * (D.numCrossings : ℤ) := by
    rintro w (⟨x, e, a, b⟩ | ⟨x, e, a, b⟩)
    · have := hx x; have := hx (D.opposite x); omega
    · have := hx x; have := hx (D.edge x); omega
  have hu : ∀ w, P.IsUpSide w → -2 ≤ w.1 ∧ w.1 ≤ 20 * (D.numCrossings : ℤ) ∧
      -2 ≤ w.2 ∧ w.2 + 1 ≤ 20 * (D.numCrossings : ℤ) := by
    rintro w ⟨x, e, a, b⟩
    have := hx x; omega
  fin_cases d
  · have := hf v h; omega
  · have := hu v h; omega
  · have := hf _ h; simp [axisVector] at this; omega
  · have := hu _ h; simp [axisVector] at this; omega

/-- Crossings lie well inside the box. -/
theorem crossingPoint_bounds (c : Fin D.numCrossings) :
    -2 ≤ (P.crossingPoint c).1 ∧ (P.crossingPoint c).1 ≤ 20 * D.numCrossings ∧
      -2 ≤ (P.crossingPoint c).2 ∧ (P.crossingPoint c).2 ≤ 20 * D.numCrossings :=
  hP.isSide_bounds (hP.isSide_crossingPoint c 0)

/-- The square of a quadrant at a crossing is in the box. -/
theorem squareAt_crossingPoint_mem (c : Fin D.numCrossings) (q : Fin 4) :
    squareAt (P.crossingPoint c) q ∈ box D := by
  have h := hP.crossingPoint_bounds c
  fin_cases q <;> simp [box, boxEnd, squareAt] <;> omega

/-- At a crossing a quadrant names its first side. -/
theorem tag_crossingPoint (c : Fin D.numCrossings) (q : Fin 4) :
    P.tag (P.crossingPoint c) q = q := tag_of_isSide (hP.isSide_crossingPoint c q)

/-- The vertex over a crossing in the direction of one of its slots. -/
theorem spotAt_crossingPoint (c : Fin D.numCrossings) (d : Fin 4) :
    P.spotAt (P.crossingPoint c) d =
      if ((P.first c + d + 2 : Fin 4) : ℕ) % 2 = 1 then .over c else .under c := by
  have h : ∃ c', P.crossingPoint c = P.crossingPoint c' := ⟨c, rfl⟩
  rw [spotAt, dif_pos h, hP.crossingPoint_injective h.choose_spec.symm]

/-- Neighbouring arms lead to different levels. -/
theorem spotAt_add_one_ne (c : Fin D.numCrossings) (d : Fin 4) :
    P.spotAt (P.crossingPoint c) (d + 1) ≠ P.spotAt (P.crossingPoint c) d := by
  rw [hP.spotAt_crossingPoint, hP.spotAt_crossingPoint]
  have : ∀ a d : Fin 4, ((a + (d + 1) + 2 : Fin 4) : ℕ) % 2 ≠ ((a + d + 2 : Fin 4) : ℕ) % 2 := by
    decide
  have := this (P.first c) d
  split_ifs <;> first | omega | (intro h; cases h)

omit hP in
/-- The three corners of a triangle differ. -/
theorem corners_ne (a : (ℤ × ℤ) × Fin 4) :
    cutHub D a.1 ≠ P.firstCorner a ∧ cutHub D a.1 ≠ P.secondCorner a ∧
      P.firstCorner a ≠ P.secondCorner a := by
  refine ⟨?_, ?_, ?_⟩
  · exact cutHub_ne_cutCorner _ _ _ _
  · exact cutHub_ne_cutCorner _ _ _ _
  · intro h
    have := congrArg (fun x => P.spotFoot x.1) h
    simp only [firstCorner, secondCorner, cutCorner, spotFoot_spotAt] at this
    exact absurd (cornerPoint_injective a.1 this) (by omega)

omit hP in
/-- A triangle with a middle vertex in the box and a given corner of that square. -/
private theorem eq_of_mem {a b : (ℤ × ℤ) × Fin 4} {q d : Fin 4} (ha : a.1 ∈ box D)
    (h : {cutHub D a.1, P.cutCorner (cornerPoint a.1 q) q d} ⊆ P.cutTriangle b) :
    b.1 = a.1 ∧ (b.2 = q ∨ b.2 + 1 = q) := by
  obtain ⟨h1, h2⟩ := insert_subset_iff.1 h
  simp only [cutTriangle, mem_insert, mem_singleton, singleton_subset_iff] at h1 h2
  have hs : b.1 = a.1 := by
    rcases h1 with h1 | h1 | h1
    · exact hub_eq_hub ha (congrArg Prod.fst h1).symm
    · exact absurd h1 (cutHub_ne_cutCorner _ _ _ _)
    · exact absurd h1 (cutHub_ne_cutCorner _ _ _ _)
  refine ⟨hs, ?_⟩
  rcases h2 with h2 | h2 | h2
  · exact absurd h2.symm (cutHub_ne_cutCorner _ _ _ _)
  · have := congrArg (fun x => P.spotFoot x.1) h2
    simp only [firstCorner, cutCorner, spotFoot_spotAt, hs] at this
    exact .inl (cornerPoint_injective _ this).symm
  · have := congrArg (fun x => P.spotFoot x.1) h2
    simp only [secondCorner, cutCorner, spotFoot_spotAt, hs] at this
    exact .inr (cornerPoint_injective _ this).symm

omit hP in
/-- A vertical triangle with a middle vertex and a corner of that square. -/
private theorem wall_of_mem {a : (ℤ × ℤ) × Fin 4} {k : Fin D.numCrossings × Fin 4} {q d : Fin 4}
    (ha : a.1 ∈ box D)
    (h : {cutHub D a.1, P.cutCorner (cornerPoint a.1 q) q d} ⊆ P.cutWall k) :
    cornerPoint a.1 q = P.crossingPoint k.1 ∧ k.2 = q := by
  obtain ⟨h1, h2⟩ := insert_subset_iff.1 h
  simp only [cutWall, mem_insert, mem_singleton, singleton_subset_iff] at h1 h2
  have hs : squareAt (P.crossingPoint k.1) k.2 = a.1 := by
    rcases h1 with h1 | h1 | h1
    · exact hub_eq_hub ha (congrArg Prod.fst h1).symm
    · exact absurd h1 (cutHub_ne _ id)
    · exact absurd h1 (cutHub_ne _ id)
  have hv : cornerPoint a.1 q = P.crossingPoint k.1 := by
    rcases h2 with h2 | h2 | h2
    · exact absurd h2.symm (cutHub_ne_cutCorner _ _ _ _)
    all_goals
      have := congrArg (fun x => P.spotFoot x.1) h2
      simp only [cutCorner, spotFoot_spotAt] at this
      exact this
  refine ⟨hv, cornerPoint_injective a.1 ?_⟩
  rw [hv, ← hs, cornerPoint_squareAt]

/-- The edges from the middle of a square of the box lie in two triangles. -/
private theorem degree_centreEdge {s : ℤ × ℤ} (hs : s ∈ box D) (j : Fin 4) :
    degree P.cutTriangles {cutHub D s, P.firstCorner (s, j)} = 2 ∧
      degree P.cutTriangles {cutHub D s, P.secondCorner (s, j)} = 2 := by
  have hcell : ∀ i : Fin 4, P.cutTriangle (s, i) ∈ P.cutTriangles := fun i =>
    mem_union_left _ (mem_image_of_mem _ (mem_cells.2 (.inl hs)))
  constructor
  · -- the other triangle is the one before, or the vertical one
    by_cases hc : ∃ c, cornerPoint s j = P.crossingPoint c
    · obtain ⟨c, hc⟩ := hc
      have hsq : squareAt (P.crossingPoint c) j = s := by rw [← hc, squareAt_cornerPoint]
      have hA : P.firstCorner (s, j) = (P.spotAt (P.crossingPoint c) j, j) := by
        simp only [firstCorner, cutCorner, hc, hP.tag_crossingPoint]
      rw [degree, show P.cutTriangles.filter ({cutHub D s, P.firstCorner (s, j)} ⊆ ·) =
        {P.cutTriangle (s, j), P.cutWall (c, j)} from ?_]
      · refine card_pair fun e => ?_
        have : P.secondCorner (s, j) ∈ P.cutWall (c, j) := e ▸ by simp [cutTriangle]
        simp only [cutWall, mem_insert, mem_singleton] at this
        rcases this with h | h | h
        · exact absurd h.symm (cutHub_ne_cutCorner _ _ _ _)
        all_goals
          have := congrArg (fun x => P.spotFoot x.1) h
          simp only [secondCorner, cutCorner, spotFoot_spotAt] at this
          simp only [spotFoot, ← hc] at this
          exact absurd (cornerPoint_injective s this) (by omega)
      ext t
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨ht, hsub⟩
        rcases mem_union.1 ht with ht | ht
        · obtain ⟨b, -, rfl⟩ := mem_image.1 ht
          obtain ⟨h1, h2 | h2⟩ : b.1 = s ∧ (b.2 = j ∨ b.2 + 1 = j) :=
            eq_of_mem (a := (s, j)) hs hsub
          · exact .inl (by rw [← Prod.mk.eta (p := b), h1, h2])
          exfalso
          have h3 := (insert_subset_iff.1 hsub).2
          simp only [singleton_subset_iff, cutTriangle, mem_insert, mem_singleton] at h3
          rcases h3 with h | h | h
          · exact cutHub_ne_cutCorner _ _ _ _ h.symm
          · have := congrArg (fun x => P.spotFoot x.1) h
            simp only [firstCorner, cutCorner, spotFoot_spotAt, h1] at this
            exact absurd (cornerPoint_injective s this) (by omega)
          · have h4 := congrArg Prod.fst h
            simp only [hA, secondCorner, cutCorner, h1, h2, hc] at h4
            rw [show b.2 + 2 = j + 1 by omega] at h4
            exact hP.spotAt_add_one_ne c j h4.symm
        · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
          obtain ⟨h1, h2⟩ := wall_of_mem (a := (s, j)) hs hsub
          exact .inr (by rw [← Prod.mk.eta (p := k), h2,
            hP.crossingPoint_injective (hc.symm.trans h1)])
      · rintro (rfl | rfl)
        · exact ⟨hcell j, by simp [cutTriangle, insert_subset_iff]⟩
        · refine ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ _)), ?_⟩
          rw [hA, hP.spotAt_crossingPoint]
          simp only [cutWall, hsq, insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton]
          split_ifs <;> simp
    · replace hc : ∀ c, cornerPoint s j ≠ P.crossingPoint c := fun c h => hc ⟨c, h⟩
      rw [degree, show P.cutTriangles.filter ({cutHub D s, P.firstCorner (s, j)} ⊆ ·) =
        {P.cutTriangle (s, j), P.cutTriangle (s, j - 1)} from ?_]
      · refine card_pair fun e => ?_
        have : P.secondCorner (s, j) ∈ P.cutTriangle (s, j - 1) := e ▸ by simp [cutTriangle]
        simp only [cutTriangle, mem_insert, mem_singleton] at this
        rcases this with h | h | h
        · exact (corners_ne (s, j)).2.1 h.symm
        all_goals
          have := congrArg (fun x => P.spotFoot x.1) h
          simp only [firstCorner, secondCorner, cutCorner, spotFoot_spotAt] at this
          exact absurd (cornerPoint_injective s this) (by omega)
      have hsame : P.secondCorner (s, j - 1) = P.firstCorner (s, j) := by
        simp only [secondCorner, firstCorner, cutCorner, sub_add_cancel, spotAt_of_forall_ne hc]
      ext t
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨ht, hsub⟩
        rcases mem_union.1 ht with ht | ht
        · obtain ⟨b, -, rfl⟩ := mem_image.1 ht
          obtain ⟨h1, h2 | h2⟩ : b.1 = s ∧ (b.2 = j ∨ b.2 + 1 = j) :=
            eq_of_mem (a := (s, j)) hs hsub
          · exact .inl (by rw [← Prod.mk.eta (p := b), h1, h2])
          · exact .inr (by rw [← Prod.mk.eta (p := b), h1, show b.2 = j - 1 by omega])
        · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
          exact absurd (wall_of_mem (a := (s, j)) hs hsub).1 (hc k.1)
      · rintro (rfl | rfl)
        · exact ⟨hcell j, by simp [cutTriangle, insert_subset_iff]⟩
        · exact ⟨hcell _, by simp [cutTriangle, insert_subset_iff, hsame]⟩
  · by_cases hc : ∃ c, cornerPoint s (j + 1) = P.crossingPoint c
    · obtain ⟨c, hc⟩ := hc
      have hsq : squareAt (P.crossingPoint c) (j + 1) = s := by rw [← hc, squareAt_cornerPoint]
      have hB : P.secondCorner (s, j) = (P.spotAt (P.crossingPoint c) (j + 2), j + 1) := by
        simp only [secondCorner, cutCorner, hc, hP.tag_crossingPoint]
      rw [degree, show P.cutTriangles.filter ({cutHub D s, P.secondCorner (s, j)} ⊆ ·) =
        {P.cutTriangle (s, j), P.cutWall (c, j + 1)} from ?_]
      · refine card_pair fun e => ?_
        have : P.firstCorner (s, j) ∈ P.cutWall (c, j + 1) := e ▸ by simp [cutTriangle]
        simp only [cutWall, mem_insert, mem_singleton] at this
        rcases this with h | h | h
        · exact absurd h.symm (cutHub_ne_cutCorner _ _ _ _)
        all_goals
          have := congrArg (fun x => P.spotFoot x.1) h
          simp only [firstCorner, cutCorner, spotFoot_spotAt] at this
          simp only [spotFoot, ← hc] at this
          exact absurd (cornerPoint_injective s this) (by omega)
      ext t
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨ht, hsub⟩
        rcases mem_union.1 ht with ht | ht
        · obtain ⟨b, -, rfl⟩ := mem_image.1 ht
          obtain ⟨h1, h2 | h2⟩ := eq_of_mem (a := (s, j)) (q := j + 1) hs hsub
          swap
          · exact .inl (by rw [← Prod.mk.eta (p := b), h1, show b.2 = j by omega])
          exfalso
          have h3 := (insert_subset_iff.1 hsub).2
          simp only [singleton_subset_iff, cutTriangle, mem_insert, mem_singleton] at h3
          rcases h3 with h | h | h
          · exact cutHub_ne_cutCorner _ _ _ _ h.symm
          · have h4 := congrArg Prod.fst h
            simp only [hB, firstCorner, cutCorner, h1, h2, hc] at h4
            rw [show j + 2 = j + 1 + 1 by omega] at h4
            exact hP.spotAt_add_one_ne c (j + 1) h4
          · have := congrArg (fun x => P.spotFoot x.1) h
            simp only [secondCorner, cutCorner, spotFoot_spotAt, h1] at this
            exact absurd (cornerPoint_injective s this) (by omega)
        · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
          obtain ⟨h1, h2⟩ := wall_of_mem (a := (s, j)) (q := j + 1) hs hsub
          exact .inr (by rw [← Prod.mk.eta (p := k), h2,
            hP.crossingPoint_injective (hc.symm.trans h1)])
      · rintro (rfl | rfl)
        · exact ⟨hcell j, by simp [cutTriangle, insert_subset_iff]⟩
        · refine ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ _)), ?_⟩
          rw [hB, hP.spotAt_crossingPoint]
          simp only [cutWall, hsq, insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton]
          split_ifs <;> simp
    · replace hc : ∀ c, cornerPoint s (j + 1) ≠ P.crossingPoint c := fun c h => hc ⟨c, h⟩
      rw [degree, show P.cutTriangles.filter ({cutHub D s, P.secondCorner (s, j)} ⊆ ·) =
        {P.cutTriangle (s, j), P.cutTriangle (s, j + 1)} from ?_]
      · refine card_pair fun e => ?_
        have : P.firstCorner (s, j) ∈ P.cutTriangle (s, j + 1) := e ▸ by simp [cutTriangle]
        simp only [cutTriangle, mem_insert, mem_singleton] at this
        rcases this with h | h | h
        · exact (corners_ne (s, j)).1 h.symm
        all_goals
          have := congrArg (fun x => P.spotFoot x.1) h
          simp only [firstCorner, secondCorner, cutCorner, spotFoot_spotAt] at this
          exact absurd (cornerPoint_injective s this) (by omega)
      have hsame : P.firstCorner (s, j + 1) = P.secondCorner (s, j) := by
        simp only [secondCorner, firstCorner, cutCorner, spotAt_of_forall_ne hc]
      ext t
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨ht, hsub⟩
        rcases mem_union.1 ht with ht | ht
        · obtain ⟨b, -, rfl⟩ := mem_image.1 ht
          obtain ⟨h1, h2 | h2⟩ := eq_of_mem (a := (s, j)) (q := j + 1) hs hsub
          · exact .inr (by rw [← Prod.mk.eta (p := b), h1, h2])
          · exact .inl (by rw [← Prod.mk.eta (p := b), h1, show b.2 = j by omega])
        · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
          exact absurd (wall_of_mem (a := (s, j)) (q := j + 1) hs hsub).1 (hc k.1)
      · rintro (rfl | rfl)
        · exact ⟨hcell j, by simp [cutTriangle, insert_subset_iff]⟩
        · exact ⟨hcell _, by simp [cutTriangle, insert_subset_iff, hsame]⟩

/-- The ends of a side at the border of the box are on no drawn side. -/
theorem border_point {a : (ℤ × ℤ) × Fin 4} (ha : a.1 ∉ box D) (h : a ∈ cells D)
    {v : ℤ × ℤ} (hv : v = cornerPoint a.1 a.2 ∨ v = cornerPoint a.1 (a.2 + 1)) :
    (∀ d, ¬P.IsSide v d) ∧ ∀ c, v ≠ P.crossingPoint c := by
  have h' := (mem_cells.1 h).resolve_left ha
  obtain ⟨⟨x, y⟩, j⟩ := a
  have key : ¬(-2 ≤ v.1 ∧ v.1 ≤ 20 * (D.numCrossings : ℤ) ∧ -2 ≤ v.2 ∧
      v.2 ≤ 20 * (D.numCrossings : ℤ)) := by
    rintro ⟨a1, a2, a3, a4⟩
    rcases hv with rfl | rfl <;> fin_cases j <;>
      simp [box, boxEnd, squareAt, cornerPoint] at ha h' a1 a2 a3 a4 <;> omega
  exact ⟨fun d hd => key (hP.isSide_bounds hd), fun c e => key (e ▸ hP.crossingPoint_bounds c)⟩

omit hP in
/-- A border point starts one side of the border and ends one. -/
theorem border_unique {a b : (ℤ × ℤ) × Fin 4} (ha : a.1 ∉ box D) (ha' : a ∈ cells D)
    (hb : b.1 ∉ box D) (hb' : b ∈ cells D) :
    (cornerPoint a.1 a.2 = cornerPoint b.1 b.2 → a = b) ∧
      (cornerPoint a.1 (a.2 + 1) = cornerPoint b.1 (b.2 + 1) → a = b) := by
  have h := (mem_cells.1 ha').resolve_left ha
  have g := (mem_cells.1 hb').resolve_left hb
  obtain ⟨⟨x, y⟩, j⟩ := a
  obtain ⟨⟨x', y'⟩, i⟩ := b
  constructor <;> intro e <;> fin_cases j <;> fin_cases i <;>
    simp [box, boxEnd, squareAt, cornerPoint, Prod.ext_iff] at ha hb h g e ⊢ <;> omega

omit hP in
/-- At each border point one side of the border starts and one ends. -/
private theorem border_exists {a : (ℤ × ℤ) × Fin 4} (ha : a.1 ∉ box D) (ha' : a ∈ cells D) :
    (∃ b : (ℤ × ℤ) × Fin 4, b.1 ∉ box D ∧ b ∈ cells D ∧
        cornerPoint b.1 (b.2 + 1) = cornerPoint a.1 a.2) ∧
      ∃ b : (ℤ × ℤ) × Fin 4, b.1 ∉ box D ∧ b ∈ cells D ∧
        cornerPoint b.1 b.2 = cornerPoint a.1 (a.2 + 1) := by
  have h := (mem_cells.1 ha').resolve_left ha
  obtain ⟨⟨x, y⟩, j⟩ := a
  -- straight on, or round the corner of the box
  have try2 : ∀ (b b' : (ℤ × ℤ) × Fin 4),
      (b.1 ∉ box D ∧ squareAt (cornerPoint b.1 b.2) (b.2 - 1) ∈ box D ∨
        b'.1 ∉ box D ∧ squareAt (cornerPoint b'.1 b'.2) (b'.2 - 1) ∈ box D) →
      ∀ p, (cornerPoint b.1 (b.2 + 1) = p ∧ cornerPoint b'.1 (b'.2 + 1) = p →
          ∃ c : (ℤ × ℤ) × Fin 4, c.1 ∉ box D ∧ c ∈ cells D ∧ cornerPoint c.1 (c.2 + 1) = p) ∧
        (cornerPoint b.1 b.2 = p ∧ cornerPoint b'.1 b'.2 = p →
          ∃ c : (ℤ × ℤ) × Fin 4, c.1 ∉ box D ∧ c ∈ cells D ∧ cornerPoint c.1 c.2 = p) :=
    fun b b' hc p => hc.elim
      (fun hc => ⟨fun e => ⟨b, hc.1, mem_cells.2 (.inr hc.2), e.1⟩,
        fun e => ⟨b, hc.1, mem_cells.2 (.inr hc.2), e.1⟩⟩)
      (fun hc => ⟨fun e => ⟨b', hc.1, mem_cells.2 (.inr hc.2), e.2⟩,
        fun e => ⟨b', hc.1, mem_cells.2 (.inr hc.2), e.2⟩⟩)
  have hsim : ∀ s : ℤ × ℤ, s ∈ box D ↔
      (-4 ≤ s.1 ∧ s.1 < boxEnd D) ∧ (-4 ≤ s.2 ∧ s.2 < boxEnd D) := fun s => by simp [box]
  have hbe : (4 : ℤ) ≤ boxEnd D := by simp [boxEnd]
  fin_cases j <;> simp [squareAt, cornerPoint, hsim] at ha h <;> constructor
  · refine (try2 ((x - 1, y), 0) ((x - 1, y - 1), 1) ?_ _).1 ⟨?_, ?_⟩ <;>
      simp [squareAt, cornerPoint, hsim] <;> omega
  · refine (try2 ((x + 1, y), 0) ((x + 1, y - 1), 3) ?_ _).2 ⟨?_, ?_⟩ <;>
      simp [squareAt, cornerPoint, hsim] <;> omega
  · refine (try2 ((x, y - 1), 1) ((x + 1, y - 1), 2) ?_ _).1 ⟨?_, ?_⟩ <;>
      simp [squareAt, cornerPoint, hsim] <;> omega
  · refine (try2 ((x, y + 1), 1) ((x + 1, y + 1), 0) ?_ _).2 ⟨?_, ?_⟩ <;>
      simp [squareAt, cornerPoint, hsim] <;> omega
  · refine (try2 ((x + 1, y), 2) ((x + 1, y + 1), 3) ?_ _).1 ⟨?_, ?_⟩ <;>
      simp [squareAt, cornerPoint, hsim] <;> omega
  · refine (try2 ((x - 1, y), 2) ((x - 1, y + 1), 1) ?_ _).2 ⟨?_, ?_⟩ <;>
      simp [squareAt, cornerPoint, hsim] <;> omega
  · refine (try2 ((x, y + 1), 3) ((x - 1, y + 1), 0) ?_ _).1 ⟨?_, ?_⟩ <;>
      simp [squareAt, cornerPoint, hsim] <;> omega
  · refine (try2 ((x, y - 1), 3) ((x - 1, y - 1), 2) ?_ _).2 ⟨?_, ?_⟩ <;>
      simp [squareAt, cornerPoint, hsim] <;> omega

/-- At a border point the two corners are one vertex. -/
theorem border_corner {a : (ℤ × ℤ) × Fin 4} (ha : a.1 ∉ box D) (h : a ∈ cells D) :
    P.firstCorner a = (.point (cornerPoint a.1 a.2), 0) ∧
      P.secondCorner a = (.point (cornerPoint a.1 (a.2 + 1)), 0) := by
  obtain ⟨h1, h2⟩ := border_point hP ha h (.inl rfl)
  obtain ⟨h3, h4⟩ := border_point hP ha h (.inr rfl)
  simp [firstCorner, secondCorner, cutCorner, spotAt_of_forall_ne h2, spotAt_of_forall_ne h4,
    tag, h1, h3]

/-- The triangles at the point below through a border point. -/
private theorem border_filter {v : ℤ × ℤ} {b₁ b₂ : (ℤ × ℤ) × Fin 4} (h1 : b₁.1 ∉ box D)
    (h1' : b₁ ∈ cells D) (e1 : cornerPoint b₁.1 (b₁.2 + 1) = v) (h2 : b₂.1 ∉ box D)
    (h2' : b₂ ∈ cells D) (e2 : cornerPoint b₂.1 b₂.2 = v) :
    degree P.cutTriangles {((.apex, 0) : Spot D × Fin 4), (.point v, 0)} = 2 := by
  have hhub : ∀ s : ℤ × ℤ, s ∉ box D → cutHub D s = (.apex, 0) := fun s hs => by
    simp [cutHub, hub, hs]
  rw [degree, show P.cutTriangles.filter
    ({((.apex, 0) : Spot D × Fin 4), (.point v, 0)} ⊆ ·) = {P.cutTriangle b₁, P.cutTriangle b₂} from ?_]
  · refine card_pair fun e => ?_
    have : P.firstCorner b₁ ∈ P.cutTriangle b₂ := e ▸ by simp [cutTriangle]
    simp only [cutTriangle, mem_insert, mem_singleton, hhub _ h2, (border_corner hP h1 h1').1,
      (border_corner hP h2 h2').1, (border_corner hP h2 h2').2, e2, Prod.mk.injEq,
      Spot.point.injEq, reduceCtorEq, and_true, false_or] at this
    rcases this with h | h
    · rw [← e1] at h
      exact absurd (cornerPoint_injective _ h) (by omega)
    · have := (border_unique h1 h1' h2 h2').2
      rw [e1, ← h] at this
      -- the side that ends there would start where the next one ends
      obtain ⟨⟨x, y⟩, j⟩ := b₁
      obtain ⟨⟨x', y'⟩, i⟩ := b₂
      have g1 := (mem_cells.1 h1').resolve_left h1
      rw [← e1] at e2
      fin_cases j <;> fin_cases i <;>
        simp [box, squareAt, cornerPoint, Prod.ext_iff] at h e2 g1 h2 ⊢ <;> omega
  ext t
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨ht, hsub⟩
    obtain ⟨ha, hv⟩ := insert_subset_iff.1 hsub
    rw [singleton_subset_iff] at hv
    rcases mem_union.1 ht with ht | ht
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 ht
      have hb' : b.1 ∉ box D := fun hb' => by
        simp only [cutTriangle, mem_insert, mem_singleton, firstCorner, secondCorner,
          cutCorner, cutHub, hub, if_pos hb', Prod.mk.injEq, reduceCtorEq, false_and,
          false_or] at ha
        rcases ha with h | h
        · exact not_isHub_spotAt _ _ (Eq.mp (congrArg Spot.IsHub h.1) trivial)
        · exact not_isHub_spotAt _ _ (Eq.mp (congrArg Spot.IsHub h.1) trivial)
      simp only [cutTriangle, mem_insert, mem_singleton, hhub _ hb', (border_corner hP hb' hb).1,
        (border_corner hP hb' hb).2, Prod.mk.injEq, Spot.point.injEq, reduceCtorEq,
        and_true, false_or] at hv
      rcases hv with h | h
      · exact .inr (congrArg _ ((border_unique hb' hb h2 h2').1 (h.symm.trans e2.symm)))
      · exact .inl (congrArg _ ((border_unique hb' hb h1 h1').2 (h.symm.trans e1.symm)))
    · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
      simp [cutWall, cutHub, hub, hP.squareAt_crossingPoint_mem] at hv
  · rintro (rfl | rfl)
    · refine ⟨mem_union_left _ (mem_image_of_mem _ h1'), ?_⟩
      simp [cutTriangle, insert_subset_iff, hhub _ h1, (border_corner hP h1 h1').2, e1]
    · refine ⟨mem_union_left _ (mem_image_of_mem _ h2'), ?_⟩
      simp [cutTriangle, insert_subset_iff, hhub _ h2, (border_corner hP h2 h2').1, e2]

/-- **Every edge at a middle vertex lies in two triangles.** -/
theorem degree_hubEdge {a : (ℤ × ℤ) × Fin 4} (ha : a ∈ cells D) :
    degree P.cutTriangles {cutHub D a.1, P.firstCorner a} = 2 ∧
      degree P.cutTriangles {cutHub D a.1, P.secondCorner a} = 2 := by
  by_cases hs : a.1 ∈ box D
  · exact degree_centreEdge hP hs a.2
  obtain ⟨⟨b, hb, hb', e⟩, ⟨b', hb₂, hb₂', e'⟩⟩ := border_exists hs ha
  rw [show cutHub D a.1 = ((.apex, 0) : Spot D × Fin 4) by simp [cutHub, hub, hs],
    (border_corner hP hs ha).1, (border_corner hP hs ha).2]
  exact ⟨border_filter hP hb hb' e hs ha rfl, border_filter hP hs ha rfl hb₂ hb₂' e'⟩

/-- The vertical segment in a quadrant lies in its vertical triangle alone. -/
theorem degree_verticalEdge (k : Fin D.numCrossings × Fin 4) :
    degree P.cutTriangles {((.over k.1, k.2) : Spot D × Fin 4), (.under k.1, k.2)} = 1 := by
  rw [degree, show P.cutTriangles.filter
    ({((.over k.1, k.2) : Spot D × Fin 4), (.under k.1, k.2)} ⊆ ·) = {P.cutWall k} from ?_,
    card_singleton]
  ext t
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨ht, hsub⟩
    simp only [insert_subset_iff, singleton_subset_iff] at hsub
    rcases mem_union.1 ht with ht | ht
    · exfalso
      obtain ⟨b, -, rfl⟩ := mem_image.1 ht
      simp only [cutTriangle, mem_insert, mem_singleton] at hsub
      have key : ∀ x : Spot D × Fin 4, ¬x.1.IsHub → P.spotFoot x.1 = P.crossingPoint k.1 →
          (x = cutHub D b.1 ∨ x = P.firstCorner b ∨ x = P.secondCorner b) →
          x = P.firstCorner b ∧ cornerPoint b.1 b.2 = P.crossingPoint k.1 ∨
            x = P.secondCorner b ∧ cornerPoint b.1 (b.2 + 1) = P.crossingPoint k.1 := by
        rintro x hx hf (rfl | rfl | rfl)
        · exact absurd (isHub_hub _) hx
        · exact .inl ⟨rfl, by simpa [firstCorner, cutCorner, spotFoot_spotAt] using hf⟩
        · exact .inr ⟨rfl, by simpa [secondCorner, cutCorner, spotFoot_spotAt] using hf⟩
      rcases key _ id rfl hsub.1 with ⟨h, g⟩ | ⟨h, g⟩ <;>
        rcases key _ id rfl hsub.2 with ⟨h', g'⟩ | ⟨h', g'⟩
      · exact absurd (congrArg Prod.fst (h.trans h'.symm)) (by simp)
      · exact absurd (cornerPoint_injective _ (g.trans g'.symm)) (by omega)
      · exact absurd (cornerPoint_injective _ (g.trans g'.symm)) (by omega)
      · exact absurd (congrArg Prod.fst (h.trans h'.symm)) (by simp)
    · obtain ⟨k', -, rfl⟩ := mem_image.1 ht
      simp [cutWall, cutHub, hub, hP.squareAt_crossingPoint_mem] at hsub
      obtain ⟨h1, h2⟩ := hsub
      first | exact congrArg _ (Prod.ext h1 h2) | exact congrArg _ (Prod.ext h1.symm h2.symm)
  · rintro rfl
    exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ _)), by simp [cutWall]⟩

open Classical in
/-- **An edge along a side lies in one triangle exactly when the side is drawn.** -/
theorem degree_sideEdge {a : (ℤ × ℤ) × Fin 4} (ha : a ∈ cells D) :
    degree P.cutTriangles {P.firstCorner a, P.secondCorner a} =
      if P.IsSide (cornerPoint a.1 a.2) a.2 then 1 else 2 := by
  obtain ⟨s, j⟩ := a
  set v := cornerPoint s j with hv
  have hw : cornerPoint s (j + 1) = v + axisVector j := cornerPoint_add_one s j
  set s' := squareAt v (j - 1) with hs'
  have hv' : cornerPoint s' (j + 2) = v + axisVector j := by
    rw [hs', ← (squareAt_add v j).2, cornerPoint_squareAt]
  have hv'' : cornerPoint s' (j + 2 + 1) = v := by
    rw [cornerPoint_add_one, hv', axisVector_add_two, add_neg_cancel_right]
  have ha' : (s', j + 2) ∈ cells D := by
    rw [mem_cells, hv', show j + 2 - 1 = j + 1 by omega, (squareAt_add v j).1, hv,
      squareAt_cornerPoint]
    exact (mem_cells.1 ha).symm
  have hcand : ∀ b, {P.firstCorner (s, j), P.secondCorner (s, j)} ⊆ P.cutTriangle b →
      b = (s, j) ∨ b = (s', j + 2) := by
    intro b hsub
    simp only [insert_subset_iff, singleton_subset_iff, cutTriangle, mem_insert,
      mem_singleton] at hsub
    obtain ⟨h1, h2⟩ := hsub
    have g1 := h1.imp (congrArg (fun x : Spot D × Fin 4 => x.1.IsHub)) fun h =>
      h.imp (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1)) (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1))
    have g2 := h2.imp (congrArg (fun x : Spot D × Fin 4 => x.1.IsHub)) fun h =>
      h.imp (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1)) (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1))
    simp only [firstCorner, secondCorner, cutCorner, spotFoot_spotAt, cutHub, isHub_hub,
      not_isHub_spotAt, eq_iff_iff, iff_true, false_or] at g1 g2
    rw [← hv] at g1
    rw [hw] at g2
    obtain ⟨t, i⟩ := b
    have hne : v ≠ v + axisVector j := fun e => by
      fin_cases j <;> simp [axisVector, Prod.ext_iff] at e
    rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
    · exact absurd (g1.trans g2.symm) hne
    · simp only [cornerPoint_add_one, ← g1] at g2
      have : i = j := by
        have := add_left_cancel g2
        fin_cases i <;> fin_cases j <;> simp [axisVector] at this ⊢
      subst this
      refine .inl (Prod.ext ?_ rfl)
      rw [← squareAt_cornerPoint t i, ← g1, hv, squareAt_cornerPoint]
    · simp only [cornerPoint_add_one, ← g2] at g1
      have : i = j + 2 := by
        fin_cases i <;> fin_cases j <;> simp [axisVector, Prod.ext_iff] at g1 ⊢ <;> omega
      subst this
      refine .inr (Prod.ext ?_ rfl)
      rw [← squareAt_cornerPoint t (j + 2), ← g2, ← hv', squareAt_cornerPoint]
    · exact absurd (g1.trans g2.symm) hne
  have hwall : ∀ k, ¬{P.firstCorner (s, j), P.secondCorner (s, j)} ⊆ P.cutWall k := by
    intro k hsub
    simp only [insert_subset_iff, singleton_subset_iff, cutWall, mem_insert, mem_singleton]
      at hsub
    obtain ⟨h1, h2⟩ := hsub
    have g1 := h1.imp (congrArg (fun x : Spot D × Fin 4 => x.1.IsHub)) fun h =>
      h.imp (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1)) (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1))
    have g2 := h2.imp (congrArg (fun x : Spot D × Fin 4 => x.1.IsHub)) fun h =>
      h.imp (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1)) (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1))
    simp only [firstCorner, secondCorner, cutCorner, spotFoot_spotAt, cutHub, isHub_hub,
      not_isHub_spotAt, eq_iff_iff, iff_true, false_or] at g1 g2
    simp only [spotFoot, or_self] at g1 g2
    exact absurd (cornerPoint_injective s (g1.trans g2.symm)) (by omega)
  have hfilter : P.cutTriangles.filter ({P.firstCorner (s, j), P.secondCorner (s, j)} ⊆ ·) =
      if P.IsSide v j then {P.cutTriangle (s, j)}
      else {P.cutTriangle (s, j), P.cutTriangle (s', j + 2)} := by
    have hmem : P.cutTriangle (s, j) ∈ P.cutTriangles :=
      mem_union_left _ (mem_image_of_mem _ ha)
    have hmem' : P.cutTriangle (s', j + 2) ∈ P.cutTriangles :=
      mem_union_left _ (mem_image_of_mem _ ha')
    by_cases hside : P.IsSide v j
    · rw [if_pos hside]
      ext t
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨ht, hsub⟩
        rcases mem_union.1 ht with ht | ht
        · obtain ⟨b, -, rfl⟩ := mem_image.1 ht
          rcases hcand b hsub with rfl | rfl
          · rfl
          exfalso
          simp only [insert_subset_iff, singleton_subset_iff, cutTriangle, mem_insert,
            mem_singleton] at hsub
          rcases hsub.1 with h | h | h
          · exact cutHub_ne_cutCorner _ _ _ _ h.symm
          · have := congrArg (fun x => P.spotFoot x.1) h
            simp only [firstCorner, cutCorner, spotFoot_spotAt, ← hv, hv'] at this
            fin_cases j <;> simp [axisVector, Prod.ext_iff] at this
          · have h' := congrArg Prod.snd h
            simp only [firstCorner, secondCorner, cutCorner, ← hv, hv''] at h'
            rw [show j + 2 + 1 = j - 1 by omega] at h'
            rcases hP.sides_cases v with g | ⟨d, e, hde, g⟩ | ⟨c, g⟩
            · exact g j hside
            · rcases (g j).1 hside with rfl | rfl
              · exact tag_sub_one_ne hside ((g e).2 (.inr rfl)) hde.symm h'.symm
              · exact tag_sub_one_ne hside ((g d).2 (.inl rfl)) hde h'.symm
            · rw [g, hP.tag_crossingPoint, hP.tag_crossingPoint] at h'
              omega
        · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
          exact absurd hsub (hwall k)
      · rintro rfl
        exact ⟨hmem, by simp [cutTriangle]⟩
    · rw [if_neg hside]
      have hoff : ∀ (u : ℤ × ℤ) (d : Fin 4), ¬P.IsSide u d → ∀ c, u ≠ P.crossingPoint c :=
        fun u d h c e => h (e ▸ hP.isSide_crossingPoint c d)
      have hside' : ¬P.IsSide (v + axisVector j) (j + 2) := (isSide_add v j).not.2 hside
      have e1 : P.secondCorner (s', j + 2) = P.firstCorner (s, j) := by
        simp only [firstCorner, secondCorner, cutCorner, ← hv, hv'',
          spotAt_of_forall_ne (hoff v j hside)]
        rw [show j + 2 + 1 = j - 1 by omega, tag_sub_one hside]
      have e2 : P.firstCorner (s', j + 2) = P.secondCorner (s, j) := by
        simp only [firstCorner, secondCorner, cutCorner, hw, hv',
          spotAt_of_forall_ne (hoff _ _ hside')]
        rw [← tag_sub_one hside', show j + 2 - 1 = j + 1 by omega]
      ext t
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨ht, hsub⟩
        rcases mem_union.1 ht with ht | ht
        · obtain ⟨b, -, rfl⟩ := mem_image.1 ht
          exact (hcand b hsub).imp (congrArg _) (congrArg _)
        · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
          exact absurd hsub (hwall k)
      · rintro (rfl | rfl)
        · exact ⟨hmem, by simp [cutTriangle]⟩
        · exact ⟨hmem', by simp [cutTriangle, insert_subset_iff, e1, e2]⟩
  rw [degree, hfilter]
  split_ifs with h
  · exact card_singleton _
  · refine card_pair fun e => h ?_
    -- two cells on one side have different middles unless both lie outside the box
    exfalso
    have hm : cutHub D s ∈ P.cutTriangle (s', j + 2) := e ▸ by simp [cutTriangle]
    simp only [cutTriangle, mem_insert, mem_singleton] at hm
    rcases hm with g | g | g
    · have hss : s' ≠ s := fun e' => by
        fin_cases j <;> simp [hs', hv, squareAt, cornerPoint, Prod.ext_iff] at e'
      rcases mem_cells.1 ha with hb | hb
      · exact hss (hub_eq_hub hb (congrArg Prod.fst g).symm)
      · exact hss (hub_eq_hub hb (congrArg Prod.fst g)).symm
    · exact cutHub_ne_cutCorner _ _ _ _ g
    · exact cutHub_ne_cutCorner _ _ _ _ g

end IsValid

end Canon.UnorientedDiagram.Layout
