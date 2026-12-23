import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Cut

/-!
# The Euler characteristic of the surfaces cut along the drawing

Counting the triangles, edges and vertices of the surfaces cut along the drawing of a layout of a
code gives the Euler characteristic: the number of crossings and two.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.eulerChar_cutTriangles`.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset TriangleSurface

/-- Each triangle has three edges. -/
theorem sum_degree {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    (h3 : ∀ t ∈ T, t.card = 3) : ∑ e ∈ edges T, degree T e = 3 * T.card := by
  simp only [degree, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_boole, Nat.cast_id, show (edges T).filter (· ⊆ t) = t.powersetCard 2 from ?_,
    card_powersetCard, h3 t ht]
  · rfl
  ext e
  simp only [mem_filter, mem_edges, mem_powersetCard]
  exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, t, ht, h.1⟩, h.1⟩⟩

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The lattice points of the box. -/
def gridPoints (D : UnorientedDiagram) : Finset (ℤ × ℤ) :=
  Icc (-4) (boxEnd D) ×ˢ Icc (-4) (boxEnd D)

/-- The copies of a lattice point. -/
def pointCopies (v : ℤ × ℤ) : Finset (Spot D × Fin 4) :=
  univ.image (fun q => P.cutCorner v q q) ∪ univ.image (fun q => P.cutCorner v q (q + 1))

open Classical in
/-- The drawn sides at a lattice point. -/
def sidesAt (v : ℤ × ℤ) : Finset (Fin 4) := univ.filter (P.IsSide v)

variable {P}

/-- A triangle of a cell names its cell. -/
theorem cutTriangle_injOn (hP : P.IsValid) : Set.InjOn P.cutTriangle (cells D) := by
  intro a ha b hb e
  rw [mem_coe] at ha hb
  have hh : cutHub D a.1 ∈ P.cutTriangle b := e ▸ by simp [cutTriangle]
  have hf : P.firstCorner a ∈ P.cutTriangle b := e ▸ by simp [cutTriangle]
  have hs : P.secondCorner a ∈ P.cutTriangle b := e ▸ by simp [cutTriangle]
  simp only [cutTriangle, mem_insert, mem_singleton] at hh hf hs
  have hh' : cutHub D a.1 = cutHub D b.1 := by
    rcases hh with h | h | h
    · exact h
    · exact absurd h (cutHub_ne_cutCorner _ _ _ _)
    · exact absurd h (cutHub_ne_cutCorner _ _ _ _)
  have hhub : hub D a.1 = hub D b.1 := congrArg Prod.fst hh'
  by_cases hbox : a.1 ∈ box D
  · have hab : b.1 = a.1 := hub_eq_hub hbox hhub.symm
    have g1 := hf.imp (congrArg (fun x : Spot D × Fin 4 => x.1.IsHub)) fun h =>
      h.imp (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1))
        (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1))
    have g2 := hs.imp (congrArg (fun x : Spot D × Fin 4 => x.1.IsHub)) fun h =>
      h.imp (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1))
        (congrArg (fun x : Spot D × Fin 4 => P.spotFoot x.1))
    simp only [firstCorner, secondCorner, cutCorner, spotFoot_spotAt, cutHub, isHub_hub,
      not_isHub_spotAt, eq_iff_iff, iff_true, false_or, hab] at g1 g2
    rcases g1 with g1 | g1
    · exact Prod.ext hab.symm (cornerPoint_injective _ g1)
    · rcases g2 with g2 | g2
      · have h1 := cornerPoint_injective _ g1
        have h2 := cornerPoint_injective _ g2
        omega
      · refine Prod.ext hab.symm ?_
        have h1 := cornerPoint_injective _ g2
        omega
  · have hbox' : b.1 ∉ box D := fun h => hbox (by rw [hub_eq_hub h hhub]; exact h)
    rw [(hP.border_corner hbox ha).1, (hP.border_corner hbox' hb).1,
      (hP.border_corner hbox' hb).2] at hf
    rw [(hP.border_corner hbox ha).2, (hP.border_corner hbox' hb).1,
      (hP.border_corner hbox' hb).2] at hs
    simp only [cutHub, hub, if_neg hbox', Prod.mk.injEq, reduceCtorEq, false_or, and_true,
      Spot.point.injEq] at hf hs
    rcases hf with hf | hf
    · exact (IsValid.border_unique hbox ha hbox' hb).1 hf
    rcases hs with hs | hs
    · obtain ⟨⟨x, y⟩, j⟩ := a
      obtain ⟨⟨x', y'⟩, i⟩ := b
      have g := (mem_cells.1 ha).resolve_left hbox
      fin_cases j <;> fin_cases i <;>
        simp [box, squareAt, cornerPoint, Prod.ext_iff] at hf hs g hbox' ⊢ <;> omega
    · exact (IsValid.border_unique hbox ha hbox' hb).2 hs

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The corners of the vertical triangle are corners of cells. -/
theorem cutWall_corner (k : Fin D.numCrossings × Fin 4) :
    ((Spot.over k.1, k.2) = P.cutCorner (P.crossingPoint k.1) k.2 k.2 ∧
        (Spot.under k.1, k.2) = P.cutCorner (P.crossingPoint k.1) k.2 (k.2 + 1)) ∨
      ((Spot.under k.1, k.2) = P.cutCorner (P.crossingPoint k.1) k.2 k.2 ∧
        (Spot.over k.1, k.2) = P.cutCorner (P.crossingPoint k.1) k.2 (k.2 + 1)) := by
  simp only [cutCorner, hP.tag_crossingPoint, hP.spotAt_crossingPoint]
  have : ∀ a d : Fin 4, ((a + (d + 1) + 2 : Fin 4) : ℕ) % 2 ≠ ((a + d + 2 : Fin 4) : ℕ) % 2 := by
    decide
  have := this (P.first k.1) k.2
  split_ifs <;> first | omega | simp

omit hP in
/-- Every triangle has three corners. -/
theorem card_cutTriangle {t : Finset (Spot D × Fin 4)} (ht : t ∈ P.cutTriangles) :
    t.card = 3 := by
  rcases mem_union.1 ht with ht | ht
  · obtain ⟨a, -, rfl⟩ := mem_image.1 ht
    obtain ⟨h1, h2, h3⟩ := corners_ne (P := P) a
    exact card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    exact card_eq_three.2 ⟨_, _, _, cutHub_ne _ id, cutHub_ne _ id, by simp, rfl⟩

/-- The cell of the square in a quadrant at a crossing. -/
theorem cell_crossing (k : Fin D.numCrossings × Fin 4) (j : Fin 4) :
    (squareAt (P.crossingPoint k.1) k.2, j) ∈ cells D :=
  mem_cells.2 (.inl (hP.squareAt_crossingPoint_mem k.1 k.2))

/-- The edges: three at each cell and one in each quadrant at a crossing. -/
theorem edge_cases {e : Finset (Spot D × Fin 4)} (he : e ∈ edges P.cutTriangles) :
    (∃ a ∈ cells D, e = {cutHub D a.1, P.firstCorner a} ∨ e = {cutHub D a.1, P.secondCorner a} ∨
        e = {P.firstCorner a, P.secondCorner a}) ∨
      ∃ k : Fin D.numCrossings × Fin 4, e = {(Spot.over k.1, k.2), (Spot.under k.1, k.2)} := by
  obtain ⟨he2, t, ht, het⟩ := mem_edges.1 he
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 he2
  have hx : x ∈ t := het (by simp)
  have hy : y ∈ t := het (by simp)
  rcases mem_union.1 ht with ht | ht
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    simp only [cutTriangle, mem_insert, mem_singleton] at hx hy
    refine .inl ⟨a, ha, ?_⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [Finset.pair_comm] at hxy ⊢
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    simp only [cutWall, mem_insert, mem_singleton] at hx hy
    set v := P.crossingPoint k.1
    have hv : cornerPoint (squareAt v k.2) k.2 = v := cornerPoint_squareAt v k.2
    have h1 : P.firstCorner (squareAt v k.2, k.2) = P.cutCorner v k.2 k.2 := by
      simp only [firstCorner, hv]
    have h2 : P.secondCorner (squareAt v k.2, k.2 - 1) = P.cutCorner v k.2 (k.2 + 1) := by
      simp only [secondCorner, sub_add_cancel, hv]
      rw [show k.2 - 1 + 2 = k.2 + 1 by omega]
    have key : ∀ z, z = (Spot.over k.1, k.2) ∨ z = (Spot.under k.1, k.2) →
        ∃ a ∈ cells D, ({cutHub D (squareAt v k.2), z} : Finset (Spot D × Fin 4)) =
            {cutHub D a.1, P.firstCorner a} ∨
          ({cutHub D (squareAt v k.2), z} : Finset (Spot D × Fin 4)) =
            {cutHub D a.1, P.secondCorner a} := by
      intro z hz
      have : z = P.cutCorner v k.2 k.2 ∨ z = P.cutCorner v k.2 (k.2 + 1) := by
        rcases hP.cutWall_corner k with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases hz with rfl | rfl
        exacts [.inl g1, .inr g2, .inr g2, .inl g1]
      rcases this with rfl | rfl
      · exact ⟨_, hP.cell_crossing k k.2, .inl (by rw [h1])⟩
      · exact ⟨_, hP.cell_crossing k (k.2 - 1), .inr (by rw [h2])⟩
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact absurd rfl hxy
      obtain ⟨a, ha, g⟩ := key y hy
      exact .inl ⟨a, ha, g.imp_right .inl⟩
    rcases hy with rfl | hy
    · obtain ⟨a, ha, g⟩ := key x hx
      rw [Finset.pair_comm]
      exact .inl ⟨a, ha, g.imp_right .inl⟩
    refine .inr ⟨k, ?_⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Finset.pair_comm] at hxy ⊢

/-- No edge lies in more than two triangles. -/
theorem degree_cutTriangles_le {e : Finset (Spot D × Fin 4)} (he : e ∈ edges P.cutTriangles) :
    degree P.cutTriangles e ≤ 2 := by
  rcases hP.edge_cases he with ⟨a, ha, rfl | rfl | rfl⟩ | ⟨k, rfl⟩
  · exact (hP.degree_hubEdge ha).1.le
  · exact (hP.degree_hubEdge ha).2.le
  · rw [hP.degree_sideEdge ha]; split_ifs <;> omega
  · rw [hP.degree_verticalEdge]; omega

open Classical in
/-- The cut edges. -/
theorem boundary_cutTriangles : boundary P.cutTriangles =
    ((cells D).filter fun a => P.IsSide (cornerPoint a.1 a.2) a.2).image
        (fun a => {P.firstCorner a, P.secondCorner a}) ∪
      univ.image fun k : Fin D.numCrossings × Fin 4 =>
        {((.over k.1, k.2) : Spot D × Fin 4), (.under k.1, k.2)} := by
  ext e
  simp only [mem_boundary, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨he, h1⟩
    rcases hP.edge_cases he with ⟨a, ha, rfl | rfl | rfl⟩ | ⟨k, rfl⟩
    · rw [(hP.degree_hubEdge ha).1] at h1; omega
    · rw [(hP.degree_hubEdge ha).2] at h1; omega
    · refine .inl ⟨a, ⟨ha, ?_⟩, rfl⟩
      by_contra h
      rw [hP.degree_sideEdge ha, if_neg h] at h1
      omega
    · exact .inr ⟨k, rfl⟩
  · rintro (⟨a, ⟨ha, hs⟩, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨mem_edges.2 ⟨card_pair (corners_ne a).2.2, _,
        mem_union_left _ (mem_image_of_mem _ ha), by simp [cutTriangle]⟩,
        by rw [hP.degree_sideEdge ha, if_pos hs]⟩
    · exact ⟨mem_edges.2 ⟨card_pair (by simp), _,
        mem_union_right _ (mem_image_of_mem _ (mem_univ k)), by simp [cutWall]⟩,
        hP.degree_verticalEdge k⟩

omit hP in
/-- The drawn sides at a point of the box are those named by its quadrants. -/
private theorem image_tag (v : ℤ × ℤ) :
    univ.image (P.tag v) = if (P.sidesAt v).Nonempty then P.sidesAt v else {0} := by
  classical
  split_ifs with h
  · ext d
    simp only [sidesAt, mem_image, mem_univ, true_and, mem_filter]
    refine ⟨fun ⟨q, hq⟩ => hq ▸ isSide_tag ?_, fun hd => ⟨d, tag_of_isSide hd⟩⟩
    obtain ⟨e, he⟩ := h
    exact ⟨e, (mem_filter.1 he).2⟩
  · have h0 : ∀ d, ¬P.IsSide v d := fun d hd => h ⟨d, by simp [sidesAt, hd]⟩
    ext d
    simp [tag, h0, eq_comm]

/-- The copies of a point: one for each drawn side there, one if none, two in each quadrant at a
crossing. -/
private theorem card_pointCopies (v : ℤ × ℤ) :
    2 * (P.pointCopies v).card = 2 + (P.sidesAt v).card +
      10 * (univ.filter fun c => P.crossingPoint c = v).card := by
  by_cases hc : ∃ c, v = P.crossingPoint c
  · obtain ⟨c, rfl⟩ := hc
    have h1 : P.sidesAt (P.crossingPoint c) = univ := by
      simp [sidesAt, hP.isSide_crossingPoint c]
    have h2 : (univ.filter fun c' => P.crossingPoint c' = P.crossingPoint c) = {c} := by
      ext c'; simp [hP.crossingPoint_injective.eq_iff]
    have h3 : P.pointCopies (P.crossingPoint c) =
        ({.over c, .under c} : Finset (Spot D)) ×ˢ univ := by
      ext ⟨s, q⟩
      simp only [pointCopies, mem_union, mem_image, mem_univ, true_and, mem_product, mem_insert,
        mem_singleton, and_true]
      constructor
      · rintro (⟨r, hr⟩ | ⟨r, hr⟩) <;>
          simp only [cutCorner, hP.spotAt_crossingPoint, Prod.mk.injEq] at hr <;>
          obtain ⟨rfl, -⟩ := hr <;> split_ifs <;> simp
      · intro hs
        rcases hP.cutWall_corner (c, q) with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases hs with rfl | rfl
        exacts [.inl ⟨q, g1.symm⟩, .inr ⟨q, g2.symm⟩, .inr ⟨q, g2.symm⟩, .inl ⟨q, g1.symm⟩]
    rw [h1, h2, h3, card_product, card_pair (by simp), card_univ, card_singleton]
    rfl
  · classical
    replace hc : ∀ c, v ≠ P.crossingPoint c := fun c h => hc ⟨c, h⟩
    have h3 : P.pointCopies v = (univ.image (P.tag v)).image fun t => (Spot.point v, t) := by
      simp only [pointCopies, cutCorner, spotAt_of_forall_ne hc, union_self, image_image]
      rfl
    have h2 : (univ.filter fun c => P.crossingPoint c = v) = ∅ :=
      filter_eq_empty_iff.2 fun c _ e => hc c e.symm
    rw [h2, h3, card_image_of_injective _ (f := fun t => (Spot.point v, t)) (fun _ _ h => congrArg Prod.snd h :),
      image_tag]
    rcases hP.sides_cases v with g | ⟨d, e, hde, g⟩ | ⟨c, g⟩
    · have : P.sidesAt v = ∅ := filter_eq_empty_iff.2 fun d _ => g d
      simp [this]
    · have : P.sidesAt v = {d, e} := by ext k; simp [sidesAt, g]
      simp [this, hde]
    · exact absurd g (hc c)

/-- The vertices: middle ones and copies of the lattice points of the box. -/
private theorem vertices_cutTriangles (hn : 0 < D.numCrossings) :
    vertices P.cutTriangles =
      ((box D).image fun s => ((.centre s, 0) : Spot D × Fin 4)) ∪ {(.apex, 0)} ∪
        (gridPoints D).biUnion P.pointCopies := by
  have hbe : (0 : ℤ) ≤ boxEnd D := by unfold boxEnd; positivity
  ext x
  simp only [mem_vertices, mem_union, mem_image, mem_singleton, mem_biUnion]
  constructor
  · have hgrid : ∀ a ∈ cells D, cornerPoint a.1 a.2 ∈ gridPoints D ∧
        cornerPoint a.1 (a.2 + 1) ∈ gridPoints D := by
      rintro ⟨⟨x, y⟩, j⟩ ha
      rw [mem_cells] at ha
      fin_cases j <;> simp [box, gridPoints, squareAt, cornerPoint] at ha ⊢ <;> omega
    have hhub : ∀ s, cutHub D s ∈ ((box D).image fun s => ((.centre s, 0) : Spot D × Fin 4)) ∪
        {(.apex, 0)} := fun s => by
      by_cases hs : s ∈ box D <;> simp [cutHub, hub, hs]
    rintro ⟨t, ht, hx⟩
    rcases mem_union.1 ht with ht | ht
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
      simp only [cutTriangle, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact .inl (by simpa [or_comm] using hhub a.1)
      · exact .inr ⟨_, (hgrid a ha).1, mem_union_left _ (mem_image_of_mem _ (mem_univ a.2))⟩
      · refine .inr ⟨_, (hgrid a ha).2, mem_union_right _ (mem_image.2 ⟨a.2 + 1, mem_univ _, ?_⟩)⟩
        rw [secondCorner, show a.2 + 1 + 1 = a.2 + 2 by omega]
    · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
      simp only [cutWall, mem_insert, mem_singleton] at hx
      rcases hx with rfl | hx
      · exact .inl (by simpa [or_comm] using hhub _)
      refine .inr ⟨P.crossingPoint k.1, ?_, ?_⟩
      · have h := hP.crossingPoint_bounds k.1
        simp [gridPoints, boxEnd]
        omega
      · rcases hP.cutWall_corner k with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases hx with rfl | rfl <;>
          first
          | exact mem_union_left _ (mem_image.2 ⟨k.2, mem_univ _, g1.symm⟩)
          | exact mem_union_right _ (mem_image.2 ⟨k.2, mem_univ _, g2.symm⟩)
  · rintro ((⟨s, hs, rfl⟩ | rfl) | ⟨v, hv, hx⟩)
    · refine ⟨_, mem_union_left _ (mem_image_of_mem _ (mem_cells.2 (.inl hs : (s, (0 : Fin 4)).1 ∈ _ ∨ _))), ?_⟩
      simp [cutTriangle, cutHub, hub, hs]
    · have hout : ((-4, -5) : ℤ × ℤ) ∉ box D := by simp [box]
      refine ⟨P.cutTriangle ((-4, -5), 2), mem_union_left _ (mem_image_of_mem _ (mem_cells.2 (.inr ?_))), ?_⟩
      · simp [box, boxEnd, squareAt, cornerPoint]; omega
      · simp [cutTriangle, cutHub, hub, hout]
    · by_cases hc : ∃ c, v = P.crossingPoint c
      · obtain ⟨c, rfl⟩ := hc
        simp only [pointCopies, mem_union, mem_image, mem_univ, true_and] at hx
        rcases hx with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
          refine ⟨P.cutWall (c, q), mem_union_right _ (mem_image_of_mem _ (mem_univ _)), ?_⟩ <;>
          rcases hP.cutWall_corner (c, q) with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> simp [cutWall, ← g1, ← g2]
      · replace hc : ∀ c, v ≠ P.crossingPoint c := fun c h => hc ⟨c, h⟩
        simp only [pointCopies, cutCorner, spotAt_of_forall_ne hc, mem_union, mem_image, mem_univ,
          true_and, or_self] at hx
        obtain ⟨q, rfl⟩ := hx
        by_cases hq : squareAt v q ∈ box D
        · refine ⟨P.cutTriangle (squareAt v q, q),
            mem_union_left _ (mem_image_of_mem _ (mem_cells.2 (.inl hq))), ?_⟩
          simp [cutTriangle, firstCorner, cutCorner, cornerPoint_squareAt, spotAt_of_forall_ne hc]
        · -- a point of the border, on no drawn side
          have hout : ∀ d, ¬P.IsSide v d := fun d hd => hq (by
            have := hP.isSide_bounds hd
            fin_cases q <;> simp [box, boxEnd, squareAt] <;> omega)
          obtain ⟨r, hr⟩ : ∃ r, squareAt v r ∈ box D := by
            obtain ⟨x, y⟩ := v
            simp only [gridPoints, mem_product, mem_Icc] at hv
            rcases lt_or_ge x (boxEnd D) with h | h <;> rcases lt_or_ge y (boxEnd D) with g | g
            exacts [⟨0, by simp [box, squareAt]; omega⟩, ⟨3, by simp [box, squareAt, boxEnd] at *; omega⟩,
              ⟨1, by simp [box, squareAt, boxEnd] at *; omega⟩,
              ⟨2, by simp [box, squareAt, boxEnd] at *; omega⟩]
          refine ⟨P.cutTriangle (squareAt v r, r),
            mem_union_left _ (mem_image_of_mem _ (mem_cells.2 (.inl hr))), ?_⟩
          simp [cutTriangle, firstCorner, cutCorner, cornerPoint_squareAt, spotAt_of_forall_ne hc,
            tag, hout]

omit hP in
/-- The cells: four in each square of the box and one on each unit of its border. -/
private theorem card_cells :
    ((cells D).card : ℤ) = 4 * (boxEnd D + 4) * (boxEnd D + 4) + 4 * (boxEnd D + 4) := by
  have hbe : (0 : ℤ) ≤ boxEnd D := by unfold boxEnd; positivity
  let I := Ico (-4 : ℤ) (boxEnd D)
  let S : Fin 4 → Finset ((ℤ × ℤ) × Fin 4) :=
    ![I.image fun i => ((i, boxEnd D), 0), I.image fun i => ((-5, i), 1),
      I.image fun i => ((i, -5), 2), I.image fun i => ((boxEnd D, i), 3)]
  have hS : cells D = box D ×ˢ univ ∪ univ.biUnion S := by
    ext ⟨⟨x, y⟩, j⟩
    simp only [mem_cells, mem_union, mem_product, mem_univ, and_true, mem_biUnion, true_and]
    refine or_congr_right' fun hbox => ?_
    constructor
    · intro h
      refine ⟨j, ?_⟩
      fin_cases j <;> simp [S, I, box, squareAt, cornerPoint] at hbox h ⊢ <;> omega
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp [S, I] at hi <;> obtain ⟨z, hz, hxy, rfl⟩ := hi <;>
        simp [box, squareAt, cornerPoint] <;> omega
  have hdisj : Disjoint (box D ×ˢ (univ : Finset (Fin 4))) (univ.biUnion S) := by
    simp only [disjoint_left, mem_product, mem_biUnion, mem_univ, and_true, true_and]
    rintro ⟨⟨x, y⟩, j⟩ h ⟨i, hi⟩
    fin_cases i <;> simp [S, I, box] at hi h <;> omega
  have hcard : ∀ i, (S i).card = (boxEnd D + 4).toNat := fun i => by
    fin_cases i <;> refine (card_image_of_injective _ fun a b h => by simpa using h).trans ?_ <;>
      simp [I, sub_neg_eq_add]
  rw [hS, card_union_of_disjoint hdisj, card_biUnion fun i _ j _ hij => ?_, card_product]
  · simp only [hcard, sum_const, card_univ, Fintype.card_fin, box, card_product, Int.card_Ico,
      smul_eq_mul, sub_neg_eq_add]
    push_cast [Int.toNat_of_nonneg (show (0 : ℤ) ≤ boxEnd D + 4 by omega)]
    ring
  · simp only [Function.onFun, disjoint_left]
    intro x hx hx'
    fin_cases i <;> fin_cases j <;> simp [S, I] at hij hx hx' <;>
      obtain ⟨a, -, rfl⟩ := hx <;> simp at hx'

/-- **The Euler characteristic of the surfaces cut along the drawing.** -/
theorem eulerChar_cutTriangles (hn : 0 < D.numCrossings) :
    eulerChar P.cutTriangles = D.numCrossings + 2 := by
  classical
  have hbe : (0 : ℤ) ≤ boxEnd D := by unfold boxEnd; positivity
  -- the triangles
  have hT : (P.cutTriangles.card : ℤ) = (cells D).card + 4 * D.numCrossings := by
    rw [cutTriangles, card_union_of_disjoint, card_image_of_injOn (cutTriangle_injOn hP),
      card_image_of_injective]
    · simp; ring
    · intro k k' e
      have h : ((Spot.over k.1, k.2) : Spot D × Fin 4) ∈ P.cutWall k' := e ▸ by simp [cutWall]
      simp only [cutWall, mem_insert, mem_singleton, cutHub, hub,
        if_pos (hP.squareAt_crossingPoint_mem _ _), Prod.mk.injEq, reduceCtorEq, false_and,
        false_or, or_false, Spot.over.injEq] at h
      exact Prod.ext h.1 h.2
    · simp only [disjoint_left, mem_image, mem_univ, true_and]
      rintro t ⟨a, ha, rfl⟩ ⟨k, hk⟩
      have h1 := hP.degree_verticalEdge k
      have h2 : P.cutTriangle a = P.cutWall k := hk.symm
      have g : P.firstCorner a ∈ P.cutWall k ∧ P.secondCorner a ∈ P.cutWall k := by
        rw [← h2]; simp [cutTriangle]
      simp only [cutWall, mem_insert, mem_singleton] at g
      have key : ∀ x, (x = cutHub D (squareAt (P.crossingPoint k.1) k.2) ∨
          x = (Spot.over k.1, k.2) ∨ x = (Spot.under k.1, k.2)) → ¬x.1.IsHub →
          P.spotFoot x.1 = P.crossingPoint k.1 := by
        rintro x (rfl | rfl | rfl) hx
        exacts [absurd (isHub_hub _) hx, rfl, rfl]
      have g1 := key _ g.1 (not_isHub_spotAt _ _)
      have g2 := key _ g.2 (not_isHub_spotAt _ _)
      simp only [firstCorner, secondCorner, cutCorner, spotFoot_spotAt] at g1 g2
      exact absurd (cornerPoint_injective _ (g1.trans g2.symm)) (by omega)
  -- the boundary
  have hB : ((boundary P.cutTriangles).card : ℤ) =
      ∑ v ∈ gridPoints D, ((P.sidesAt v).card : ℤ) + 4 * D.numCrossings := by
    rw [hP.boundary_cutTriangles, card_union_of_disjoint, card_image_of_injOn,
      card_image_of_injective]
    · rw [← Nat.cast_sum, ← card_sigma]
      have hdarts : ((cells D).filter fun a => P.IsSide (cornerPoint a.1 a.2) a.2).card =
          ((gridPoints D).sigma P.sidesAt).card := by
        refine card_nbij' (fun a => ⟨cornerPoint a.1 a.2, a.2⟩)
          (fun x => (squareAt x.1 x.2, x.2)) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [coe_filter, Set.mem_ofPred_eq] at ha
          have := hP.isSide_bounds ha.2
          simp [sidesAt, gridPoints, boxEnd, Prod.le_def, ha.2]
          omega
        · rintro ⟨v, d⟩ hx
          simp only [coe_sigma, Set.mem_sigma_iff, sidesAt, mem_coe, coe_filter,
            Set.mem_ofPred_eq, mem_univ, true_and] at hx
          have := hP.isSide_bounds hx.2
          simp only [coe_filter, Set.mem_ofPred_eq, cornerPoint_squareAt]
          refine ⟨mem_cells.2 (.inl ?_), hx.2⟩
          fin_cases d <;> simp [box, boxEnd, squareAt] <;> omega
        · exact fun a _ => by simp [squareAt_cornerPoint]
        · rintro ⟨v, d⟩ _; simp [cornerPoint_squareAt]
      simp [hdarts]; ring
    · intro k k' e
      have h : ((Spot.over k.1, k.2) : Spot D × Fin 4) ∈
          ({(Spot.over k'.1, k'.2), (Spot.under k'.1, k'.2)} : Finset (Spot D × Fin 4)) :=
        (congrArg (fun s : Finset (Spot D × Fin 4) => (Spot.over k.1, k.2) ∈ s) e).mp (by simp)
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and, or_false,
        Spot.over.injEq] at h
      exact Prod.ext h.1 h.2
    · intro a ha b hb e
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      refine cutTriangle_injOn hP ha.1 hb.1 ?_
      have hd := hP.degree_sideEdge ha.1
      rw [if_pos ha.2, degree] at hd
      exact card_le_one.1 hd.le _ (mem_filter.2 ⟨mem_union_left _ (mem_image_of_mem _ ha.1),
        by simp [cutTriangle]⟩) _ (mem_filter.2 ⟨mem_union_left _ (mem_image_of_mem _ hb.1),
        by simp only at e; rw [e]; simp [cutTriangle]⟩)
    · simp only [disjoint_left, mem_image, mem_filter, mem_univ, true_and]
      rintro e ⟨a, ⟨ha, hs⟩, rfl⟩ ⟨k, hk⟩
      have g : P.firstCorner a ∈ ({(Spot.over k.1, k.2), (Spot.under k.1, k.2)} :
          Finset (Spot D × Fin 4)) ∧ P.secondCorner a ∈ ({(Spot.over k.1, k.2),
            (Spot.under k.1, k.2)} : Finset (Spot D × Fin 4)) := by rw [hk]; simp
      simp only [mem_insert, mem_singleton] at g
      have key : ∀ x : Spot D × Fin 4, (x = (Spot.over k.1, k.2) ∨ x = (Spot.under k.1, k.2)) →
          P.spotFoot x.1 = P.crossingPoint k.1 := by
        rintro x (rfl | rfl) <;> rfl
      have g1 := key _ g.1
      have g2 := key _ g.2
      simp only [firstCorner, secondCorner, cutCorner, spotFoot_spotAt] at g1 g2
      exact absurd (cornerPoint_injective _ (g1.trans g2.symm)) (by omega)
  -- the vertices
  have hV : 2 * ((vertices P.cutTriangles).card : ℤ) =
      2 * ((boxEnd D + 4) * (boxEnd D + 4)) + 2 + 2 * ((boxEnd D + 5) * (boxEnd D + 5)) +
        ∑ v ∈ gridPoints D, ((P.sidesAt v).card : ℤ) + 10 * D.numCrossings := by
    have hfoot : ∀ v, ∀ x ∈ P.pointCopies v, P.spotFoot x.1 = v ∧ ¬x.1.IsHub := by
      intro v x hx
      simp only [pointCopies, mem_union, mem_image, mem_univ, true_and] at hx
      rcases hx with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
        exact ⟨spotFoot_spotAt v _, not_isHub_spotAt v _⟩
    rw [vertices_cutTriangles hP hn, card_union_of_disjoint, card_union_of_disjoint,
      card_biUnion fun v _ w _ hvw => disjoint_left.2 fun x h h' =>
        hvw ((hfoot v x h).1.symm.trans (hfoot w x h').1),
      card_image_of_injective _ (f := fun s : ℤ × ℤ => ((Spot.centre s, 0) : Spot D × Fin 4))
        (fun a b h => Spot.centre.inj (congrArg Prod.fst h :))]
    · have hsum : ∑ v ∈ gridPoints D, (univ.filter fun c => P.crossingPoint c = v).card =
          D.numCrossings := by
        rw [← card_eq_sum_card_fiberwise (f := P.crossingPoint) (t := gridPoints D) fun c _ => ?_,
          card_univ, Fintype.card_fin]
        have h := hP.crossingPoint_bounds c
        simp [gridPoints, boxEnd, Prod.le_def]
        omega
      have h2 : 2 * ∑ v ∈ gridPoints D, (P.pointCopies v).card =
          2 * (gridPoints D).card + ∑ v ∈ gridPoints D, (P.sidesAt v).card +
            10 * D.numCrossings := by
        rw [mul_sum, sum_congr rfl fun v _ => card_pointCopies hP v, sum_add_distrib,
          sum_add_distrib, ← mul_sum, hsum, sum_const, smul_eq_mul, mul_comm (gridPoints D).card]
      have hg : ((gridPoints D).card : ℤ) = (boxEnd D + 5) * (boxEnd D + 5) := by
        simp only [gridPoints, card_product, Int.card_Icc]
        push_cast [Int.toNat_of_nonneg (show (0 : ℤ) ≤ boxEnd D + 1 - -4 by omega)]
        ring
      have hb : ((box D).card : ℤ) = (boxEnd D + 4) * (boxEnd D + 4) := by
        simp only [box, card_product, Int.card_Ico]
        push_cast [Int.toNat_of_nonneg (show (0 : ℤ) ≤ boxEnd D - -4 by omega)]
        ring
      simp only [card_singleton]
      zify at h2
      push_cast
      linarith
    · simp only [disjoint_left, mem_image, mem_singleton]
      rintro x ⟨s, -, rfl⟩ h
      exact absurd (congrArg Prod.fst h) (by simp)
    · simp only [disjoint_left, mem_union, mem_image, mem_singleton, mem_biUnion]
      rintro x (⟨s, -, rfl⟩ | rfl) ⟨v, -, h⟩ <;> exact (hfoot v _ h).2 trivial
  -- the edges
  have hE : 2 * ((edges P.cutTriangles).card : ℤ) =
      3 * P.cutTriangles.card + (boundary P.cutTriangles).card := by
    have h1 : ∑ e ∈ edges P.cutTriangles, degree P.cutTriangles e + (boundary P.cutTriangles).card
        = 2 * (edges P.cutTriangles).card := by
      rw [boundary, card_filter, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun e he => ?_
      have := hP.degree_cutTriangles_le he
      have := one_le_degree he
      split_ifs with h <;> omega
    rw [sum_degree fun t ht => card_cutTriangle ht] at h1
    omega
  rw [eulerChar]
  rw [card_cells] at hT
  linarith

end IsValid

end Canon.UnorientedDiagram.Layout
