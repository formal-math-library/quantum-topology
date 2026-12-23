import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Pieces
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Connect
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Counting

/-!
# The faces of the two surfaces are discs

In a layout of a spherical alternating code the pieces of the cut surfaces over the regions have
Euler characteristics at most one and their sum is the number of crossings and two, which is the
number of faces. So every piece is a disc, the regions of the white and of the black corners
answer exactly to the faces, and in a reduced code a face meets itself nowhere.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.isDisc_cutRegion`.
* `Canon.UnorientedDiagram.Layout.IsValid.sameRegion_whiteSquare_iff`,
  `Canon.UnorientedDiagram.Layout.IsValid.sameRegion_blackSquare_iff`.
* `Canon.UnorientedDiagram.Layout.IsValid.isDisc_regionTriangles`.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset TriangleSurface Canon.Flyping

variable {D : UnorientedDiagram} (P : D.Layout)

/-- A square of the region of a vertex of the cut surfaces. -/
def cutSquare (x : Spot D × Fin 4) : ℤ × ℤ :=
  match x.1 with
  | .centre s => s
  | .apex => (-5, -5)
  | .point v => squareAt v x.2
  | .over c => squareAt (P.crossingPoint c) x.2
  | .under c => squareAt (P.crossingPoint c) x.2

/-- The region of a vertex of the cut surfaces. -/
def cutLabel (x : Spot D × Fin 4) : Quotient (Relation.EqvGen.setoid P.Beside) :=
  Quotient.mk _ (P.cutSquare x)

variable {P}

/-- The region of a corner is that of the quadrant which it names. -/
theorem sameRegion_cutSquare_corner (v : ℤ × ℤ) (q d : Fin 4) :
    P.SameRegion (P.cutSquare (P.cutCorner v q d)) (squareAt v q) := by
  suffices h : P.cutSquare (P.cutCorner v q d) = squareAt v (P.tag v q) by
    rw [h]; exact (sameRegion_tag v q).symm
  have hf := spotFoot_spotAt (P := P) v d
  have hh := not_isHub_spotAt (P := P) v d
  simp only [cutCorner, cutSquare]
  generalize P.spotAt v d = y at hf hh ⊢
  cases y <;> simp_all [spotFoot, Spot.IsHub]

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The region of a middle vertex is that of its square. -/
theorem sameRegion_cutSquare_hub (s : ℤ × ℤ) :
    P.SameRegion (P.cutSquare (cutHub D s)) s := by
  by_cases hs : s ∈ box D
  · simp only [cutSquare, cutHub, hub, if_pos hs]; exact .refl s
  · simp only [cutSquare, cutHub, hub, if_neg hs]
    exact hP.sameRegion_outside (by simp [box]) hs

/-- The vertices of a triangle of a cell are over the region of its square. -/
theorem sameRegion_of_mem_cutTriangle {a : (ℤ × ℤ) × Fin 4} {x : Spot D × Fin 4}
    (hx : x ∈ P.cutTriangle a) : P.SameRegion (P.cutSquare x) a.1 := by
  simp only [cutTriangle, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hP.sameRegion_cutSquare_hub _
  · exact (sameRegion_cutSquare_corner _ _ _).trans (by rw [squareAt_cornerPoint]; exact .refl _)
  · exact (sameRegion_cutSquare_corner _ _ _).trans (by rw [squareAt_cornerPoint]; exact .refl _)

/-- The vertices of a vertical triangle are over the region of its quadrant. -/
theorem sameRegion_of_mem_cutWall {k : Fin D.numCrossings × Fin 4} {x : Spot D × Fin 4}
    (hx : x ∈ P.cutWall k) :
    P.SameRegion (P.cutSquare x) (squareAt (P.crossingPoint k.1) k.2) := by
  simp only [cutWall, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  exacts [hP.sameRegion_cutSquare_hub _, .refl _, .refl _]

/-- A triangle carries one region. -/
theorem cutLabel_eq_of_mem {t : Finset (Spot D × Fin 4)} (ht : t ∈ P.cutTriangles) :
    ∀ x ∈ t, ∀ y ∈ t, P.cutLabel x = P.cutLabel y := by
  intro x hx y hy
  refine Quotient.sound ?_
  rcases mem_union.1 ht with ht | ht
  · obtain ⟨a, -, rfl⟩ := mem_image.1 ht
    exact (hP.sameRegion_of_mem_cutTriangle hx).trans (hP.sameRegion_of_mem_cutTriangle hy).symm
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    exact (hP.sameRegion_of_mem_cutWall hx).trans (hP.sameRegion_of_mem_cutWall hy).symm

open Classical in
/-- The piece over a region. -/
theorem piece_cutLabel (s : ℤ × ℤ) :
    piece P.cutTriangles P.cutLabel (Quotient.mk _ s) = P.cutRegion s := by
  ext t
  simp only [piece, mem_filter, cutTriangles, mem_union, mem_image, mem_univ, true_and,
    mem_cutRegion, cutLabel, Quotient.eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩ | ⟨k, rfl⟩, h⟩
    · have hm : cutHub D a.1 ∈ P.cutTriangle a := by simp [cutTriangle]
      exact .inl ⟨a, ha, (hP.sameRegion_cutSquare_hub _).symm.trans (h _ hm), rfl⟩
    · have hm : ((Spot.over k.1, k.2) : Spot D × Fin 4) ∈ P.cutWall k := by simp [cutWall]
      exact .inr ⟨k, h _ hm, rfl⟩
  · rintro (⟨a, ha, hr, rfl⟩ | ⟨k, hr, rfl⟩)
    · exact ⟨.inl ⟨a, ha, rfl⟩, fun x hx => (hP.sameRegion_of_mem_cutTriangle hx).trans hr⟩
    · exact ⟨.inr ⟨k, rfl⟩, fun x hx => (hP.sameRegion_of_mem_cutWall hx).trans hr⟩

omit hP in
/-- A vertical triangle of the region of a corner. -/
theorem cutWall_mem_cutRegion {s : ℤ × ℤ} {x : Fin D.numCrossings × Fin 4}
    (h : P.SameRegion s (P.sectorSquare x)) :
    P.cutWall (x.1, P.armDirection x) ∈ P.cutRegion s :=
  mem_cutRegion.2 (.inr ⟨(x.1, P.armDirection x), h.symm, rfl⟩)

/-- Over every region there is a vertical edge, hence a boundary. -/
theorem boundary_cutRegion_nonempty (hn : 0 < D.numCrossings) (s : ℤ × ℤ) :
    (boundary (P.cutRegion s)).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hP.exists_sameRegion_sector hn s
  set k : Fin D.numCrossings × Fin 4 := (x.1, P.armDirection x)
  have he : ({(.over k.1, k.2), (.under k.1, k.2)} : Finset (Spot D × Fin 4)) ∈
      edges (P.cutRegion s) :=
    mem_edges.2 ⟨card_pair (by simp), _, cutWall_mem_cutRegion hx, by simp [cutWall, k]⟩
  refine ⟨_, mem_boundary.2 ⟨he, ?_⟩⟩
  rw [← hP.piece_cutLabel] at he ⊢
  rw [degree_piece (fun t ht => hP.cutLabel_eq_of_mem ht) he, hP.degree_verticalEdge]

/-- No edge of a piece lies in more than two of its triangles. -/
theorem degree_cutRegion_le {s : ℤ × ℤ} {e : Finset (Spot D × Fin 4)}
    (he : e ∈ edges (P.cutRegion s)) : degree (P.cutRegion s) e ≤ 2 := by
  classical
  rw [← hP.piece_cutLabel] at he ⊢
  rw [degree_piece (fun t ht => hP.cutLabel_eq_of_mem ht) he]
  exact hP.degree_cutTriangles_le (edges_mono (filter_subset _ _) he)

omit hP in
/-- The triangles of a piece are triangles. -/
theorem mem_cutTriangles_of_mem_cutRegion {s : ℤ × ℤ} {t : Finset (Spot D × Fin 4)}
    (ht : t ∈ P.cutRegion s) : t ∈ P.cutTriangles := by
  rcases mem_cutRegion.1 ht with ⟨a, ha, -, rfl⟩ | ⟨k, -, rfl⟩
  exacts [mem_union_left _ (mem_image_of_mem _ ha),
    mem_union_right _ (mem_image_of_mem _ (mem_univ _))]

variable (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
include hsph

omit hP in
/-- A spherical code has a crossing. -/
theorem numCrossings_pos_of_isSpherical : 0 < D.numCrossings := by
  by_contra hn
  have : IsEmpty (Fin D.numCrossings × Bool) := by
    rw [show D.numCrossings = 0 by omega]; infer_instance
  have h1 := hsph.1
  rw [classCount, Nat.card_of_isEmpty] at h1
  omega

open Classical in
/-- **The regions answer to the faces, and over each lies a disc.** -/
theorem regions_spec :
    (∀ s, IsDisc (P.cutRegion s)) ∧
    (∀ k l, P.SameRegion (P.whiteSquare k) (P.whiteSquare l) →
      Relation.EqvGen (fun a b => (Frame.ofDiagram h).whiteNext a = b) k l) ∧
    (∀ k l, P.SameRegion (P.blackSquare k) (P.blackSquare l) →
      Relation.EqvGen (fun a b => (Frame.ofDiagram h).under a = b) k l) ∧
    ∀ k l, ¬P.SameRegion (P.whiteSquare k) (P.blackSquare l) := by
  have hn := numCrossings_pos_of_isSpherical h hsph
  have h3 : ∀ t ∈ P.cutTriangles, t.card = 3 := fun t ht => card_cutTriangle ht
  have hf : ∀ t ∈ P.cutTriangles, ∀ x ∈ t, ∀ y ∈ t, P.cutLabel x = P.cutLabel y :=
    fun t ht => hP.cutLabel_eq_of_mem ht
  set S := (vertices P.cutTriangles).image P.cutLabel with hS
  have hle : ∀ s, eulerChar (P.cutRegion s) ≤ 1 := fun s => by
    have := eulerChar_le (T := P.cutRegion s)
      (fun t ht => h3 t (mem_cutTriangles_of_mem_cutRegion ht))
      (fun e he => hP.degree_cutRegion_le he) (hP.isConnected_cutRegion s)
    rwa [if_pos (hP.boundary_cutRegion_nonempty hn s)] at this
  let Qw := Quotient (Relation.EqvGen.setoid fun a b => (Frame.ofDiagram h).whiteNext a = b)
  let Qb := Quotient (Relation.EqvGen.setoid fun a b => (Frame.ofDiagram h).under a = b)
  let φ : Qw ⊕ Qb → Quotient (Relation.EqvGen.setoid P.Beside) := Sum.elim
    (Quotient.lift (fun k => Quotient.mk _ (P.whiteSquare k))
      fun k l hkl => Quotient.sound (hP.sameRegion_whiteSquare h hkl))
    (Quotient.lift (fun k => Quotient.mk _ (P.blackSquare k))
      fun k l hkl => Quotient.sound (hP.sameRegion_blackSquare h hkl))
  have : Fintype (Qw ⊕ Qb) := Fintype.ofFinite _
  have hsub : S ⊆ univ.image φ := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := mem_image.1 hr
    obtain ⟨y, hy⟩ := hP.exists_sameRegion_sector hn (P.cutSquare x)
    obtain ⟨k, hk⟩ := exists_corner_square y
    rcases hk with hk | hk
    · exact mem_image.2 ⟨.inl (Quotient.mk _ k), mem_univ _, Quotient.sound (hk ▸ hy).symm⟩
    · exact mem_image.2 ⟨.inr (Quotient.mk _ k), mem_univ _, Quotient.sound (hk ▸ hy).symm⟩
  have hcard : Fintype.card (Qw ⊕ Qb) = D.numCrossings + 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_sum, add_comm]
    have := hsph.2
    rwa [Fintype.card_fin] at this
  have hsum := sum_eulerChar_piece h3 hf
  rw [← hS, hP.eulerChar_cutTriangles hn] at hsum
  have hone : ∀ r ∈ S, eulerChar (piece P.cutTriangles P.cutLabel r) ≤ 1 := fun r _ => by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    rw [hP.piece_cutLabel]
    exact hle s
  have hS1 : S.card = Fintype.card (Qw ⊕ Qb) := by
    refine le_antisymm ((card_le_card hsub).trans (card_image_le.trans card_univ.le)) ?_
    have := sum_le_card_nsmul S _ (1 : ℤ) hone
    rw [hsum, nsmul_eq_mul, mul_one] at this
    omega
  have hinj : Function.Injective φ := fun a b e =>
    (card_image_iff.1 (le_antisymm card_image_le
      (by rw [card_univ, ← hS1]; exact card_le_card hsub))) (mem_univ a) (mem_univ b) e
  have heach : ∀ r ∈ S, eulerChar (piece P.cutTriangles P.cutLabel r) = 1 := by
    intro r hr
    refine le_antisymm (hone r hr) (not_lt.1 fun hlt => ?_)
    have := sum_lt_sum hone ⟨r, hr, hlt⟩
    rw [hsum, sum_const, hS1, hcard] at this
    simp at this
  refine ⟨fun s => ?_, fun k l e => ?_, fun k l e => ?_, fun k l e => ?_⟩
  · refine isDisc_of_eulerChar_eq_one (fun t ht => h3 t (mem_cutTriangles_of_mem_cutRegion ht))
      (fun e he => hP.degree_cutRegion_le he) (hP.isConnected_cutRegion s)
      (hP.boundary_cutRegion_nonempty hn s) ?_
    obtain ⟨t, ht⟩ := (hP.isConnected_cutRegion s).1
    obtain ⟨v, hv⟩ := card_pos.1
      (show 0 < t.card by rw [h3 t (mem_cutTriangles_of_mem_cutRegion ht)]; omega)
    rw [← hP.piece_cutLabel] at ht ⊢
    obtain ⟨htT, htl⟩ := mem_filter.1 ht
    exact heach _ (mem_image.2 ⟨v, mem_vertices.2 ⟨t, htT, hv⟩, htl v hv⟩)
  · exact Quotient.exact
      (Sum.inl.inj (@hinj (.inl (Quotient.mk _ k)) (.inl (Quotient.mk _ l)) (Quotient.sound e)))
  · exact Quotient.exact
      (Sum.inr.inj (@hinj (.inr (Quotient.mk _ k)) (.inr (Quotient.mk _ l)) (Quotient.sound e)))
  · exact Sum.inl_ne_inr (@hinj (.inl (Quotient.mk _ k)) (.inr (Quotient.mk _ l)) (Quotient.sound e))

/-- **Over every region lies a disc.** -/
theorem isDisc_cutRegion (s : ℤ × ℤ) : IsDisc (P.cutRegion s) := (hP.regions_spec h hsph).1 s

/-- **The regions at white corners answer to the white faces.** -/
theorem sameRegion_whiteSquare_iff {k l : Fin D.numCrossings × Bool} :
    P.SameRegion (P.whiteSquare k) (P.whiteSquare l) ↔
      Relation.EqvGen (fun a b => (Frame.ofDiagram h).whiteNext a = b) k l :=
  ⟨(hP.regions_spec h hsph).2.1 k l, hP.sameRegion_whiteSquare h⟩

/-- **The regions at black corners answer to the black faces.** -/
theorem sameRegion_blackSquare_iff {k l : Fin D.numCrossings × Bool} :
    P.SameRegion (P.blackSquare k) (P.blackSquare l) ↔
      Relation.EqvGen (fun a b => (Frame.ofDiagram h).under a = b) k l :=
  ⟨(hP.regions_spec h hsph).2.2.1 k l, hP.sameRegion_blackSquare h⟩

/-- No region is white and black. -/
theorem not_sameRegion_white_black (k l : Fin D.numCrossings × Bool) :
    ¬P.SameRegion (P.whiteSquare k) (P.blackSquare l) := (hP.regions_spec h hsph).2.2.2 k l

/-- The two squares at a drawn side lie in different regions. -/
theorem not_sameRegion_of_isSide {v : ℤ × ℤ} {d : Fin 4} (hs : P.IsSide v d) :
    ¬P.SameRegion (squareAt v d) (squareAt v (d - 1)) := by
  intro e
  rcases hP.hasCorners_of_isSide hs with ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ | ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  · exact hP.not_sameRegion_white_black h hsph k l (hk.symm.trans (e.trans hl))
  · exact hP.not_sameRegion_white_black h hsph l k (hl.symm.trans (e.symm.trans hk))

variable (hred : (Frame.ofDiagram h).IsReduced)
include hred

/-- The four corners at a crossing lie in four regions. -/
theorem eq_of_sameRegion_sectorSquare {c : Fin D.numCrossings} {a b : Fin 4}
    (e : P.SameRegion (P.sectorSquare (c, a)) (P.sectorSquare (c, b))) : a = b := by
  have h13 : ¬P.SameRegion (P.sectorSquare (c, 1)) (P.sectorSquare (c, 3)) := fun g =>
    (hred (c, true)).2 ((hP.sameRegion_whiteSquare_iff h hsph (l := (c, false))).1 g)
  have h02 : ¬P.SameRegion (P.sectorSquare (c, 0)) (P.sectorSquare (c, 2)) := fun g =>
    (hred (c, false)).1 ((hP.sameRegion_blackSquare_iff h hsph (l := (c, true))).1 g)
  have hwb := fun i j => hP.not_sameRegion_white_black h hsph (c, i) (c, j)
  have h10 : ¬P.SameRegion (P.sectorSquare (c, 1)) (P.sectorSquare (c, 0)) := hwb true false
  have h12 : ¬P.SameRegion (P.sectorSquare (c, 1)) (P.sectorSquare (c, 2)) := hwb true true
  have h30 : ¬P.SameRegion (P.sectorSquare (c, 3)) (P.sectorSquare (c, 0)) := hwb false false
  have h32 : ¬P.SameRegion (P.sectorSquare (c, 3)) (P.sectorSquare (c, 2)) := hwb false true
  have key : ∀ x y : Fin 4, x < y →
      ¬P.SameRegion (P.sectorSquare (c, x)) (P.sectorSquare (c, y)) := by
    intro x y hxy g
    match x, y with
    | 0, 1 => exact h10 g.symm
    | 0, 2 => exact h02 g
    | 0, 3 => exact h30 g.symm
    | 1, 2 => exact h12 g
    | 1, 3 => exact h13 g
    | 2, 3 => exact h32 g.symm
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      exact absurd hxy (by decide)
  rcases lt_trichotomy a b with hlt | heq | hlt
  exacts [absurd e (key a b hlt), heq, absurd e.symm (key b a hlt)]

/-- At one lattice point two quadrants of one region name one side. -/
theorem tag_eq_of_sameRegion {v : ℤ × ℤ} {q q' : Fin 4}
    (e : P.SameRegion (squareAt v q) (squareAt v q')) : P.tag v q = P.tag v q' := by
  rcases hP.sides_cases v with hno | ⟨x, y, hxy, hg⟩ | ⟨c, rfl⟩
  · simp [tag, hno]
  · have hx := (hg x).2 (.inl rfl)
    have hy := (hg y).2 (.inr rfl)
    have ht := fun r => (hg _).1 (isSide_tag (P := P) (q := r) ⟨x, hx⟩)
    have e' : P.SameRegion (squareAt v (P.tag v q)) (squareAt v (P.tag v q')) :=
      (sameRegion_tag v q).symm.trans (e.trans (sameRegion_tag v q'))
    have hne : ¬P.SameRegion (squareAt v x) (squareAt v y) := fun g =>
      hP.not_sameRegion_of_isSide h hsph hx
        (g.trans (sameRegion_turn hxy fun k hk => (hg k).1 hk).symm)
    rcases ht q with e1 | e1 <;> rcases ht q' with e2 | e2 <;> rw [e1, e2] at e' ⊢
    · exact absurd e' hne
    · exact absurd e'.symm hne
  · have key : ∀ r : Fin 4, squareAt (P.crossingPoint c) r =
        P.sectorSquare (c, r + P.first c + 2) := fun r => by
      simp only [sectorSquare, armDirection]
      rw [show r + P.first c + 2 - P.first c + 2 = r by omega]
    rw [key, key] at e
    have := hP.eq_of_sameRegion_sectorSquare h hsph hred e
    rw [hP.tag_crossingPoint, hP.tag_crossingPoint]
    omega

omit hsph hred in
/-- The vertices of the cut surfaces are middle vertices and corners. -/
theorem eq_cutHub_or_cutCorner {x : Spot D × Fin 4} (hx : x ∈ vertices P.cutTriangles) :
    (∃ u, x = cutHub D u) ∨ ∃ v q d, x = P.cutCorner v q d := by
  obtain ⟨t, ht, hxt⟩ := mem_vertices.1 hx
  rcases mem_union.1 ht with ht | ht
  · obtain ⟨a, -, rfl⟩ := mem_image.1 ht
    simp only [cutTriangle, mem_insert, mem_singleton] at hxt
    rcases hxt with rfl | rfl | rfl
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, _, _, rfl⟩, .inr ⟨_, _, _, rfl⟩]
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    simp only [cutWall, mem_insert, mem_singleton] at hxt
    rcases hxt with rfl | rfl | rfl
    · exact .inl ⟨_, rfl⟩
    all_goals
      rcases hP.cutWall_corner k with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
        first | exact .inr ⟨_, _, _, g1⟩ | exact .inr ⟨_, _, _, g2⟩

/-- **In a reduced code the piece over a region is glued nowhere to itself.** -/
theorem fst_injOn_cutRegion (s : ℤ × ℤ) :
    Set.InjOn Prod.fst (↑(vertices (P.cutRegion s)) : Set (Spot D × Fin 4)) := by
  intro x hx y hy e
  classical
  rw [mem_coe] at hx hy
  have hsub : vertices (P.cutRegion s) ⊆ vertices P.cutTriangles :=
    vertices_mono fun t ht => mem_cutTriangles_of_mem_cutRegion ht
  have hl : ∀ z ∈ vertices (P.cutRegion s), P.SameRegion (P.cutSquare z) s := fun z hz => by
    rw [← hP.piece_cutLabel] at hz
    obtain ⟨t, ht, hzt⟩ := mem_vertices.1 hz
    exact Quotient.exact ((mem_filter.1 ht).2 z hzt)
  have hxy := (hl x hx).trans (hl y hy).symm
  rcases hP.eq_cutHub_or_cutCorner (hsub hx) with ⟨u, rfl⟩ | ⟨v, q, d, rfl⟩ <;>
    rcases hP.eq_cutHub_or_cutCorner (hsub hy) with ⟨u', rfl⟩ | ⟨v', q', d', rfl⟩
  · exact Prod.ext e rfl
  · have e' : hub D u = P.spotAt v' d' := e
    exact absurd (e' ▸ isHub_hub (D := D) u) (not_isHub_spotAt v' d')
  · have e' : hub D u' = P.spotAt v d := e.symm
    exact absurd (e' ▸ isHub_hub (D := D) u') (not_isHub_spotAt v d)
  · obtain rfl : v = v' := by
      have := congrArg P.spotFoot e
      simpa [cutCorner, spotFoot_spotAt] using this
    exact Prod.ext e (hP.tag_eq_of_sameRegion h hsph hred
      ((sameRegion_cutSquare_corner v q d).symm.trans
        (hxy.trans (sameRegion_cutSquare_corner v q' d'))))

omit hP hsph hred in
/-- The triangles over a region are those of its piece. -/
theorem regionTriangles_eq_image (s : ℤ × ℤ) :
    P.regionTriangles s = (P.cutRegion s).image (Finset.image Prod.fst) := by
  classical
  simp only [regionTriangles, cutRegion, image_union, image_image]
  congr 1 <;> refine image_congr fun a _ => ?_ <;>
    simp [cutTriangle, cutWall, sideTriangle, wallTriangle, cutHub, firstCorner, secondCorner,
      cutCorner]

/-- **The faces are discs.** -/
theorem isDisc_regionTriangles (s : ℤ × ℤ) : IsDisc (P.regionTriangles s) := by
  have hd := hP.isDisc_cutRegion h hsph s
  have hr := hP.fst_injOn_cutRegion h hsph hred s
  rw [regionTriangles_eq_image]
  refine ⟨hd.toIsSurface.image hr, hd.connected.image hr, ?_, ?_⟩
  · rw [boundary_image hr]; exact hd.boundary_nonempty.image _
  · rw [eulerChar_image hr]; exact hd.eulerChar_eq

/-- The white faces are discs. -/
theorem isDisc_whiteFace (k : Fin D.numCrossings × Bool) : IsDisc (P.whiteFace k) :=
  hP.isDisc_regionTriangles h hsph hred _

/-- The black faces are discs. -/
theorem isDisc_blackFace (k : Fin D.numCrossings × Bool) : IsDisc (P.blackFace k) :=
  hP.isDisc_regionTriangles h hsph hred _

end IsValid

end Canon.UnorientedDiagram.Layout
