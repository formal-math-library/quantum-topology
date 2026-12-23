import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Tetrahedra
import Mathlib.Data.Finset.Prod

/-!
# The frontier of a set of vertices in a set of tetrahedra

A finite set of four-element sets is read as a three-dimensional complex. A set `A` of its
vertices cuts every mixed tetrahedron in a triangle or a quadrilateral; with an ordering of the
vertices each quadrilateral is cut along a diagonal. The triangles so obtained form a surface
whose vertices are the mixed edges, and whose Euler characteristic is the alternating count of the
mixed simplices.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [LinearOrder α] {A q u : Finset α} {Q : Finset (Finset α)}
  {X Y Y' : Finset (α × α)}

/-- A set with elements both in `A` and outside it. -/
abbrev IsMixed (A s : Finset α) : Prop := (s ∩ A).Nonempty ∧ (s \ A).Nonempty

/-- The pairs of an element in `A` and one outside it. -/
def grid (A s : Finset α) : Finset (α × α) := (s ∩ A) ×ˢ (s \ A)

/-- All coordinates of a set of pairs. -/
def coords (X : Finset (α × α)) : Finset α := X.image Prod.fst ∪ X.image Prod.snd

/-- No two of the pairs are ordered oppositely by their two coordinates. -/
abbrev IsMonotone (X : Finset (α × α)) : Prop := ∀ p ∈ X, ∀ p' ∈ X, p.1 < p'.1 → p.2 ≤ p'.2

/-- The triangles into which the cut through a tetrahedron is divided. -/
def cells (A q : Finset α) : Finset (Finset (α × α)) :=
  ((grid A q).powersetCard 3).filter IsMonotone

/-- The pairs common to all triangles of the cut through a tetrahedron. -/
def diagonal (A q : Finset α) : Finset (α × α) :=
  (grid A q).filter fun p => ∀ Y ∈ cells A q, p ∈ Y

/-- The frontier of a set of vertices: the triangles of all cuts. -/
def frontier (Q : Finset (Finset α)) (A : Finset α) : Finset (Finset (α × α)) :=
  Q.biUnion (cells A)

/-- The two sides of a set. -/
theorem card_inter_add_card_sdiff' (A s : Finset α) : (s ∩ A).card + (s \ A).card = s.card :=
  card_inter_add_card_sdiff s A

/-- The coordinates of a mixed grid are the set. -/
theorem coords_grid {s : Finset α} (hs : IsMixed A s) : coords (grid A s) = s := by
  rw [coords, grid, product_image_fst hs.2, product_image_snd hs.1, union_comm, sdiff_union_inter]

/-- Bigger sets have bigger grids. -/
theorem grid_mono {s s' : Finset α} (h : s ⊆ s') : grid A s ⊆ grid A s' :=
  product_subset_product (inter_subset_inter h subset_rfl) (sdiff_subset_sdiff h subset_rfl)

/-- More pairs have more coordinates. -/
theorem coords_mono (h : X ⊆ Y) : coords X ⊆ coords Y :=
  union_subset_union (image_subset_image h) (image_subset_image h)

/-- A set of pairs with one coordinate on one side of a tetrahedron is monotone. -/
theorem isMonotone_of_card_one (h : (q ∩ A).card = 1 ∨ (q \ A).card = 1) (hX : X ⊆ grid A q) :
    IsMonotone X := by
  intro p hp p' hp' hlt
  have h1 := mem_product.1 (hX hp)
  have h2 := mem_product.1 (hX hp')
  rcases h with h | h
  · exact absurd (card_le_one.1 h.le _ h1.1 _ h2.1) hlt.ne
  · exact (card_le_one.1 h.le _ h1.2 _ h2.2).le

/-- The cut through a mixed tetrahedron is a triangle, or a quadrilateral with its diagonal. -/
theorem cells_cases (hq : q.card = 4) (hm : IsMixed A q) :
    (((q ∩ A).card = 1 ∨ (q \ A).card = 1) ∧ cells A q = {grid A q}) ∨
      ∃ x x' y y', x < x' ∧ y < y' ∧ q ∩ A = {x, x'} ∧ q \ A = {y, y'} ∧
        cells A q = {{(x, y), (x', y), (x', y')}, {(x, y), (x, y'), (x', y')}} ∧
        ({(x, y), (x', y), (x', y')} : Finset (α × α)) ≠ {(x, y), (x, y'), (x', y')} := by
  have hsum := card_inter_add_card_sdiff' A q
  have h1 : 0 < (q ∩ A).card := hm.1.card_pos
  have h2 : 0 < (q \ A).card := hm.2.card_pos
  by_cases h : (q ∩ A).card = 1 ∨ (q \ A).card = 1
  · refine .inl ⟨h, ?_⟩
    have hc : (grid A q).card = 3 := by
      rw [grid, card_product]
      rcases h with h | h <;> rw [h] <;> omega
    rw [cells, ← hc, powersetCard_self, filter_singleton,
      if_pos (isMonotone_of_card_one h subset_rfl)]
  · have hP : (q ∩ A).card = 2 := by omega
    have hM : (q \ A).card = 2 := by omega
    obtain ⟨a, b, hab, hP'⟩ := card_eq_two.1 hP
    obtain ⟨c, d, hcd, hM'⟩ := card_eq_two.1 hM
    obtain ⟨x, x', hx, hPx⟩ : ∃ x x', x < x' ∧ q ∩ A = {x, x'} := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨a, b, hlt, hP'⟩
      · exact ⟨b, a, hlt, hP'.trans (Finset.pair_comm a b)⟩
    obtain ⟨y, y', hy, hMy⟩ : ∃ y y', y < y' ∧ q \ A = {y, y'} := by
      rcases lt_or_gt_of_ne hcd with hlt | hlt
      · exact ⟨c, d, hlt, hM'⟩
      · exact ⟨d, c, hlt, hM'.trans (Finset.pair_comm c d)⟩
    refine .inr ⟨x, x', y, y', hx, hy, hPx, hMy, ?_, fun he => ?_⟩
    · ext Y
      simp only [cells, mem_filter, mem_powersetCard, mem_insert, mem_singleton, grid, hPx, hMy]
      constructor
      · rintro ⟨⟨hsub, hc⟩, hmono⟩
        have hnot : ¬ ((x, y') ∈ Y ∧ (x', y) ∈ Y) := fun h =>
          absurd (hmono _ h.1 _ h.2 hx) (not_le.2 hy)
        rcases not_and_or.1 hnot with h | h
        · refine .inl (eq_of_subset_of_card_le (fun p hp => ?_) ?_)
          · have := hsub hp
            simp only [mem_product, mem_insert, mem_singleton] at this ⊢
            grind
          · rw [hc]
            exact card_le_three
        · refine .inr (eq_of_subset_of_card_le (fun p hp => ?_) ?_)
          · have := hsub hp
            simp only [mem_product, mem_insert, mem_singleton] at this ⊢
            grind
          · rw [hc]
            exact card_le_three
      · rintro (rfl | rfl) <;>
          refine ⟨⟨?_, card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩⟩, ?_⟩ <;>
          simp [insert_subset_iff, IsMonotone, hx.ne, hy.ne, hy.le, hx.not_gt]
    · have : (x', y) ∈ ({(x, y), (x, y'), (x', y')} : Finset (α × α)) := he ▸ by simp
      simp [hx.ne', hy.ne] at this

/-- A triangle of a cut lies in the grid of a mixed tetrahedron. -/
theorem mem_cells (hY : Y ∈ cells A q) : Y ⊆ grid A q ∧ Y.card = 3 ∧ IsMixed A q := by
  obtain ⟨⟨hs, hc⟩, -⟩ : (Y ⊆ grid A q ∧ Y.card = 3) ∧ IsMonotone Y := by
    simpa [cells] using hY
  have hne : (grid A q).Nonempty := (card_pos.1 (by omega : 0 < Y.card)).mono hs
  exact ⟨hs, hc, nonempty_product.1 hne⟩

/-- A triangle of a cut has the vertices of the tetrahedron as coordinates. -/
theorem coords_of_mem_cells (hq : q.card = 4) (hY : Y ∈ cells A q) :
    Y.image Prod.fst = q ∩ A ∧ Y.image Prod.snd = q \ A ∧ coords Y = q := by
  have h : Y.image Prod.fst = q ∩ A ∧ Y.image Prod.snd = q \ A := by
    rcases cells_cases hq (mem_cells hY).2.2 with ⟨-, he⟩ | ⟨x, x', y, y', -, -, hP, hM, he, -⟩
    · rw [he, mem_singleton] at hY
      subst hY
      exact ⟨product_image_fst (mem_cells (q := q) (he ▸ mem_singleton_self _)).2.2.2,
        product_image_snd (mem_cells (q := q) (he ▸ mem_singleton_self _)).2.2.1⟩
    · rw [he, mem_insert, mem_singleton] at hY
      rcases hY with rfl | rfl <;> simp [hP, hM]
  exact ⟨h.1, h.2, by rw [coords, h.1, h.2, union_comm, sdiff_union_inter]⟩

/-- A monotone part of a grid lies in a triangle of the cut. -/
theorem exists_cell_superset (hq : q.card = 4) (hm : IsMixed A q) (hX : X ⊆ grid A q)
    (hmono : IsMonotone X) : ∃ Y ∈ cells A q, X ⊆ Y := by
  rcases cells_cases hq hm with ⟨-, he⟩ | ⟨x, x', y, y', hx, hy, hP, hM, he, -⟩
  · exact ⟨_, by simp [he], hX⟩
  · have hnot : ¬ ((x, y') ∈ X ∧ (x', y) ∈ X) := fun h =>
      absurd (hmono _ h.1 _ h.2 hx) (not_le.2 hy)
    simp only [grid, hP, hM] at hX
    rcases not_and_or.1 hnot with h | h
    · refine ⟨{(x, y), (x', y), (x', y')}, by simp [he], fun p hp => ?_⟩
      have := hX hp
      simp only [mem_product, mem_insert, mem_singleton] at this ⊢
      grind
    · refine ⟨{(x, y), (x, y'), (x', y')}, by simp [he], fun p hp => ?_⟩
      have := hX hp
      simp only [mem_product, mem_insert, mem_singleton] at this ⊢
      grind

/-- A pair in a grid lies in a triangle of the cut. -/
theorem exists_cell_mem (hq : q.card = 4) {p : α × α} (hp : p ∈ grid A q) :
    ∃ Y ∈ cells A q, p ∈ Y := by
  obtain ⟨Y, hY, h⟩ := exists_cell_superset (X := {p}) hq (nonempty_product.1 ⟨p, hp⟩)
    (singleton_subset_iff.2 hp) (by simp [IsMonotone])
  exact ⟨Y, hY, singleton_subset_iff.1 h⟩

/-- The grid of a mixed triangle is an edge. -/
theorem card_grid_of_card_three (hu : u.card = 3) (hm : IsMixed A u) :
    (grid A u).card = 2 ∧ IsMonotone (grid A u) := by
  have hsum := card_inter_add_card_sdiff' A u
  have h1 : 0 < (u ∩ A).card := hm.1.card_pos
  have h2 : 0 < (u \ A).card := hm.2.card_pos
  have h : (u ∩ A).card = 1 ∨ (u \ A).card = 1 := by omega
  refine ⟨?_, isMonotone_of_card_one h subset_rfl⟩
  rw [grid, card_product]
  rcases h with h | h <;> rw [h] <;> omega

/-- The cut through a mixed triangle is an edge of a single triangle of the cut through each
tetrahedron around it. -/
theorem existsUnique_cell_superset (hq : q.card = 4) (hu : u.card = 3) (huq : u ⊆ q)
    (hm : IsMixed A u) : ∃! Y, Y ∈ cells A q ∧ grid A u ⊆ Y := by
  have hmq : IsMixed A q :=
    ⟨hm.1.mono (inter_subset_inter huq subset_rfl), hm.2.mono (sdiff_subset_sdiff huq subset_rfl)⟩
  obtain ⟨Y, hY, hsub⟩ := exists_cell_superset hq hmq (grid_mono huq)
    (card_grid_of_card_three hu hm).2
  refine ⟨Y, ⟨hY, hsub⟩, ?_⟩
  rintro Y' ⟨hY', hsub'⟩
  by_contra hne
  rcases cells_cases hq hmq with ⟨-, he⟩ | ⟨x, x', y, y', hx, hy, hP, hM, he, -⟩
  · simp [he] at hY hY'
    exact hne (hY'.trans hY.symm)
  · have hd : grid A u ⊆ {(x, y), (x', y')} := fun p hp => by
      have hp1 := hsub hp
      have hp2 := hsub' hp
      simp only [he, mem_insert, mem_singleton] at hY hY'
      rcases hY with rfl | rfl <;> rcases hY' with rfl | rfl <;>
        simp only [mem_insert, mem_singleton] at hp1 hp2 ⊢ <;> grind
    have h := coords_mono hd
    rw [coords_grid hm] at h
    have heq := eq_of_subset_of_card_le hd
      (card_le_two.trans (card_grid_of_card_three hu hm).1.ge)
    have h' : coords (grid A u) = q := by
      rw [heq, coords]
      conv_rhs => rw [← sdiff_union_inter q A, hP, hM, union_comm]
      simp
    rw [coords_grid hm] at h'
    subst h'
    omega

/-- The diagonal of a quadrilateral joins the least pair to the greatest. -/
theorem diagonal_eq {x x' y y' : α} (hx : x ≠ x') (hy : y ≠ y') (hP : q ∩ A = {x, x'})
    (hM : q \ A = {y, y'})
    (he : cells A q = {{(x, y), (x', y), (x', y')}, {(x, y), (x, y'), (x', y')}}) :
    diagonal A q = {(x, y), (x', y')} := by
  ext ⟨a, b⟩
  simp only [diagonal, mem_filter, he, forall_eq_or_imp, mem_singleton, forall_eq, grid, hP, hM,
    mem_product, mem_insert, Prod.mk.injEq]
  grind

/-- An edge of a cut is the cut through a mixed triangle or a diagonal. -/
theorem edge_cases (hq : q.card = 4) (hY : Y ∈ cells A q) (hX : X ⊆ Y) (hc : X.card = 2) :
    (∃ u, u.card = 3 ∧ u ⊆ q ∧ IsMixed A u ∧ X = grid A u) ∨
      ((cells A q).card = 2 ∧ X = diagonal A q) := by
  obtain ⟨p, p', hne, rfl⟩ := card_eq_two.1 hc
  have hp := mem_product.1 ((mem_cells hY).1 (hX (mem_insert_self p {p'})))
  have hp' := mem_product.1 ((mem_cells hY).1 (hX (by simp : p' ∈ ({p, p'} : Finset (α × α)))))
  simp only [mem_inter, mem_sdiff] at hp hp'
  by_cases h1 : p.1 = p'.1
  · have h2 : p.2 ≠ p'.2 := fun h => hne (Prod.ext h1 h)
    have hi : ({p.1, p.2, p'.2} : Finset α) ∩ A = {p.1} := by
      ext a
      simp only [mem_inter, mem_insert, mem_singleton]
      grind
    have hs : ({p.1, p.2, p'.2} : Finset α) \ A = {p.2, p'.2} := by
      ext a
      simp only [mem_sdiff, mem_insert, mem_singleton]
      grind
    refine .inl ⟨{p.1, p.2, p'.2}, ?_, ?_, ⟨by simp [hi], by simp [hs]⟩, ?_⟩
    · exact card_eq_three.2 ⟨_, _, _, by grind, by grind, h2, rfl⟩
    · simp [insert_subset_iff, hp.1.1, hp.2.1, hp'.2.1]
    · rw [grid, hi, hs]
      ext r
      simp only [mem_insert, mem_singleton, mem_product, Prod.ext_iff]
      grind
  by_cases h2 : p.2 = p'.2
  · have hi : ({p.1, p'.1, p.2} : Finset α) ∩ A = {p.1, p'.1} := by
      ext a
      simp only [mem_inter, mem_insert, mem_singleton]
      grind
    have hs : ({p.1, p'.1, p.2} : Finset α) \ A = {p.2} := by
      ext a
      simp only [mem_sdiff, mem_insert, mem_singleton]
      grind
    refine .inl ⟨{p.1, p'.1, p.2}, ?_, ?_, ⟨by simp [hi], by simp [hs]⟩, ?_⟩
    · exact card_eq_three.2 ⟨_, _, _, h1, by grind, by grind, rfl⟩
    · simp [insert_subset_iff, hp.1.1, hp.2.1, hp'.1.1]
    · rw [grid, hi, hs]
      ext r
      simp only [mem_insert, mem_singleton, mem_product, Prod.ext_iff]
      grind
  · have hmY : IsMonotone Y := (mem_filter.1 hY).2
    rcases cells_cases hq (mem_cells hY).2.2 with
      ⟨h | h, -⟩ | ⟨x, x', y, y', hx, hy, hP, hM, he, hne12⟩
    · exact absurd (card_le_one.1 h.le _ (mem_inter.2 hp.1) _ (mem_inter.2 hp'.1)) h1
    · exact absurd (card_le_one.1 h.le _ (mem_sdiff.2 hp.2) _ (mem_sdiff.2 hp'.2)) h2
    · refine .inr ⟨by rw [he, card_pair hne12], ?_⟩
      have ha := mem_inter.2 hp.1
      have ha' := mem_inter.2 hp'.1
      have hb := mem_sdiff.2 hp.2
      have hb' := mem_sdiff.2 hp'.2
      rw [hP] at ha ha'
      rw [hM] at hb hb'
      have hm1 := hmY p (hX (by simp)) p' (hX (by simp))
      have hm2 := hmY p' (hX (by simp)) p (hX (by simp))
      simp only [mem_insert, mem_singleton] at ha ha' hb hb'
      rw [diagonal_eq hx.ne hy.ne hP hM he]
      rcases ha with ha | ha <;> rcases ha' with ha' | ha' <;> rcases hb with hb | hb <;>
        rcases hb' with hb' | hb'
      all_goals first
        | exact absurd (ha.trans ha'.symm) h1
        | exact absurd (hb.trans hb'.symm) h2
        | rw [show p = (_, _) from Prod.ext ha hb, show p' = (_, _) from Prod.ext ha' hb']
          exact Finset.pair_comm _ _
        | exact absurd (hm1 (ha ▸ ha' ▸ hx)) (by rw [hb, hb']; exact not_le.2 hy)
        | exact absurd (hm2 (ha ▸ ha' ▸ hx)) (by rw [hb, hb']; exact not_le.2 hy)
        | rw [show p = (_, _) from Prod.ext ha hb, show p' = (_, _) from Prod.ext ha' hb']

/-- The diagonal of a quadrilateral is shared by its two triangles. -/
theorem diagonal_spec (hq : q.card = 4) (h2 : (cells A q).card = 2) :
    (diagonal A q).card = 2 ∧ coords (diagonal A q) = q ∧
      ∀ Y ∈ cells A q, diagonal A q ⊆ Y := by
  obtain ⟨Y, hY⟩ := card_pos.1 (by omega : 0 < (cells A q).card)
  refine ⟨?_, ?_, fun Y hY p hp => (mem_filter.1 hp).2 Y hY⟩ <;>
  rcases cells_cases hq (mem_cells hY).2.2 with ⟨-, he⟩ | ⟨x, x', y, y', hx, hy, hP, hM, he, -⟩
  · simp [he] at h2
  · rw [diagonal_eq hx.ne hy.ne hP hM he, card_pair (by simp [hx.ne])]
  · simp [he] at h2
  · rw [diagonal_eq hx.ne hy.ne hP hM he, coords]
    conv_rhs => rw [← sdiff_union_inter q A, hP, hM, union_comm]
    simp

/-- The cut through a mixed tetrahedron has one or two triangles. -/
theorem card_cells (hq : q.card = 4) (hm : IsMixed A q) :
    (cells A q).card = 1 ∨ (cells A q).card = 2 := by
  rcases cells_cases hq hm with ⟨-, he⟩ | ⟨x, x', y, y', -, -, -, -, he, hne⟩
  · simp [he]
  · simp [he, card_pair hne]

section Surface

variable (h4 : ∀ q ∈ Q, q.card = 4)

/-- Membership in the frontier. -/
theorem mem_frontier : Y ∈ frontier Q A ↔ ∃ q ∈ Q, Y ∈ cells A q := mem_biUnion

/-- The triangles of the frontier have three vertices. -/
theorem card_of_mem_frontier (hY : Y ∈ frontier Q A) : Y.card = 3 :=
  let ⟨_, _, hY⟩ := mem_frontier.1 hY
  (mem_cells hY).2.1

include h4 in
/-- An edge of the frontier is the cut through a mixed triangle or a diagonal. -/
theorem mem_edges_frontier :
    X ∈ edges (frontier Q A) ↔
      (∃ u, u.card = 3 ∧ IsMixed A u ∧ (∃ q ∈ Q, u ⊆ q) ∧ X = grid A u) ∨
        ∃ q ∈ Q, (cells A q).card = 2 ∧ X = diagonal A q := by
  constructor
  · intro hX
    obtain ⟨hc, Y, hY, hXY⟩ := mem_edges.1 hX
    obtain ⟨q, hq, hY⟩ := mem_frontier.1 hY
    rcases edge_cases (h4 q hq) hY hXY hc with ⟨u, hu, huq, hm, rfl⟩ | ⟨h2, rfl⟩
    · exact .inl ⟨u, hu, hm, ⟨q, hq, huq⟩, rfl⟩
    · exact .inr ⟨q, hq, h2, rfl⟩
  · rintro (⟨u, hu, hm, ⟨q, hq, huq⟩, rfl⟩ | ⟨q, hq, h2, rfl⟩)
    · obtain ⟨Y, ⟨hY, hsub⟩, -⟩ := existsUnique_cell_superset (h4 q hq) hu huq hm
      exact mem_edges.2 ⟨(card_grid_of_card_three hu hm).1, Y, mem_frontier.2 ⟨q, hq, hY⟩, hsub⟩
    · obtain ⟨hc, -, hsub⟩ := diagonal_spec (h4 q hq) h2
      obtain ⟨Y, hY⟩ := card_pos.1 (by omega : 0 < (cells A q).card)
      exact mem_edges.2 ⟨hc, Y, mem_frontier.2 ⟨q, hq, hY⟩, hsub Y hY⟩

include h4 in
/-- The cut through a mixed triangle lies in as many triangles as the triangle in tetrahedra. -/
theorem degree_grid (hu : u.card = 3) (hm : IsMixed A u) :
    degree (frontier Q A) (grid A u) = degree Q u := by
  rw [degree, degree]
  refine (card_bij (fun Y _ => coords Y) ?_ ?_ ?_)
  · intro Y hY
    rw [mem_filter, mem_frontier] at hY
    obtain ⟨⟨q, hq, hYq⟩, hsub⟩ := hY
    rw [mem_filter, (coords_of_mem_cells (h4 q hq) hYq).2.2]
    refine ⟨hq, ?_⟩
    rw [← coords_grid hm, ← (coords_of_mem_cells (h4 q hq) hYq).2.2]
    exact coords_mono hsub
  · intro Y hY Y' hY' he
    rw [mem_filter, mem_frontier] at hY hY'
    obtain ⟨⟨q, hq, hYq⟩, hsub⟩ := hY
    obtain ⟨⟨q', hq', hYq'⟩, hsub'⟩ := hY'
    obtain rfl : q = q' := by
      rwa [(coords_of_mem_cells (h4 q hq) hYq).2.2, (coords_of_mem_cells (h4 q' hq') hYq').2.2]
        at he
    have huq : u ⊆ q := by
      rw [← coords_grid hm, ← (coords_of_mem_cells (h4 q hq) hYq).2.2]
      exact coords_mono hsub
    exact (existsUnique_cell_superset (h4 q hq) hu huq hm).unique ⟨hYq, hsub⟩ ⟨hYq', hsub'⟩
  · intro q hq
    rw [mem_filter] at hq
    obtain ⟨Y, ⟨hY, hsub⟩, -⟩ := existsUnique_cell_superset (h4 q hq.1) hu hq.2 hm
    exact ⟨Y, mem_filter.2 ⟨mem_frontier.2 ⟨q, hq.1, hY⟩, hsub⟩,
      (coords_of_mem_cells (h4 q hq.1) hY).2.2⟩

include h4 in
/-- A diagonal lies in the two triangles of its quadrilateral. -/
theorem degree_diagonal (hq : q ∈ Q) (h2 : (cells A q).card = 2) :
    degree (frontier Q A) (diagonal A q) = 2 := by
  obtain ⟨-, hs, hsub⟩ := diagonal_spec (h4 q hq) h2
  have : (frontier Q A).filter (diagonal A q ⊆ ·) = cells A q := by
    ext Y
    rw [mem_filter, mem_frontier]
    refine ⟨fun h => ?_, fun h => ⟨⟨q, hq, h⟩, hsub Y h⟩⟩
    obtain ⟨⟨q', hq', hY⟩, hd⟩ := h
    have hqq : q ⊆ q' := by
      have := coords_mono hd
      rwa [hs, (coords_of_mem_cells (h4 q' hq') hY).2.2] at this
    rwa [eq_of_subset_of_card_le hqq (by rw [h4 q hq, h4 q' hq'])]
  rw [degree, this, h2]

include h4 in
/-- The boundary of the frontier consists of the cuts through the mixed triangles that lie in a
single tetrahedron. -/
theorem mem_boundary_frontier :
    X ∈ boundary (frontier Q A) ↔
      ∃ u, u.card = 3 ∧ IsMixed A u ∧ degree Q u = 1 ∧ X = grid A u := by
  rw [mem_boundary, mem_edges_frontier h4]
  constructor
  · rintro ⟨⟨u, hu, hm, -, rfl⟩ | ⟨q, hq, h2, rfl⟩, hd⟩
    · exact ⟨u, hu, hm, degree_grid h4 hu hm ▸ hd, rfl⟩
    · rw [degree_diagonal h4 hq h2] at hd
      omega
  · rintro ⟨u, hu, hm, hd, rfl⟩
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (Q.filter (u ⊆ ·)).card by rw [← degree, hd]; simp)
    exact ⟨.inl ⟨u, hu, hm, ⟨q, (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩, rfl⟩,
      (degree_grid h4 hu hm).trans hd⟩

include h4 in
/-- The Euler characteristic of the frontier counts the mixed simplices with signs. -/
theorem eulerChar_frontier :
    eulerChar (frontier Q A) = alternatingCount ((simplices Q).filter (IsMixed A ·)) := by
  set M := (simplices Q).filter (IsMixed A ·) with hM
  have hmem : ∀ {s : Finset α}, s ∈ M ↔ IsMixed A s ∧ ∃ q ∈ Q, s ⊆ q := fun {s} => by
    rw [hM, mem_filter, mem_simplices]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1.mono inter_subset_left, h.2⟩, h.1⟩⟩
  -- sizes of the mixed simplices
  have hcard : ∀ s ∈ M, s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by
    intro s hs
    obtain ⟨hm, q, hq, hsq⟩ := hmem.1 hs
    have := card_le_card hsq
    have := card_inter_add_card_sdiff' A s
    have := hm.1.card_pos
    have := hm.2.card_pos
    rw [h4 q hq] at *
    omega
  have hsplit : alternatingCount M = ((M.filter (·.card = 2)).card : ℤ) -
      (M.filter (·.card = 3)).card + (M.filter (·.card = 4)).card := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    rcases hcard s hs with h | h | h <;> simp [h]
  -- the vertices
  have hV : (vertices (frontier Q A)).card = (M.filter (·.card = 2)).card := by
    refine card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      obtain ⟨Y, hY, hpY⟩ := mem_vertices.1 hp
      obtain ⟨q, hq, hY⟩ := mem_frontier.1 hY
      obtain ⟨ha, hb⟩ := mem_product.1 ((mem_cells hY).1 hpY)
      rw [mem_inter] at ha
      rw [mem_sdiff] at hb
      refine mem_filter.2 ⟨hmem.2 ⟨⟨⟨p.1, by simp [ha.2]⟩, ⟨p.2, by simp [hb.2]⟩⟩,
        q, hq, by simp [insert_subset_iff, ha.1, hb.1]⟩, card_pair fun h => hb.2 (h ▸ ha.2)⟩
    · intro p hp p' hp' he
      have side : ∀ r ∈ vertices (frontier Q A), r.1 ∈ A ∧ r.2 ∉ A := by
        intro r hr
        obtain ⟨Y, hY, hrY⟩ := mem_vertices.1 hr
        obtain ⟨q, -, hY⟩ := mem_frontier.1 hY
        obtain ⟨ha, hb⟩ := mem_product.1 ((mem_cells hY).1 hrY)
        exact ⟨(mem_inter.1 ha).2, (mem_sdiff.1 hb).2⟩
      have := side p hp
      have := side p' hp'
      have h1 : p.1 ∈ ({p'.1, p'.2} : Finset α) := he ▸ by simp
      have h2 : p.2 ∈ ({p'.1, p'.2} : Finset α) := he ▸ by simp
      simp only [mem_insert, mem_singleton] at h1 h2
      refine Prod.ext ?_ ?_ <;> grind
    · intro s hs
      obtain ⟨hs, hc⟩ := mem_filter.1 hs
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, q, hq, hsq⟩ := hmem.1 hs
      have hab : (a, b) ∈ grid A q := grid_mono hsq (mem_product.2 ⟨ha, hb⟩)
      obtain ⟨Y, hY, hpY⟩ := exists_cell_mem (h4 q hq) hab
      refine ⟨(a, b), mem_vertices.2 ⟨Y, mem_frontier.2 ⟨q, hq, hY⟩, hpY⟩, ?_⟩
      rw [mem_inter] at ha
      rw [mem_sdiff] at hb
      exact eq_of_subset_of_card_le (by simp [insert_subset_iff, ha.1, hb.1])
        (by rw [hc, card_pair fun h : a = b => hb.2 (h ▸ ha.2)])
  -- the edges
  set D := Q.filter fun q => (cells A q).card = 2
  have hE : (edges (frontier Q A)).card = (M.filter (·.card = 3)).card + D.card := by
    have he : edges (frontier Q A) =
        (M.filter (·.card = 3)).image (grid A) ∪ D.image (diagonal A) := by
      ext X
      simp only [mem_edges_frontier h4, mem_union, mem_image, mem_filter, hmem, D]
      constructor
      · rintro (⟨u, hu, hm, hq, rfl⟩ | ⟨q, hq, h2, rfl⟩)
        · exact .inl ⟨u, ⟨⟨hm, hq⟩, hu⟩, rfl⟩
        · exact .inr ⟨q, ⟨hq, h2⟩, rfl⟩
      · rintro (⟨u, ⟨⟨hm, hq⟩, hu⟩, rfl⟩ | ⟨q, ⟨hq, h2⟩, rfl⟩)
        · exact .inl ⟨u, hu, hm, hq, rfl⟩
        · exact .inr ⟨q, hq, h2, rfl⟩
    rw [he, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn]
    · intro q hq q' hq' h
      have := congrArg coords h
      rwa [(diagonal_spec (h4 q (mem_filter.1 hq).1) (mem_filter.1 hq).2).2.1,
        (diagonal_spec (h4 q' (mem_filter.1 hq').1) (mem_filter.1 hq').2).2.1] at this
    · intro u hu u' hu' h
      have := congrArg coords h
      rwa [coords_grid (hmem.1 (mem_filter.1 hu).1).1,
        coords_grid (hmem.1 (mem_filter.1 hu').1).1] at this
    · rw [disjoint_left]
      intro X hX hX'
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hX
      obtain ⟨q, hq, he⟩ := mem_image.1 hX'
      have := congrArg coords he
      rw [(diagonal_spec (h4 q (mem_filter.1 hq).1) (mem_filter.1 hq).2).2.1,
        coords_grid (hmem.1 (mem_filter.1 hu).1).1] at this
      subst this
      have := (mem_filter.1 hu).2
      have := h4 _ (mem_filter.1 hq).1
      omega
  -- the triangles
  have hF : (frontier Q A).card = (M.filter (·.card = 4)).card + D.card := by
    have hdis : (Q : Set (Finset α)).PairwiseDisjoint (cells A) := by
      intro q hq q' hq' hne
      refine disjoint_left.2 fun Y hY hY' => hne ?_
      rw [← (coords_of_mem_cells (h4 q hq) hY).2.2, (coords_of_mem_cells (h4 q' hq') hY').2.2]
    have h4' : M.filter (·.card = 4) = Q.filter (IsMixed A ·) := by
      ext s
      rw [mem_filter, mem_filter (s := Q), hmem]
      refine ⟨fun ⟨⟨hm, q, hq, hsq⟩, hc⟩ => ⟨?_, hm⟩,
        fun ⟨hq, hm⟩ => ⟨⟨hm, s, hq, subset_rfl⟩, h4 s hq⟩⟩
      rwa [eq_of_subset_of_card_le hsq (by rw [hc, h4 q hq])]
    rw [frontier, card_biUnion hdis, h4', card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    by_cases hm : IsMixed A q
    · rcases card_cells (h4 q hq) hm with h | h <;> simp [hm, h]
    · have : cells A q = ∅ := eq_empty_of_forall_notMem fun Y hY => hm (mem_cells hY).2.2
      simp [hm, this]
  rw [eulerChar, hsplit, hV, hE, hF]
  push_cast
  ring

end Surface

end Canon.TriangleSurface
