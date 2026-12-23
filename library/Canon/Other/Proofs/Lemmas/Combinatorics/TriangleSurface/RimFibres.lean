import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Cut

/-!
# Maps of a rim onto another which cover each edge once

When the rim of a disc maps edge by edge to vertices and edges of a family in which a vertex lies
on at most two edges, each edge covered once, the vertices over one vertex are joined by edges
over it.
-/

namespace Canon.TriangleSurface

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {D : Finset (Finset β)}
  {B : Finset (Finset α)}

/-- Two vertices are the ends of a boundary edge and have the same image. -/
def FibreAdj (D : Finset (Finset β)) (f : β → α) (p p' : β) : Prop :=
  ({p, p'} : Finset β) ∈ boundary D ∧ f p = f p'

/-- Vertices of the rim with the same image are joined by edges of that image. -/
theorem IsDisc.reflTransGen_fibreAdj (hD : IsDisc D) (f : β → α) (hB2 : ∀ e ∈ B, e.card = 2)
    (hB : ∀ a, (B.filter (a ∈ ·)).card ≤ 2) (hBne : B.Nonempty)
    (hf : ∀ X ∈ boundary D, ∃ e ∈ B, X.image f ⊆ e)
    (huniq : ∀ e ∈ B, ∃! X, X ∈ boundary D ∧ X.image f = e)
    {p p' : β} (hp : p ∈ vertices (boundary D)) (hp' : p' ∈ vertices (boundary D))
    (hpp : f p = f p') : Relation.ReflTransGen (FibreAdj D f) p p' := by
  classical
  set a := f p with ha
  -- the edges that leave the fibre
  set L := (boundary D).filter fun X => a ∈ X.image f ∧ (X.image f).card = 2 with hL
  have hcardX : ∀ X ∈ boundary D, X.card = 2 := fun X hX =>
    (mem_edges.1 (boundary_subset_edges hX)).1
  have hLB : ∀ X ∈ L, X.image f ∈ B := by
    intro X hX
    obtain ⟨hX, -, hc⟩ := mem_filter.1 hX
    obtain ⟨e, he, hsub⟩ := hf X hX
    rwa [eq_of_subset_of_card_le hsub (by rw [hB2 e he, hc])]
  have hLcard : L.card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn (fun X => X.image f)
      (fun X hX => mem_filter.2 ⟨hLB X hX, (mem_filter.1 hX).2.1⟩) ?_) (hB a)
    intro X hX X' hX' he
    exact (huniq _ (hLB X hX)).unique ⟨(mem_filter.1 hX).1, rfl⟩ ⟨(mem_filter.1 hX').1, he.symm⟩
  -- each class of the fibre meets all of them
  have key : ∀ r, r ∈ vertices (boundary D) → f r = a → L.Nonempty ∧ ∀ X ∈ L,
      ∃ x ∈ X, f x = a ∧ Relation.ReflTransGen (FibreAdj D f) r x := by
    intro r hr hra
    set C := (vertices (boundary D)).filter fun x => Relation.ReflTransGen (FibreAdj D f) r x
      with hC
    have hCa : ∀ x ∈ C, f x = a := by
      intro x hx
      obtain ⟨-, hrx⟩ := mem_filter.1 hx
      induction hrx with
      | refl => exact hra
      | @tail y z hry hyz ih =>
        exact hyz.2.symm.trans (ih (mem_filter.2 ⟨mem_vertices.2 ⟨_, hyz.1, by simp⟩, hry⟩))
    have hCclosed : ∀ X ∈ boundary D, ∀ x ∈ X, x ∈ C → ∀ y ∈ X, f y = a → y ∈ C := by
      intro X hX x hxX hxC y hyX hya
      rcases eq_or_ne x y with rfl | hne
      · exact hxC
      refine mem_filter.2 ⟨mem_vertices.2 ⟨X, hX, hyX⟩,
        (mem_filter.1 hxC).2.tail ⟨?_, (hCa x hxC).trans hya.symm⟩⟩
      rwa [eq_of_subset_of_card_le (by simp [insert_subset_iff, hxX, hyX] : {x, y} ⊆ X)
        (by rw [hcardX X hX, card_pair hne])]
    set L' := L.filter fun X => (X ∩ C).Nonempty with hL'
    -- an edge meets the class in one vertex exactly when it leaves the fibre there
    have hone : ∀ X ∈ boundary D, (X ∩ C).card = 1 ↔ X ∈ L' := by
      intro X hX
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (hcardX X hX)
      constructor
      · intro h1
        obtain ⟨z, hz⟩ := card_eq_one.1 h1
        obtain ⟨hzX, hzC⟩ := mem_inter.1 (hz.symm ▸ mem_singleton_self z)
        obtain ⟨w, hw, hwz⟩ := exists_mem_ne (s := ({x, y} : Finset β))
          (by rw [card_pair hxy]; norm_num) z
        have hwa : f w ≠ a := fun h => hwz (by
          have := mem_inter.2 ⟨hw, hCclosed _ hX z hzX hzC w hw h⟩
          rwa [hz, mem_singleton] at this)
        refine mem_filter.2 ⟨mem_filter.2 ⟨hX, mem_image.2 ⟨z, hzX, hCa z hzC⟩, ?_⟩,
          z, mem_inter.2 ⟨hzX, hzC⟩⟩
        refine le_antisymm (card_image_le.trans (card_pair hxy).le) ?_
        exact (card_pair (hCa z hzC ▸ hwa)).ge.trans (card_le_card
          (insert_subset (mem_image_of_mem f hw) (singleton_subset_iff.2 (mem_image_of_mem f hzX))))
      · intro h
        obtain ⟨hL, z, hz⟩ := mem_filter.1 h
        refine le_antisymm ?_ (card_pos.2 ⟨z, hz⟩)
        refine card_le_one.2 fun u hu v hv => ?_
        rw [mem_inter] at hu hv
        exact injOn_of_card_image_eq
          ((mem_filter.1 hL).2.2.trans (card_pair hxy).symm) hu.1 hv.1
          ((hCa u hu.2).trans (hCa v hv.2).symm)
    have heven : Even L'.card := by
      have hsum : ∑ x ∈ C, ((boundary D).filter (x ∈ ·)).card = 2 * C.card := by
        rw [sum_congr rfl fun x hx => (hD.card_boundary_at x).trans
          (if_pos (mem_filter.1 hx).1), sum_const, smul_eq_mul, mul_comm]
      have hswap : ∑ x ∈ C, ((boundary D).filter (x ∈ ·)).card =
          ∑ X ∈ boundary D, (X ∩ C).card := by
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun X _ => ?_
        rw [← card_filter, inter_comm, ← filter_mem_eq_inter]
      have hsplit : ∑ X ∈ boundary D, (X ∩ C).card = L'.card +
          2 * ((boundary D).filter fun X => (X ∩ C).card = 2).card := by
        rw [show L' = (boundary D).filter fun X => (X ∩ C).card = 1 from ?_, card_filter,
          card_filter, mul_sum, ← sum_add_distrib]
        · refine sum_congr rfl fun X hX => ?_
          have := (card_le_card (inter_subset_left (s₁ := X) (s₂ := C))).trans (hcardX X hX).le
          split_ifs <;> omega
        · ext X
          refine ⟨fun h => ?_, fun h => (hone X (mem_filter.1 h).1).1 (mem_filter.1 h).2⟩
          have hXb : X ∈ boundary D := (mem_filter.1 (mem_filter.1 h).1).1
          exact mem_filter.2 ⟨hXb, (hone X hXb).2 h⟩
      exact ⟨C.card - ((boundary D).filter fun X => (X ∩ C).card = 2).card, by omega⟩
    have hL'ne : L'.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hall : C = vertices (boundary D) := by
        refine hD.eq_vertices_boundary (filter_subset _ _) (fun X hX x hx y hy hxC => ?_)
          ⟨r, mem_filter.2 ⟨hr, .refl⟩⟩
        refine hCclosed X hX x hx hxC y hy (by_contra fun hya => ?_)
        have : X ∈ L' := (hone X hX).1 (by
          refine le_antisymm (card_le_one.2 fun u hu v hv => ?_)
            (card_pos.2 ⟨x, mem_inter.2 ⟨hx, hxC⟩⟩)
          rw [mem_inter] at hu hv
          by_contra huv
          have hX2 := eq_of_subset_of_card_le
            (by simp [insert_subset_iff, hu.1, hv.1] : {u, v} ⊆ X)
            (by rw [hcardX X hX, card_pair huv])
          rw [← hX2, mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          exacts [hya (hCa _ hu.2), hya (hCa _ hv.2)])
        rw [hempty] at this
        exact notMem_empty _ this
      obtain ⟨e, he⟩ := hBne
      obtain ⟨X, hX, hXe⟩ := (huniq e he).exists
      have hle : (X.image f).card ≤ 1 := card_le_one.2 fun u hu v hv => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
        rw [hCa x (hall.symm ▸ mem_vertices.2 ⟨X, hX, hx⟩),
          hCa y (hall.symm ▸ mem_vertices.2 ⟨X, hX, hy⟩)]
      rw [hXe, hB2 e he] at hle
      omega
    have hLL : L' = L := eq_of_subset_of_card_le (filter_subset _ _) (by
      obtain ⟨k, hk⟩ := heven
      have := hL'ne.card_pos
      omega)
    refine ⟨hL'ne.mono (filter_subset _ _), fun X hX => ?_⟩
    rw [← hLL] at hX
    obtain ⟨x, hx⟩ := (mem_filter.1 hX).2
    exact ⟨x, (mem_inter.1 hx).1, hCa x (mem_inter.1 hx).2,
      (mem_filter.1 (mem_inter.1 hx).2).2⟩
  obtain ⟨⟨X, hX⟩, h⟩ := key p hp rfl
  obtain ⟨x, hx, hxa, hpx⟩ := h X hX
  obtain ⟨y, hy, hya, hp'y⟩ := (key p' hp' hpp.symm).2 X hX
  obtain rfl : x = y := injOn_of_card_image_eq
    ((mem_filter.1 hX).2.2.trans (hcardX X (mem_filter.1 hX).1).symm) hx hy (hxa.trans hya.symm)
  have : Std.Symm (FibreAdj D f) := ⟨fun u v h => ⟨Finset.pair_comm u v ▸ h.1, h.2.symm⟩⟩
  exact hpx.trans (Std.Symm.symm _ _ hp'y)

end Canon.TriangleSurface
