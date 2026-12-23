/-
The triangles of a triangulated sphere can be given coherent orders.
-/
import Canon.Lemmas.Links2.Proofs.SpineCalculus.LinkSphere

/-!
# Triangulated spheres are orientable

The sides and the vertices of the triangles of a sphere are numbered. A numbering gives every
triangle an orientation. The edges to which the two triangles there give the same direction are an
even set, so they are a cut, and to turn round the triangles on one side of the cut makes all
orientations agree.

## Main definitions

* `Published3.Links.SphereMaps.Numbering`: the sides and vertices of the triangles with numbers.

## Main results

* `Published3.Links.SphereMaps.exists_oriented`: a triangulated sphere is orientable.
-/

open Finset SpineCalculus

noncomputable section

namespace Published3.Links.SphereMaps

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E]
  [DecidableEq F]

/-- The sides and the vertices of the triangles of a sphere, numbered so that the side `i` is
opposite the vertex `i`, with the other triangle at each side. -/
structure Numbering (S : LinkSphere F E V) where
  /-- The sides of a triangle. -/
  side : F × Fin 3 → E
  /-- The vertices of a triangle. -/
  corner : F × Fin 3 → V
  /-- The same side in the other triangle there. -/
  partner : Equiv.Perm (F × Fin 3)
  side_injective : ∀ t, Function.Injective fun i => side (t, i)
  corner_injective : ∀ t, Function.Injective fun i => corner (t, i)
  mem_sides : ∀ t e, e ∈ S.sides t ↔ ∃ i, side (t, i) = e
  ends_side : ∀ s, S.ends (side s) = {corner (s.1, s.2 + 1), corner (s.1, s.2 + 2)}
  partner_partner : ∀ s, partner (partner s) = s
  partner_ne : ∀ s, (partner s).1 ≠ s.1
  side_eq_iff : ∀ s s', side s = side s' ↔ s' = s ∨ s' = partner s

/-- Every sphere has a numbering. -/
theorem nonempty_numbering (S : LinkSphere F E V) : Nonempty (Numbering S) := by
  obtain ⟨g, -, hv, e, v, hs, he⟩ := Published2.Links.SpineCalculus.exists_isSphere S
  have hc (t) : Function.Injective fun i => v (g.vertexAt (t, i)) := fun i j h =>
    hv t (v.injective h)
  have hi (t) : Function.Injective fun i => e (g.edgeAt (t, i)) := fun i j h => by
    have h' := congrArg S.ends h
    simp only [he] at h'
    by_contra hij
    have hm : v (g.vertexAt (t, i)) ∈
        ({v (g.vertexAt (t, j + 1)), v (g.vertexAt (t, j + 2))} : Finset V) := by
      rcases (Published2.Links.SpineCalculus.ne_iff i j).1 hij with rfl | rfl <;> simp
    rw [← h', mem_insert, mem_singleton] at hm
    rcases hm with hm | hm <;> exact absurd (hc t hm) (by simp)
  have hp (s) : g.edgeAt (g.partner s) = g.edgeAt s :=
    (g.edgeAt_eq_iff _ _).2 (.inr (g.partner_partner s).symm)
  exact ⟨{
    side := fun s => e (g.edgeAt s)
    corner := fun s => v (g.vertexAt s)
    partner := ⟨g.partner, g.partner, g.partner_partner, g.partner_partner⟩
    side_injective := hi
    corner_injective := hc
    mem_sides := fun t x => by simp [hs]
    ends_side := he
    partner_partner := g.partner_partner
    partner_ne := fun s h => g.partner_ne s (Prod.ext h (hi s.1 (by
      have := hp s
      rw [← Prod.mk.eta (p := g.partner s)] at this
      simp only [Equiv.coe_fn_mk] at h
      rw [h] at this
      exact congrArg e this)))
    side_eq_iff := fun s s' => by rw [e.apply_eq_iff_eq, g.edgeAt_eq_iff]; rfl }⟩

namespace Numbering

variable {S : LinkSphere F E V} (N : Numbering S)

/-- A side in the other triangle is the same edge. -/
theorem side_partner (s : F × Fin 3) : N.side (N.partner s) = N.side s :=
  ((N.side_eq_iff _ _).2 (.inr rfl)).symm

/-- The vertex at which a side begins. -/
def start (s : F × Fin 3) : V := N.corner (s.1, s.2 + 1)

/-- The vertex at which a side ends. -/
def stop (s : F × Fin 3) : V := N.corner (s.1, s.2 + 2)

/-- The ends of a side are different. -/
theorem start_ne_stop (s : F × Fin 3) : N.start s ≠ N.stop s := fun h => by
  have := N.corner_injective s.1 h
  simp at this

/-- The ends of an edge are those of a side there. -/
theorem mem_ends {s : F × Fin 3} {v : V} :
    v ∈ S.ends (N.side s) ↔ v = N.start s ∨ v = N.stop s := by
  rw [N.ends_side, mem_insert, mem_singleton]; rfl

/-- The two triangles at a side give it the same direction or opposite ones. -/
theorem start_partner (s : F × Fin 3) :
    N.start (N.partner s) = N.start s ∧ N.stop (N.partner s) = N.stop s ∨
      N.start (N.partner s) = N.stop s ∧ N.stop (N.partner s) = N.start s := by
  have h1 : N.start (N.partner s) ∈ S.ends (N.side s) := by
    rw [← N.side_partner, N.mem_ends]; exact .inl rfl
  have h2 : N.stop (N.partner s) ∈ S.ends (N.side s) := by
    rw [← N.side_partner, N.mem_ends]; exact .inr rfl
  have h3 := N.start_ne_stop (N.partner s)
  rcases N.mem_ends.1 h1 with h | h <;> rcases N.mem_ends.1 h2 with h' | h'
  · exact absurd (h.trans h'.symm) h3
  · exact .inl ⟨h, h'⟩
  · exact .inr ⟨h, h'⟩
  · exact absurd (h.trans h'.symm) h3

/-- The edges to which the two triangles there give the same direction. -/
def turned : Finset E := univ.filter fun e => ∃ s, N.side s = e ∧ N.start (N.partner s) = N.start s

/-- Whether an edge has one direction is seen at each of its two sides. -/
theorem side_mem_turned {s : F × Fin 3} :
    N.side s ∈ N.turned ↔ N.start (N.partner s) = N.start s := by
  rw [turned, mem_filter]
  refine ⟨fun ⟨_, s', h, h'⟩ => ?_, fun h => ⟨mem_univ _, s, rfl, h⟩⟩
  rcases (N.side_eq_iff _ _).1 h with rfl | rfl
  · exact h'
  · rw [N.partner_partner]; exact h'.symm

/-- An edge is a side of two triangles. -/
theorem filter_side (s : F × Fin 3) :
    (univ.filter fun s' => N.side s' = N.side s) = {s, N.partner s} := by
  ext s'
  simp [eq_comm (b := N.side s), N.side_eq_iff]

/-- A side is not the side of the other triangle. -/
theorem ne_partner (s : F × Fin 3) : s ≠ N.partner s := fun h =>
  N.partner_ne s (congrArg Prod.fst h.symm)

/-- Every edge is a side. -/
theorem side_surjective : Function.Surjective N.side := fun e => by
  obtain ⟨t, ht⟩ := card_pos.1 (by rw [S.two_triangles e]; decide :
    0 < (univ.filter (e ∈ S.sides ·)).card)
  obtain ⟨i, hi⟩ := (N.mem_sides t e).1 (mem_filter.1 ht).2
  exact ⟨_, hi⟩

/-- As many sides begin at a vertex as there are edges there. -/
theorem card_start (v : V) :
    (univ.filter fun s => N.start s = v).card = (univ.filter (v ∈ S.ends ·)).card := by
  have h1 : ∑ s, (if v ∈ S.ends (N.side s) then 1 else 0) =
      2 * (univ.filter (v ∈ S.ends ·)).card := by
    rw [← sum_fiberwise univ N.side, card_filter, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    obtain ⟨s, rfl⟩ := N.side_surjective e
    rw [N.filter_side, sum_pair (N.ne_partner s), N.side_partner, two_mul]
  have h2 : (univ.filter fun s => N.stop s = v).card =
      (univ.filter fun s => N.start s = v).card := by
    refine card_bij (fun s _ => (s.1, s.2 + 1)) (fun s hs => ?_) (fun s _ s' _ h => ?_)
      fun s hs => ?_
    · rw [mem_filter] at hs ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [← hs.2, start, stop, add_assoc]; rfl
    · simpa [Prod.ext_iff] using h
    · refine ⟨(s.1, s.2 - 1), ?_, by simp⟩
      rw [mem_filter] at hs ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [← hs.2, start, stop]
      congr 2
      exact (by decide : ∀ i : Fin 3, i - 1 + 2 = i + 1) s.2
  have h3 : ∑ s, (if v ∈ S.ends (N.side s) then 1 else 0) =
      (univ.filter fun s => N.start s = v).card + (univ.filter fun s => N.stop s = v).card := by
    rw [card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    have := N.start_ne_stop s
    simp only [N.mem_ends, eq_comm (a := v)]
    by_cases h : N.start s = v
    · subst h; simp [this.symm]
    · simp [h]
  omega

/-- At each vertex the number of edges with one direction is even. -/
theorem isEven_turned : S.IsEven N.turned := fun v => by
  rw [← ZMod.natCast_eq_zero_iff_even, LinkSphere.degree]
  have h1 : ((N.turned.filter (v ∈ S.ends ·)).card : ZMod 2) =
      ((univ.filter (v ∈ S.ends ·)).card : ZMod 2) + (univ.filter fun s => N.start s = v).card := by
    have h : N.turned.filter (v ∈ S.ends ·) =
        univ.filter fun e => e ∈ N.turned ∧ v ∈ S.ends e := by ext; simp
    rw [h, card_filter, card_filter, card_filter, ← sum_fiberwise univ N.side, Nat.cast_sum,
      Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    obtain ⟨s, rfl⟩ := N.side_surjective e
    have := N.start_ne_stop s
    rw [N.filter_side, sum_pair (N.ne_partner s)]
    simp only [N.side_mem_turned, N.mem_ends]
    rcases N.start_partner s with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · by_cases h1 : N.start s = v
      · subst h1; simp [this]; decide
      · by_cases h2 : N.stop s = v
        · subst h2; simp [this]
        · simp [h1, h2, eq_comm (a := v)]
    · by_cases h1 : N.start s = v
      · subst h1; simp [this.symm]; decide
      · by_cases h2 : N.stop s = v
        · subst h2; simp [this, this.symm]; decide
        · simp [h1, h2, eq_comm (a := v)]
  rw [h1, N.card_start, CharTwo.add_self_eq_zero]

end Numbering

/-- The number of a side in the opposite order, for the triangles of a set. -/
def turn (X : Finset F) (s : F × Fin 3) : F × Fin 3 := (s.1, if s.1 ∈ X then -s.2 else s.2)

omit [Fintype F] in
/-- To turn twice changes nothing. -/
theorem turn_turn (X : Finset F) (s : F × Fin 3) : turn X (turn X s) = s := by
  refine Prod.ext rfl ?_
  show (if s.1 ∈ X then -(if s.1 ∈ X then -s.2 else s.2) else if s.1 ∈ X then -s.2 else s.2) = s.2
  split_ifs <;> simp

namespace Numbering

variable {S : LinkSphere F E V} (N : Numbering S)

/-- The vertex after a side in the new order. -/
theorem corner_turn_add_one (X : Finset F) (s : F × Fin 3) : N.corner (turn X (s.1, s.2 + 1)) =
    if s.1 ∈ X then N.stop (turn X s) else N.start (turn X s) := by
  by_cases h : s.1 ∈ X
  · simp only [turn, stop, h, if_true, (by decide : ∀ i : Fin 3, -(i + 1) = -i + 2) s.2]
  · simp only [turn, start, h, if_false]

/-- The second vertex after a side in the new order. -/
theorem corner_turn_add_two (X : Finset F) (s : F × Fin 3) : N.corner (turn X (s.1, s.2 + 2)) =
    if s.1 ∈ X then N.start (turn X s) else N.stop (turn X s) := by
  by_cases h : s.1 ∈ X
  · simp only [turn, start, h, if_true, (by decide : ∀ i : Fin 3, -(i + 2) = -i + 1) s.2]
  · simp only [turn, stop, h, if_false]

/-- The numbering with the opposite order in the triangles of a set. -/
def reverse (X : Finset F) : Numbering S where
  side s := N.side (turn X s)
  corner s := N.corner (turn X s)
  partner := (Function.Involutive.toPerm _ (turn_turn X)).permCongr N.partner
  side_injective t i j h := congrArg Prod.snd ((Function.Involutive.injective (turn_turn X))
    (Prod.ext (x := turn X (t, i)) (y := turn X (t, j)) rfl (N.side_injective t h)))
  corner_injective t i j h := congrArg Prod.snd ((Function.Involutive.injective (turn_turn X))
    (Prod.ext (x := turn X (t, i)) (y := turn X (t, j)) rfl (N.corner_injective t h)))
  mem_sides t e := by
    rw [N.mem_sides]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(turn X (t, i)).2, congrArg N.side (turn_turn X (t, i))⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  ends_side s := by
    rw [corner_turn_add_one, corner_turn_add_two]
    ext v
    rw [N.mem_ends, mem_insert, mem_singleton]
    split_ifs
    exacts [or_comm, Iff.rfl]
  partner_partner s := by
    show turn X (N.partner (turn X (turn X (N.partner (turn X s))))) = s
    rw [turn_turn, N.partner_partner, turn_turn]
  partner_ne s := N.partner_ne (turn X s)
  side_eq_iff s s' := by
    rw [N.side_eq_iff, (Function.Involutive.injective (turn_turn X)).eq_iff]
    refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
    · rw [← turn_turn X s', h]; rfl
    · rw [h]; exact turn_turn X _

/-- An edge is in the cut of a set of triangles when just one of its two triangles is in it. -/
theorem side_mem_cut {X : Finset F} {s : F × Fin 3} :
    N.side s ∈ S.cut X ↔ ¬ (s.1 ∈ X ↔ (N.partner s).1 ∈ X) := by
  have h : X.filter (N.side s ∈ S.sides ·) =
      ({s.1, (N.partner s).1} : Finset F).filter (· ∈ X) := by
    ext t
    rw [mem_filter, mem_filter, and_comm, N.mem_sides, mem_insert, mem_singleton]
    refine and_congr_left fun _ => ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact ((N.side_eq_iff _ _).1 hi.symm).imp (congrArg Prod.fst) (congrArg Prod.fst)
    · rintro (rfl | rfl)
      exacts [⟨_, rfl⟩, ⟨_, N.side_partner s⟩]
  rw [LinkSphere.mem_cut, h, filter_insert, filter_singleton]
  by_cases h1 : s.1 ∈ X <;> by_cases h2 : (N.partner s).1 ∈ X <;>
    simp [h1, h2, card_pair (N.partner_ne s).symm]

end Numbering

/-- **A triangulated sphere is orientable**: its triangles have orders such that two triangles at an
edge give it opposite directions. -/
theorem exists_oriented (S : LinkSphere F E V) :
    ∃ N : Numbering S, ∀ s, N.start (N.partner s) = N.stop s := by
  obtain ⟨N⟩ := nonempty_numbering S
  obtain ⟨X, hX⟩ := S.exists_cut_eq N.isEven_turned
  refine ⟨N.reverse X, fun s => ?_⟩
  have h := N.side_mem_cut (X := X) (s := turn X s)
  rw [hX, N.side_mem_turned] at h
  have h1 := N.corner_turn_add_one X (turn X (N.partner (turn X s)))
  have h2 := N.corner_turn_add_two X s
  rw [turn_turn] at h1
  refine (h1.trans ?_).trans h2.symm
  have h3 : (turn X s).1 = s.1 := rfl
  have h4 : (turn X (N.partner (turn X s))).1 = (N.partner (turn X s)).1 := rfl
  rw [h3] at h
  rw [h4]
  have hne := N.start_ne_stop (turn X s)
  rcases N.start_partner (turn X s) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h ⊢ <;> rw [e2]
  · have := h.1 rfl
    by_cases h5 : s.1 ∈ X <;> by_cases h6 : (N.partner (turn X s)).1 ∈ X <;> simp_all
  · have := mt h.2 hne.symm
    by_cases h5 : s.1 ∈ X <;> by_cases h6 : (N.partner (turn X s)).1 ∈ X <;> simp_all

end Published3.Links.SphereMaps
