/-
Sets of triangles whose stars are fans and cycles, and their boundaries modulo two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Stars
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic

/-!
# Boundaries of sets of triangles

When every rim vertex of a set of triangles has a fan as its star and every other vertex a cycle,
a side of the rim has one triangle and every other edge two.  A set of triangles whose boundary
modulo two is known then contains all or none of the triangles round a vertex between two of its
boundary edges.

## Main definitions

* `IsStarred w D`: the stars are fans at the rim `w` and cycles elsewhere.
* `boundarySum S e`: the number of triangles of `S` at the edge `e`, modulo two.
* `IsAcyclic D`: the boundary is a bijection from the subsets of `D` onto the cycles of its edges.

## Main results

* `IsStarred.boundarySum_self`: the boundary of the whole is the rim.
* `mem_iff_of_fan`: constancy along a fan.
* `sum_boundarySum`: a boundary is a cycle.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U : Type*} [DecidableEq U]

/-- The number of triangles of `S` at an edge, modulo two. -/
def boundarySum (S : Finset (Finset U)) (e : Finset U) : ZMod 2 :=
  (S.filter (e ⊆ ·)).card

/-- The edges of a set of triangles. -/
def edges (D : Finset (Finset U)) : Finset (Finset U) :=
  D.biUnion (Finset.powersetCard 2)

/-- The sides of a rim as sets of two vertices. -/
def sideEdges (w : List U) : Finset (Finset U) :=
  (sides w).toFinset.image fun p => {p.1, p.2}

/-- Every star is a fan between the two neighbours on the rim, or a cycle off the rim. -/
structure IsStarred (w : List U) (D : Finset (Finset U)) : Prop where
  nodup : w.Nodup
  three_le_length : 3 ≤ w.length
  card_eq : ∀ t ∈ D, t.card = 3
  star_rim : ∀ {h v j : U}, (h, v) ∈ sides w → (v, j) ∈ sides w → ∃ L, IsStar D h v j L
  star_inner : ∀ {t : Finset U} {v : U}, t ∈ D → v ∈ t → v ∉ w →
    ∃ L : List U, (v :: L).Nodup ∧ 3 ≤ L.length ∧ D.filter (v ∈ ·) = cone v L

/-- Every cycle of edges bounds exactly one set of triangles. -/
structure IsAcyclic (D : Finset (Finset U)) : Prop where
  eq_empty : ∀ S ⊆ D, (∀ e ∈ edges D, boundarySum S e = 0) → S = ∅
  exists_bounding : ∀ Z ⊆ edges D, (∀ v, Even (Z.filter (v ∈ ·)).card) →
    ∃ S ⊆ D, ∀ e ∈ edges D, boundarySum S e = if e ∈ Z then 1 else 0

theorem mem_edges_pair {D : Finset (Finset U)} {x y : U} (h : x ≠ y) :
    {x, y} ∈ edges D ↔ ∃ t ∈ D, x ∈ t ∧ y ∈ t := by
  simp [edges, Finset.mem_powersetCard, Finset.card_pair h, Finset.insert_subset_iff]

theorem card_of_mem_edges {D : Finset (Finset U)} {e : Finset U} (he : e ∈ edges D) :
    e.card = 2 := by
  obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 he
  exact (Finset.mem_powersetCard.1 ht).2

theorem exists_of_mem_edges {D : Finset (Finset U)} {e : Finset U} (he : e ∈ edges D) :
    ∃ x y, x ≠ y ∧ e = {x, y} :=
  Finset.card_eq_two.1 (card_of_mem_edges he)

theorem boundarySum_pair (S : Finset (Finset U)) (x y : U) :
    boundarySum S {x, y} = ((S.filter fun t => x ∈ t ∧ y ∈ t).card : ZMod 2) := by
  simp [boundarySum, Finset.insert_subset_iff]

theorem boundarySum_union {S T : Finset (Finset U)} (h : Disjoint S T) (e : Finset U) :
    boundarySum (S ∪ T) e = boundarySum S e + boundarySum T e := by
  rw [boundarySum, Finset.filter_union, Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), Nat.cast_add]
  rfl

theorem boundarySum_sdiff {S D : Finset (Finset U)} (h : S ⊆ D) (e : Finset U) :
    boundarySum (D \ S) e = boundarySum D e + boundarySum S e := by
  have h1 := boundarySum_union (Finset.sdiff_disjoint (s := S) (t := D)) e
  rw [Finset.sdiff_union_of_subset h] at h1
  rw [h1, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem sum_boundarySum {S : Finset (Finset U)} {E : Finset (Finset U)} (v : U)
    (hS : ∀ t ∈ S, t.card = 3) (hE : ∀ e ∈ E, e.card = 2) (hSE : edges S ⊆ E) :
    ∑ e ∈ E.filter (v ∈ ·), boundarySum S e = 0 := by
  have h1 : ∀ e, boundarySum S e = ∑ t ∈ S, if e ⊆ t then 1 else 0 := fun e => by
    rw [boundarySum, Finset.sum_boole]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [Finset.sum_boole]
  by_cases hv : v ∈ t
  · have e : ((E.filter (v ∈ ·)).filter (· ⊆ t)) =
        (t.erase v).image fun y => ({v, y} : Finset U) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨⟨he, hve⟩, het⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (hE e he)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact ⟨y, ⟨hxy.symm, het (by simp)⟩, rfl⟩
        · exact ⟨x, ⟨hxy, het (by simp)⟩, Finset.pair_comm _ _⟩
      · rintro ⟨y, ⟨hyv, hyt⟩, rfl⟩
        refine ⟨⟨hSE ((mem_edges_pair hyv.symm).2 ⟨t, ht, hv, hyt⟩), by simp⟩, ?_⟩
        simp [Finset.insert_subset_iff, hv, hyt]
    rw [e, Finset.card_image_of_injOn, Finset.card_erase_of_mem hv, hS t ht]
    · rfl
    · intro y hy y' hy' h
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hy hy'
      simp only at h
      have : y ∈ ({v, y'} : Finset U) := h ▸ by simp
      simpa [hy.2] using this
  · rw [Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero]
    exact fun e he het => hv (het (Finset.mem_filter.1 he).2)

/-- An edge inside a fan lies in the two triangles next to it. -/
theorem filter_fan_middle {v y : U} {m n : List U} {a b : U}
    (h : (v :: (m ++ a :: y :: b :: n)).Nodup) :
    (fan v (m ++ a :: y :: b :: n)).filter (y ∈ ·) = {{v, a, y}, {v, y, b}} := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or] at h
  obtain ⟨⟨-, hva, hvy, hvb, hvn⟩, hm, ⟨⟨hay, hab, han⟩, ⟨hyb, hyn⟩, hbn, hn⟩, hd⟩ := h
  have hy₁ : ∀ t ∈ fan v (m ++ [a]), y ∉ t := fun t ht hyt => by
    rcases (mem_of_mem_fan ht).2 y hyt with e | e
    · exact hvy e.symm
    · rcases List.mem_append.1 e with e | e
      · exact hd y e y (Or.inr (Or.inl rfl)) rfl
      · exact hay (List.mem_singleton.1 e).symm
  have hy₂ : ∀ t ∈ fan v (b :: n), y ∉ t := fun t ht hyt => by
    rcases (mem_of_mem_fan ht).2 y hyt with e | e
    · exact hvy e.symm
    · rcases List.mem_cons.1 e with e | e
      exacts [hyb e, hyn e]
  rw [fan_append_cons, fan_cons_cons, fan_cons_cons, Finset.filter_union,
    Finset.filter_insert, if_pos (by simp), Finset.filter_insert, if_pos (by simp),
    Finset.filter_false_of_mem hy₁, Finset.filter_false_of_mem hy₂]
  simp

/-- Membership is constant along a fan without a boundary edge inside. -/
theorem mem_iff_of_fan {S : Finset (Finset U)} {D : Finset (Finset U)} (hS : S ⊆ D) {v : U}
    {L : List U} (hn : (v :: L).Nodup) (hL : ∀ t ∈ D, v ∈ t → ∀ y ∈ L.tail.dropLast,
      y ∈ t → t ∈ fan v L)
    (hsub : fan v L ⊆ D) (hev : ∀ y ∈ L.tail.dropLast, boundarySum S {v, y} = 0) :
    ∀ t ∈ fan v L, ∀ t' ∈ fan v L, t ∈ S ↔ t' ∈ S := by
  suffices ∀ (n m : List U) (a b : U), L = m ++ a :: b :: n → ∀ t ∈ fan v (b :: n),
      t ∈ S ↔ {v, a, b} ∈ S by
    intro t ht t' ht'
    match L with
    | [] => exact absurd ht (Finset.notMem_empty _)
    | [_] => exact absurd ht (Finset.notMem_empty _)
    | a :: b :: n =>
      have hh : ∀ t ∈ fan v (a :: b :: n), t ∈ S ↔ {v, a, b} ∈ S := fun t ht => by
        rw [fan_cons_cons] at ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        exacts [Iff.rfl, this n [] a b rfl t ht]
      exact (hh t ht).trans (hh t' ht').symm
  intro n
  induction n with
  | nil =>
    intro m a b _ t ht
    exact absurd ht (Finset.notMem_empty _)
  | cons c n ih =>
    intro m a b e t ht
    have hb : b ∈ L.tail.dropLast := by
      subst e
      cases m with
      | nil => simp [List.dropLast_cons_of_ne_nil]
      | cons z m => simp [List.dropLast_append_of_ne_nil, List.dropLast_cons_of_ne_nil]
    have key : ({v, b, c} : Finset U) ∈ S ↔ ({v, a, b} : Finset U) ∈ S := by
      have hne : ({v, a, b} : Finset U) ≠ {v, b, c} := fun h => by
        have : a ∈ ({v, b, c} : Finset U) := h ▸ by simp
        subst e
        simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
          not_or] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        exacts [hn.1.2.1 h.symm, hn.2.2.1.1.1 h, hn.2.2.1.1.2.1 h]
      have hsum := hev b hb
      rw [boundarySum_pair] at hsum
      have hf : S.filter (fun t => v ∈ t ∧ b ∈ t) =
          ({{v, a, b}, {v, b, c}} : Finset (Finset U)).filter (· ∈ S) := by
        rw [← filter_fan_middle (v := v) (y := b) (m := m) (n := n) (a := a) (b := c)
          (e ▸ hn), ← e]
        ext t
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨ht, hvt, hbt⟩ => ⟨⟨hL t (hS ht) hvt b hb hbt, hbt⟩, ht⟩,
          fun ⟨⟨ht, hbt⟩, hts⟩ => ⟨hts, (mem_of_mem_fan ht).1, hbt⟩⟩
      rw [hf, Finset.filter_insert, Finset.filter_singleton] at hsum
      by_cases h1 : ({v, a, b} : Finset U) ∈ S <;> by_cases h2 : ({v, b, c} : Finset U) ∈ S <;>
        simp [h1, h2, hne] at hsum ⊢
    rw [fan_cons_cons] at ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact key
    · exact (ih (m ++ [a]) b c (by simp [e]) t ht).trans key

namespace IsStarred

variable {w : List U} {D : Finset (Finset U)}

/-- The end of a star at a side: the only triangle at that side. -/
theorem filter_side (h : IsStarred w D) {v j : U} (hj : (v, j) ∈ sides w) :
    ∃ z, z ≠ v ∧ z ≠ j ∧ D.filter (fun t => v ∈ t ∧ j ∈ t) = {{v, j, z}} := by
  obtain ⟨-, p, hp⟩ := exists_mem_sides (mem_of_mem_sides hj).1
  obtain ⟨L, h₀, h₁, h₂, h₃, h₄⟩ := h.star_rim hp hj
  obtain ⟨M, rfl⟩ := List.getLast?_eq_some_iff.1 h₁
  have hM : M ≠ [] := fun e => by simp [e] at h₃
  obtain ⟨m, z, rfl⟩ : ∃ m z, M = m ++ [z] := ⟨_, _, (List.dropLast_append_getLast hM).symm⟩
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at h₂
  have hj₁ : ∀ t ∈ fan v (m ++ [z]), j ∉ t := fun t ht e => by
    rcases (mem_of_mem_fan ht).2 j e with e | e
    · exact h₂.1.2 e.symm
    · exact h₂.2.2.2 j (by simpa using e) j rfl rfl
  refine ⟨z, fun e => h₂.1.1.2 e.symm, fun e => h₂.2.2.2 z (Or.inr rfl) j rfl e, ?_⟩
  rw [← Finset.filter_filter, h₄, show m ++ [z] ++ [j] = m ++ z :: [j] by simp, fan_append_cons,
    fan_cons_cons, fan_singleton, insert_empty_eq, Finset.filter_union,
    Finset.filter_false_of_mem hj₁, Finset.empty_union, Finset.filter_singleton,
    if_pos (by simp)]
  rw [Finset.singleton_inj]
  ext; simp; tauto

/-- An edge that is no side lies in two triangles. -/
theorem card_filter_of_not_isSide (h : IsStarred w D) {t : Finset U} {v y : U} (ht : t ∈ D)
    (hv : v ∈ t) (hy : y ∈ t) (hvy : v ≠ y) (hs : ¬IsSide w v y) :
    (D.filter fun t => v ∈ t ∧ y ∈ t).card = 2 := by
  have key : ∀ {F : Finset (Finset U)} {m n : List U} {a b : U},
      (v :: (m ++ a :: y :: b :: n)).Nodup → D.filter (v ∈ ·) = F →
        F.filter (y ∈ ·) = (fan v (m ++ a :: y :: b :: n)).filter (y ∈ ·) →
        (D.filter fun t => v ∈ t ∧ y ∈ t).card = 2 := by
    intro F m n a b hn hF he
    rw [← Finset.filter_filter, hF, he, filter_fan_middle hn]
    refine Finset.card_pair fun e => ?_
    have : a ∈ ({v, y, b} : Finset U) := e ▸ by simp
    simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
      not_or] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    exacts [hn.1.2.1 h.symm, hn.2.2.1.1.1 h, hn.2.2.1.1.2.1 h]
  by_cases hvw : v ∈ w
  · obtain ⟨⟨j, hj⟩, p, hp⟩ := exists_mem_sides hvw
    obtain ⟨L, hL⟩ := h.star_rim hp hj
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := id hL
    have hyL : y ∈ L := by
      have : t ∈ fan v L := h₄ ▸ Finset.mem_filter.2 ⟨ht, hv⟩
      exact ((mem_of_mem_fan this).2 y hy).resolve_left hvy.symm
    obtain ⟨m, n, rfl⟩ := List.append_of_mem hyL
    have hm : m ≠ [] := by
      rintro rfl
      simp at h₀
      exact hs (h₀ ▸ Or.inr hp)
    have hn : n ≠ [] := by
      rintro rfl
      simp at h₁
      exact hs (h₁ ▸ Or.inl hj)
    obtain ⟨m, a, rfl⟩ : ∃ m' a, m = m' ++ [a] := ⟨_, _, (List.dropLast_append_getLast hm).symm⟩
    obtain ⟨b, n, rfl⟩ := List.exists_cons_of_ne_nil hn
    have e : m ++ [a] ++ y :: b :: n = m ++ a :: y :: b :: n := by simp
    exact key (e ▸ h₂) h₄ (by rw [e])
  · obtain ⟨L, hn, hlen, hf⟩ := h.star_inner ht hv hvw
    have hyL : y ∈ L := by
      have : t ∈ cone v L := hf ▸ Finset.mem_filter.2 ⟨ht, hv⟩
      exact ((mem_of_mem_cone this).2 y hy).resolve_left hvy.symm
    -- turn the cycle so that `y` comes second
    obtain ⟨a, b, n, hn', hf'⟩ : ∃ a b n, (v :: a :: y :: b :: n).Nodup ∧
        cone v L = cone v (a :: y :: b :: n) := by
      obtain ⟨m, n, rfl⟩ := List.append_of_mem hyL
      have hrot : ∀ m n : List U, cone v (m ++ n) = cone v (n ++ m) := by
        intro m
        induction m with
        | nil => intro n; simp
        | cons z m ih =>
          intro n
          rw [List.cons_append, ← cone_rotate, List.append_assoc, ih, List.append_assoc]
          rfl
      have hne : n ++ m ≠ [] := fun e => by
        simp only [List.append_eq_nil_iff] at e
        simp [e] at hlen
      obtain ⟨q, a, hq⟩ : ∃ q a, n ++ m = q ++ [a] :=
        ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
      have hp : (m ++ y :: n).Perm (a :: y :: q) := by
        refine List.perm_append_comm.trans ?_
        rw [List.cons_append, hq]
        exact ((List.perm_append_singleton a q).cons y).trans (List.Perm.swap a y q)
      obtain ⟨b, q, rfl⟩ : ∃ b q', q = b :: q' := List.exists_cons_of_ne_nil fun e => by
        have := hp.length_eq
        simp [e] at this hlen
        omega
      refine ⟨a, b, q, (hp.cons v).nodup_iff.1 hn, ?_⟩
      rw [hrot m, List.cons_append, hq]
      exact (hrot [a] (y :: b :: q)).symm
    refine key (m := []) hn' (hf.trans hf') ?_
    rw [List.nil_append, cone_cons_cons]
    have he : fan v (y :: b :: n ++ [a]) =
        fan v (y :: b :: n) ∪ fan v ((b :: n).getLast (by simp) :: [a]) := by
      have hz : y :: b :: n ++ [a] =
          (y :: b :: n).dropLast ++ (b :: n).getLast (by simp) :: [a] := by
        conv_lhs => rw [← List.dropLast_append_getLast (l := y :: b :: n) (by simp)]
        simp
      rw [hz, fan_append_cons]
      congr 2
      conv_rhs => rw [← List.dropLast_append_getLast (l := y :: b :: n) (by simp)]
      simp
    have hlast : ∀ t ∈ fan v ((b :: n).getLast (by simp) :: [a]), y ∉ t := fun t ht hyt => by
      have hz := List.getLast_mem (l := b :: n) (by simp)
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn'
      rcases (mem_of_mem_fan ht).2 y hyt with e | e
      · exact hn'.1.2.1 e.symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
        rcases e with e | e
        · rcases List.mem_cons.1 (e ▸ hz) with e | e
          exacts [hn'.2.2.1.1 e, hn'.2.2.1.2 e]
        · exact hn'.2.1.1 e.symm
    rw [fan_cons_cons v a y, Finset.filter_insert, if_pos (by simp), Finset.filter_insert,
      if_pos (by simp), he, Finset.filter_union, Finset.filter_false_of_mem hlast,
      Finset.union_empty]

/-- **The boundary of the whole is the rim.** -/
theorem boundarySum_self (h : IsStarred w D) {e : Finset U} (he : e ∈ edges D) :
    boundarySum D e = if e ∈ sideEdges w then 1 else 0 := by
  obtain ⟨x, y, hxy, rfl⟩ := exists_of_mem_edges he
  obtain ⟨t, ht, hx, hy⟩ := (mem_edges_pair hxy).1 he
  rw [boundarySum_pair]
  split_ifs with hs
  · obtain ⟨⟨a, b⟩, hp, e⟩ := Finset.mem_image.1 hs
    obtain ⟨z, -, -, hf⟩ := h.filter_side (List.mem_toFinset.1 hp)
    have e' : D.filter (fun t => x ∈ t ∧ y ∈ t) = D.filter fun t => a ∈ t ∧ b ∈ t := by
      refine Finset.filter_congr fun t _ => ?_
      have := congrArg (fun s : Finset U => s ⊆ t) e
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, eq_iff_iff] at this
      exact this.symm
    rw [e', hf, Finset.card_singleton, Nat.cast_one]
  · rw [h.card_filter_of_not_isSide ht hx hy hxy fun e => hs ?_]
    · rfl
    · simp only [sideEdges, Finset.mem_image, List.mem_toFinset]
      rcases e with e | e
      exacts [⟨_, e, rfl⟩, ⟨_, e, Finset.pair_comm _ _⟩]

end IsStarred

end ShortProofs.TuraevViroExtended.DiscMoves
