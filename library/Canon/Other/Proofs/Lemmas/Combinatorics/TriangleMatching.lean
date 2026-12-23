import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Non-crossing matchings of points on the sides of a triangle

Points on the rim of a triangle, in their order around it, are paired without crossings so that
no pair lies on one side. Such a pairing is determined by the points.

## Main declarations

* `Canon.IsTriangleMatching`
* `Canon.IsTriangleMatching.eq`: there is at most one.
-/

namespace Canon

open Finset

variable {α : Type*} [LinearOrder α]

/-- An involution of points in order, grouped by `side` into three consecutive blocks, without
crossings and without a pair inside a block. -/
structure IsTriangleMatching (side : α → Fin 3) (M : α → α) : Prop where
  involutive : Function.Involutive M
  side_ne : ∀ x, side (M x) ≠ side x
  nested : ∀ x y, x < y → y < M x → x < M y ∧ M y < M x

namespace IsTriangleMatching

variable [Fintype α] {side : α → Fin 3} {M M' : α → α} (h : IsTriangleMatching side M)

/-- The number of pairs between two sides. -/
def pairCount (side : α → Fin 3) (M : α → α) (i j : Fin 3) : ℕ :=
  #{x | side x = i ∧ side (M x) = j}

include h

/-- Pairs can be counted from either end. -/
lemma pairCount_comm (i j : Fin 3) : pairCount side M i j = pairCount side M j i := by
  refine card_nbij' M M ?_ ?_ (fun x _ => h.involutive x) fun x _ => h.involutive x <;>
    intro x hx <;> simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hx ⊢ <;>
    rw [h.involutive x] <;> exact ⟨hx.2, hx.1⟩

/-- The points of a side are the pairs to the two other sides. -/
lemma card_side (i : Fin 3) :
    #{x | side x = i} = pairCount side M i (i + 1) + pairCount side M i (i + 2) := by
  rw [pairCount, pairCount, ← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union]
    refine ⟨fun hx => ?_, by rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx⟩
    have h1 : ∀ a b : Fin 3, a ≠ b → a = b + 1 ∨ a = b + 2 := by decide
    rcases h1 _ _ (h.side_ne x) with e | e
    · exact .inl ⟨hx, hx ▸ e⟩
    · exact .inr ⟨hx, hx ▸ e⟩
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_univ, true_and] at hx hx'
    have h2 : ∀ a : Fin 3, a + 1 ≠ a + 2 := by decide
    exact h2 i (hx.2.symm.trans hx'.2)

/-- The numbers of pairs depend on the points alone. -/
lemma pairCount_eq (h' : IsTriangleMatching side M') {i j : Fin 3} (hij : i ≠ j) :
    pairCount side M i j = pairCount side M' i j := by
  have h01 := h.pairCount_comm 0 1
  have h02 := h.pairCount_comm 0 2
  have h12 := h.pairCount_comm 1 2
  have g01 := h'.pairCount_comm 0 1
  have g02 := h'.pairCount_comm 0 2
  have g12 := h'.pairCount_comm 1 2
  have c0 := (h.card_side 0).symm.trans (h'.card_side 0)
  have c1 := (h.card_side 1).symm.trans (h'.card_side 1)
  have c2 := (h.card_side 2).symm.trans (h'.card_side 2)
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at c0 c1 c2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    first
      | exact absurd rfl hij
      | omega

variable (hside : Monotone side)
include hside

/-- Between the ends of a pair on the first and second or the second and third side the points
are matched across. -/
lemma adjacent_pair {x : α} {i j : Fin 3} (hx : side x = i) (hy : side (M x) = j)
    (hij : (j : ℕ) = i + 1) :
    #{z | side z = i ∧ x < z} = #{z | side z = j ∧ z < M x} ∧
      (∀ z, side z = i → x ≤ z → side (M z) = j) ∧
        ∀ z, side z = j → z ≤ M x → side (M z) = i := by
  have hxy : x < M x := lt_of_not_ge fun hle => by
    have := hside hle
    rw [hx, hy, Fin.le_def] at this
    omega
  have hin : ∀ z, x < z → z < M x → x < M z ∧ M z < M x ∧
      (side z = i ∧ side (M z) = j ∨ side z = j ∧ side (M z) = i) := by
    intro z h1 h2
    obtain ⟨h3, h4⟩ := h.nested x z h1 h2
    refine ⟨h3, h4, ?_⟩
    have b1 := hside h1.le
    have b2 := hside h2.le
    have b3 := hside h3.le
    have b4 := hside h4.le
    have hne := h.side_ne z
    rw [hx, Fin.le_def] at b1 b3
    rw [hy, Fin.le_def] at b2 b4
    simp only [ne_eq, Fin.ext_iff] at hne ⊢
    omega
  refine ⟨?_, fun z hz hle => ?_, fun z hz hle => ?_⟩
  · refine card_nbij' M M ?_ ?_ (fun z _ => h.involutive z) fun z _ => h.involutive z <;>
      intro z hz <;> simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hz ⊢
    · have hzy : z < M x := lt_of_not_ge fun hle => by
        have := hside hle
        rw [hz.1, hy, Fin.le_def] at this
        omega
      obtain ⟨-, h4, hb⟩ := hin z hz.2 hzy
      rcases hb with ⟨-, hb⟩ | ⟨hb, -⟩
      · exact ⟨hb, h4⟩
      · rw [hz.1] at hb; omega
    · have hxz : x < z := lt_of_not_ge fun hle => by
        have := hside hle
        rw [hz.1, hx, Fin.le_def] at this
        omega
      obtain ⟨h3, -, hb⟩ := hin z hxz hz.2
      rcases hb with ⟨hb, -⟩ | ⟨-, hb⟩
      · rw [hz.1] at hb; omega
      · exact ⟨hb, h3⟩
  · rcases hle.eq_or_lt with rfl | hlt
    · exact hy
    have hzy : z < M x := lt_of_not_ge fun hle => by
      have := hside hle
      rw [hz, hy, Fin.le_def] at this
      omega
    rcases (hin z hlt hzy).2.2 with ⟨-, hb⟩ | ⟨hb, -⟩
    · exact hb
    · rw [hz] at hb; omega
  · rcases hle.eq_or_lt with rfl | hlt
    · rw [h.involutive x]; exact hx
    have hxz : x < z := lt_of_not_ge fun hle => by
      have := hside hle
      rw [hz, hx, Fin.le_def] at this
      omega
    rcases (hin z hxz hlt).2.2 with ⟨hb, -⟩ | ⟨-, hb⟩
    · rw [hz] at hb; omega
    · exact hb

/-- Outside the ends of a pair on the first and third side the points are matched across. -/
lemma outer_pair {x : α} (hx : side x = 0) (hy : side (M x) = 2) :
    #{z | side z = 0 ∧ z < x} = #{z | side z = 2 ∧ M x < z} ∧
      (∀ z, side z = 0 → z ≤ x → side (M z) = 2) ∧
        ∀ z, side z = 2 → M x ≤ z → side (M z) = 0 := by
  have hxy : x < M x := lt_of_not_ge fun hle => by
    have := hside hle
    rw [hx, hy] at this
    exact absurd this (by decide)
  have hlow : ∀ z, side z = 0 → z < x → M x < M z ∧ side (M z) = 2 := by
    intro z hz hzx
    have hMz : M x < M z := by
      by_contra hle
      push Not at hle
      have hxMz : x < M z := lt_of_not_ge fun h1 => by
        have := hside h1
        rw [hx] at this
        exact h.side_ne z ((le_antisymm this (Fin.zero_le _)).trans hz.symm)
      rcases hle.eq_or_lt with e | hlt
      · exact hzx.ne (h.involutive.injective e)
      have := (h.nested x (M z) hxMz hlt).1
      rw [h.involutive z] at this
      exact this.not_gt hzx
    refine ⟨hMz, le_antisymm (by omega) ?_⟩
    exact hy ▸ hside hMz.le
  have hhigh : ∀ z, side z = 2 → M x < z → M z < x ∧ side (M z) = 0 := by
    intro z hz hzx
    have hMz : M z < x := by
      by_contra hle
      push Not at hle
      rcases hle.eq_or_lt with e | hlt
      · exact hzx.ne (by rw [e, h.involutive z])
      rcases lt_or_ge (M z) (M x) with h1 | h1
      · have := (h.nested x (M z) hlt h1).2
        rw [h.involutive z] at this
        exact this.not_gt hzx
      · have := hside h1
        rw [hy] at this
        exact h.side_ne z ((le_antisymm (by omega) this).trans hz.symm)
    refine ⟨hMz, le_antisymm ?_ (Fin.zero_le _)⟩
    exact hx ▸ hside hMz.le
  refine ⟨?_, fun z hz hle => ?_, fun z hz hle => ?_⟩
  · refine card_nbij' M M ?_ ?_ (fun z _ => h.involutive z) fun z _ => h.involutive z <;>
      intro z hz <;> simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hz ⊢
    · exact (hlow z hz.1 hz.2).symm
    · exact (hhigh z hz.1 hz.2).symm
  · rcases hle.eq_or_lt with rfl | hlt
    · exact hy
    · exact (hlow z hz hlt).2
  · rcases hle.eq_or_lt with rfl | hlt
    · rw [h.involutive x]; exact hx
    · exact (hhigh z hz hlt).2

omit h hside

/-- A point of a side is determined by the number of points of the side below it. -/
lemma eq_of_card_below {i : Fin 3} {y y' : α} (hy : side y = i) (hy' : side y' = i)
    (e : #{z | side z = i ∧ z < y} = #{z | side z = i ∧ z < y'}) : y = y' := by
  by_contra hne
  wlog hlt : y < y' generalizing y y'
  · exact this hy' hy e.symm (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne' hne)
  refine (card_lt_card (s := ({z | side z = i ∧ z < y} : Finset α)) ⟨?_, ?_⟩).ne e
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz.1, hz.2.trans hlt⟩
  · intro hsub
    have := hsub (mem_filter.2 ⟨mem_univ y, hy, hlt⟩)
    simp at this

/-- A point of a side is determined by the number of points of the side above it. -/
lemma eq_of_card_above {i : Fin 3} {y y' : α} (hy : side y = i) (hy' : side y' = i)
    (e : #{z | side z = i ∧ y < z} = #{z | side z = i ∧ y' < z}) : y = y' := by
  by_contra hne
  wlog hlt : y < y' generalizing y y'
  · exact this hy' hy e.symm (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne' hne)
  refine (card_lt_card (s := ({z | side z = i ∧ y' < z} : Finset α)) ⟨?_, ?_⟩).ne e.symm
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz.1, hlt.trans hz.2⟩
  · intro hsub
    have := hsub (mem_filter.2 ⟨mem_univ y', hy', hlt⟩)
    simp at this

omit [LinearOrder α] in
/-- A piece of a side cannot go whole to one side while in another matching no point outside it,
and not a given one in it, does. -/
lemma false_of_two_ways {P : α → Prop} [DecidablePred P] {M M' : α → α} {i j : Fin 3} {x : α}
    (hx : side x = i) (hPx : P x) (hM : ∀ z, side z = i → P z → side (M z) = j)
    (hM' : ∀ z, side z = i → side (M' z) = j → z ≠ x ∧ P z)
    (hc : pairCount side M i j = pairCount side M' i j) : False := by
  have h1 : #{z | side z = i ∧ P z} ≤ pairCount side M i j :=
    card_le_card fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨hz.1, hM z hz.1 hz.2⟩
  have h2 : pairCount side M' i j < #{z | side z = i ∧ P z} := by
    refine card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨hz.1, (hM' z hz.1 hz.2).2⟩
    · have := hsub (mem_filter.2 ⟨mem_univ x, hx, hPx⟩)
      simp only [mem_filter, mem_univ, true_and] at this
      exact (hM' x this.1 this.2).1 rfl
  omega

include h hside

/-- The side of the partner is determined by the points. -/
lemma side_apply_eq (h' : IsTriangleMatching side M') (x : α) : side (M x) = side (M' x) := by
  have key : ∀ {M M' : α → α}, IsTriangleMatching side M → IsTriangleMatching side M' → ∀ x,
      side (M x) = side x + 1 → side (M' x) = side x + 2 → False := by
    intro M M' h h' x e e'
    obtain ⟨i, hi⟩ : ∃ i, side x = i := ⟨_, rfl⟩
    rw [hi] at e e'
    fin_cases i
    · refine false_of_two_ways hi (P := fun z => x ≤ z) le_rfl
        (h.adjacent_pair hside hi e rfl).2.1 (fun z hz hz' => ?_) (h.pairCount_eq h' (by decide))
      have hlt : x < z := lt_of_not_ge fun hle =>
        absurd (((h'.outer_pair hside hi e').2.1 z hz hle).symm.trans hz') (by decide)
      exact ⟨hlt.ne', hlt.le⟩
    · have hb := (h'.adjacent_pair (x := M' x) (i := 0) (j := 1) hside e'
        (by rw [h'.involutive x]; exact hi) rfl).2.2
      rw [h'.involutive x] at hb
      refine false_of_two_ways hi (P := fun z => x ≤ z) le_rfl
        (h.adjacent_pair hside hi e rfl).2.1 (fun z hz hz' => ?_) (h.pairCount_eq h' (by decide))
      have hlt : x < z := lt_of_not_ge fun hle =>
        absurd ((hb z hz hle).symm.trans hz') (by decide)
      exact ⟨hlt.ne', hlt.le⟩
    · have ha := (h.outer_pair (x := M x) hside e (by rw [h.involutive x]; exact hi)).2.2
      rw [h.involutive x] at ha
      have hb := (h'.adjacent_pair (x := M' x) (i := 1) (j := 2) hside e'
        (by rw [h'.involutive x]; exact hi) rfl).2.2
      rw [h'.involutive x] at hb
      refine false_of_two_ways hi (P := fun z => x ≤ z) le_rfl ha (fun z hz hz' => ?_)
        (h.pairCount_eq h' (by decide))
      have hlt : x < z := lt_of_not_ge fun hle =>
        absurd ((hb z hz hle).symm.trans hz') (by decide)
      exact ⟨hlt.ne', hlt.le⟩
  have h1 : ∀ a b : Fin 3, a ≠ b → a = b + 1 ∨ a = b + 2 := by decide
  rcases h1 _ _ (h.side_ne x) with e | e <;> rcases h1 _ _ (h'.side_ne x) with e' | e'
  · exact e.trans e'.symm
  · exact (key h h' x e e').elim
  · exact (key h' h x e' e).elim
  · exact e.trans e'.symm

/-- Non-crossing matchings without pairs on one side are unique. -/
theorem eq (h' : IsTriangleMatching side M') : M = M' := by
  funext x
  have hs := h.side_apply_eq hside h' x
  obtain ⟨i, hi⟩ : ∃ i, side x = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, side (M x) = j := ⟨_, rfl⟩
  have hj' : side (M' x) = j := hs.symm.trans hj
  have hij : j ≠ i := hi ▸ hj ▸ h.side_ne x
  have hback : ∀ {N : α → α} {k : Fin 3}, IsTriangleMatching side N → side x = i →
      side (N x) = k → side (N (N x)) = i := fun hN hi _ => by rw [hN.involutive x]; exact hi
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact eq_of_card_below hj hj' ((h.adjacent_pair hside hi hj rfl).1.symm.trans
        (h'.adjacent_pair hside hi hj' rfl).1)
    | exact eq_of_card_above hj hj' ((h.outer_pair hside hi hj).1.symm.trans
        (h'.outer_pair hside hi hj').1)
    | (have e := (h.adjacent_pair (x := M x) hside hj (hback h hi hj) rfl).1
       have e' := (h'.adjacent_pair (x := M' x) hside hj' (hback h' hi hj') rfl).1
       rw [h.involutive x] at e
       rw [h'.involutive x] at e'
       exact eq_of_card_above hj hj' (e.trans e'.symm))
    | (have e := (h.outer_pair (x := M x) hside hj (hback h hi hj)).1
       have e' := (h'.outer_pair (x := M' x) hside hj' (hback h' hi hj')).1
       rw [h.involutive x] at e
       rw [h'.involutive x] at e'
       exact eq_of_card_below hj hj' (e.trans e'.symm))

end IsTriangleMatching

end Canon
