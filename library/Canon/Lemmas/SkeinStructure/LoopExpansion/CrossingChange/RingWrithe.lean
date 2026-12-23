/-
The writhes at a ring round a pair of opposite strands of one component.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnLinking
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingComponent

/-!
# The writhes at a ring round a pair

Let a diagram have a ring round two neighbouring strands of opposite directions that belong to
one component.  The ring does not cross itself and crosses each of the two strands twice, with
one sign at each strand, the signs at the two strands being opposite.  So its self-writhe and
all its mixed writhes vanish: the ring is zero-framed and links nothing.

## Main statements

* `SkeinStructure.LoopExpansion.mixedWrithe_ringPair`: the mixed writhes.
-/

open scoped Manifold
open Kontsevich (Level)

namespace SkeinStructure.LoopExpansion

variable {k : ℕ} (D : Kontsevich.ParenthesizedDiagram k)

/-- The self-writhe is the writhe of a component with itself. -/
theorem selfWrithe_eq_mixedWrithe (c : Fin k) : D.selfWrithe c = D.mixedWrithe c c := by
  rw [Kontsevich.ParenthesizedDiagram.selfWrithe, Kontsevich.ParenthesizedDiagram.mixedWrithe]
  refine congrArg List.sum (congrArg List.ofFn (funext fun j => ?_))
  cases D.levels[j] <;>
    simp [Kontsevich.ParenthesizedDiagram.selfSign, Kontsevich.ParenthesizedDiagram.mixedSign]

/-- The place of the first strand of the pair, counted from the place of the pair, on the cut `m`
below the maximum of the ring. -/
def pairFirst (m : ℕ) : ℕ :=
  [0, 0, 0, 0, 0, 0, 1, 1, 1].getD m 0

/-- The place of the second strand of the pair. -/
def pairSecond (m : ℕ) : ℕ :=
  [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2].getD m 1

/-- The two strands of the pair go through the levels of the ring. -/
theorem thru_ringPairShapes_pair (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    ∀ m (hm : m < (ringPairShapes t i hi).length), m < 10 →
      (¬ ((ringPairShapes t i hi)[m].IsCupEnd (i + pairFirst m)) ∧
        (ringPairShapes t i hi)[m].thru (i + pairFirst m) = i + pairFirst (m + 1)) ∧
      (¬ ((ringPairShapes t i hi)[m].IsCupEnd (i + pairSecond m)) ∧
        (ringPairShapes t i hi)[m].thru (i + pairSecond m) = i + pairSecond (m + 1)) := by
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, hM, e⟩ := ringPairShapes_eq t i hi
  have mv : ∀ n p, (¬ (M n).IsCupEnd p) ∧ (M n).thru p = p := by
    intro n p
    obtain ⟨rev, u, k, A, B, C, hk, em, -⟩ := hM n
    rw [em]
    exact ⟨id, rfl⟩
  simp only [e]
  intro m hm h10
  interval_cases m <;>
    first
      | (simp [pairFirst, pairSecond, mv]; done)
      | (simp [pairFirst, pairSecond, Level.Shape.IsCupEnd, Level.Shape.thru] <;> omega)

variable {pre post : List Level.Shape} {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
  (hl : D.levels = pre ++ (ringPairShapes t i hi ++ post))
  {s a b : D.Strand} (hs : s.1 = (pre.length + 1, i + 2)) (ha : a.1 = (pre.length, i))
  (hb : b.1 = (pre.length, i + 1)) (hab : D.componentOf a = D.componentOf b)
  (hopp : D.isUp a.1 ≠ D.isUp b.1)

/-- The four signs at a ring round a pair of opposite directions cancel. -/
theorem pairSign_add_eq_zero {x y : Bool} (P : Prop) [Decidable P] (w : Bool) (hxy : x ≠ y) :
    (if P then (if y = w then (1 : ℤ) else -1) else 0) +
      ((if P then (if x = w then 1 else -1) else 0) +
        ((if P then (if x = w then 1 else -1) else 0) + if P then (if y = w then 1 else -1) else 0))
      = 0 := by
  cases x <;> cases y <;> cases w <;> split_ifs <;> simp_all

include hl in
/-- The levels of the ring in the diagram. -/
theorem getElem_ringPair {m : ℕ} (hm : m < 14) : ∃ (h : pre.length + m < D.levels.length)
    (h' : m < (ringPairShapes t i hi).length),
      D.levels[pre.length + m] = (ringPairShapes t i hi)[m] := by
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, -, e⟩ := ringPairShapes_eq t i hi
  have h14 : (ringPairShapes t i hi).length = 14 := by rw [e]; rfl
  have hlen : D.levels.length = pre.length + (14 + post.length) := by
    rw [hl, List.length_append, List.length_append, h14]
  refine ⟨by omega, by omega, ?_⟩
  simp only [hl]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  simp

include hl in
/-- A strand followed through the levels of the ring keeps its component and direction. -/
theorem exists_point_ringPair {p : ℕ → ℕ} {l u : ℕ} {z : D.Strand} (hlu : l ≤ u) (hu : u < 14)
    (hz : z.1 = (pre.length + l, i + p l))
    (hp : ∀ m (hm : m < (ringPairShapes t i hi).length), l ≤ m → m < u →
      ¬ ((ringPairShapes t i hi)[m].IsCupEnd (i + p m)) ∧
        (ringPairShapes t i hi)[m].thru (i + p m) = i + p (m + 1)) :
    ∃ w : D.Strand, w.1 = (pre.length + u, i + p u) ∧ D.isUp w.1 = D.isUp z.1 ∧
      D.componentOf w = D.componentOf z := by
  obtain ⟨hlen, _, _⟩ := getElem_ringPair D hl hu
  obtain ⟨w, hw, he⟩ := exists_edge_eq_of_thru D (fun x => i + p (x - pre.length))
    (a := pre.length + l) (b := pre.length + u) (by omega) hlen (fun x hx hx' => by
      obtain ⟨m, rfl⟩ : ∃ m, x = pre.length + m := ⟨x - pre.length, by omega⟩
      obtain ⟨_, hm, h⟩ := getElem_ringPair D hl (m := m) (by omega)
      simpa [h, Nat.add_assoc] using hp m hm (by omega) (by omega)) (s := z) (by simpa using hz)
  exact ⟨w, by simpa using hw, by rw [D.isUp_eq_isUp_edge, he, ← D.isUp_eq_isUp_edge],
    D.componentOf_eq_of_edge_eq he⟩

include hl hs in
/-- The points of the component of the ring. -/
theorem mem_walk_ringPair {x : ℕ × ℕ} (hx : x ∈ D.walk (D.componentOf s)) :
    pre.length < x.1 ∧ x.1 ≤ pre.length + 13 ∧
      (x.2 = i + ringPairLeft (x.1 - pre.length) ∨ x.2 = i + 3) :=
  (componentOf_eq_iff_ringPair D hl hs ⟨x, D.mem_cutPoints_of_mem_walk hx⟩).1
    ((D.componentOf_eq_iff _ _).2 hx)

include hl hs in
/-- The sign of a crossing of the ring with a strand of the pair. -/
theorem mixedSign_ringPair (c' : Fin k) {m : ℕ} {p : ℕ → ℕ} {z : D.Strand} (h1 : 1 ≤ m)
    (h10 : m ≤ 10) (hz : z.1 = (pre.length, i + p 0))
    (hne' : p m ≠ 3)
    (hp : ∀ l (hm : l < (ringPairShapes t i hi).length), l < 10 →
      ¬ ((ringPairShapes t i hi)[l].IsCupEnd (i + p l)) ∧
        (ringPairShapes t i hi)[l].thru (i + p l) = i + p (l + 1))
    {S : FreeMagma Unit} {q : ℕ} (hq : q < S.length)
    (hqq : (q = i + p m ∧ q + 1 = i + ringPairLeft m) ∨
      (q = i + ringPairLeft m ∧ q + 1 = i + p m)) :
    D.mixedSign (D.componentOf s) c' (pre.length + m) (.crossing true S q (hi := hq)) =
      if D.componentOf z = c' then (if D.isUp z.1 = D.isUp s.1 then 1 else -1) else 0 := by
  obtain ⟨w, hw, hwu, hwc⟩ := exists_point_ringPair D hl (Nat.zero_le m) (by omega)
    (by simpa using hz) fun l hl' _ hlm => hp l hl' (by omega)
  obtain ⟨r, hr, hru, hrc⟩ := exists_point_ringPair D hl (p := ringPairLeft) (z := s) h1 (by omega)
    (by simpa [ringPairLeft] using hs)
    fun l hl' h0 hlm => (thru_ringPairShapes t i hi l hl' (by omega) (by omega)).1
  have hwn : w.1 ∉ D.walk (D.componentOf s) := fun hx => by
    obtain ⟨-, -, h'⟩ := mem_walk_ringPair D hl hs hx
    simp only [hw, Nat.add_sub_cancel_left] at h'
    omega
  have hwn' : w.1 ∈ D.walk c' ↔ D.componentOf z = c' := by rw [← D.componentOf_eq_iff, hwc]
  have hrm : r.1 ∈ D.walk (D.componentOf s) := by rw [← D.componentOf_eq_iff, hrc]
  simp only [Kontsevich.ParenthesizedDiagram.mixedSign]
  rcases hqq with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [show (pre.length + m, q) = w.1 by rw [hw, e1],
      show (pre.length + m, q + 1) = r.1 by rw [hr, e2]]
    simp [hwn, hwn', hrm, hwu, hru]
  · rw [show (pre.length + m, q) = r.1 by rw [hr, e1],
      show (pre.length + m, q + 1) = w.1 by rw [hw, e2]]
    simp [hwn, hwn', hrm, hwu, hru, eq_comm]

include hl hs in
/-- The ring has crossings at four levels only. -/
theorem mixedSign_eq_zero_ringPair (c' : Fin k) {j : ℕ} (hj : j < D.levels.length)
    (hj' : j ∉ ({pre.length + 3, pre.length + 5, pre.length + 8, pre.length + 10} : Finset ℕ)) :
    D.mixedSign (D.componentOf s) c' j D.levels[j] = 0 := by
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, hM, e⟩ := ringPairShapes_eq t i hi
  cases hl' : D.levels[j] with
  | crossing pos t' q =>
    rename_i hq
    simp only [Kontsevich.ParenthesizedDiagram.mixedSign, ite_eq_right_iff]
    intro hx
    exfalso
    have hcut : pre.length < j ∧ j ≤ pre.length + 13 := by
      rcases hx with ⟨hx, -⟩ | ⟨-, hx⟩ <;>
        exact ⟨(mem_walk_ringPair D hl hs hx).1, (mem_walk_ringPair D hl hs hx).2.1⟩
    obtain ⟨m, rfl⟩ : ∃ m, j = pre.length + m := ⟨j - pre.length, by omega⟩
    obtain ⟨_, hm, h⟩ := getElem_ringPair D hl (m := m) (by omega)
    have h' := h.symm.trans hl'
    simp only [e] at h'
    have hM' : ∀ l, M l ≠ .crossing pos t' q (hi := hq) := fun l he => by
      obtain ⟨rev, u, k', A, B, C, hk, em, -⟩ := hM l
      rw [em] at he
      cases he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
    have hm13 : m ≤ 13 := by omega
    interval_cases m <;> first | omega | exact hM' _ h' | cases h'
  | cap t' q => simp [Kontsevich.ParenthesizedDiagram.mixedSign]
  | cup t' q => simp [Kontsevich.ParenthesizedDiagram.mixedSign]
  | move rev t' q A B C => simp [Kontsevich.ParenthesizedDiagram.mixedSign]

include hl hs ha hb hab hopp in
/-- **A ring round a pair of opposite strands of one component has no writhe**, with itself or
with any component. -/
theorem mixedWrithe_ringPair (c' : Fin k) : D.mixedWrithe (D.componentOf s) c' = 0 := by
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, -, e⟩ := ringPairShapes_eq t i hi
  set f : ℕ → ℤ := fun j => match D.levels[j]? with
    | some l => D.mixedSign (D.componentOf s) c' j l
    | none => 0 with hf
  have hsum : D.mixedWrithe (D.componentOf s) c' = ∑ j ∈ Finset.range D.levels.length, f j := by
    rw [Kontsevich.ParenthesizedDiagram.mixedWrithe, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [hf]
  have hlev : ∀ m, m < 14 → ∀ l, [Level.Shape.cap T (i + 2) (hi := hT), M 0, M 1,
      .crossing true S₁ (i + 1) (hi := h₁), M 2, .crossing true S₂ i (hi := h₂), M 3, M 4,
      .crossing true S₂ i (hi := h₂), M 5, .crossing true S₁ (i + 1) (hi := h₁), M 6, M 7,
      .cup T (i + 2) (hi := hT)][m]? = some l →
      f (pre.length + m) = D.mixedSign (D.componentOf s) c' (pre.length + m) l := by
    intro m hm l hml
    obtain ⟨hlt, hm', h⟩ := getElem_ringPair D hl hm
    rw [← e, List.getElem?_eq_getElem hm', Option.some.injEq] at hml
    simp [hf, List.getElem?_eq_getElem hlt, h, hml]
  have ha' : a.1 = (pre.length, i + pairFirst 0) := by simpa [pairFirst] using ha
  have hb' : b.1 = (pre.length, i + pairSecond 0) := by simpa [pairSecond] using hb
  have hA := fun l hm h => (thru_ringPairShapes_pair t i hi l hm h).1
  have hB := fun l hm h => (thru_ringPairShapes_pair t i hi l hm h).2
  have h3 := (hlev 3 (by omega) _ rfl).trans (mixedSign_ringPair D hl hs c' (p := pairSecond)
    (by omega) (by omega) hb' (by decide) hB h₁
    (by simp [pairSecond, ringPairLeft]))
  have h5 := (hlev 5 (by omega) _ rfl).trans (mixedSign_ringPair D hl hs c' (p := pairFirst)
    (by omega) (by omega) ha' (by decide) hA h₂
    (by simp [pairFirst, ringPairLeft]))
  have h8 := (hlev 8 (by omega) _ rfl).trans (mixedSign_ringPair D hl hs c' (p := pairFirst)
    (by omega) (by omega) ha' (by decide) hA h₂
    (by simp [pairFirst, ringPairLeft]))
  have h10 := (hlev 10 (by omega) _ rfl).trans (mixedSign_ringPair D hl hs c' (p := pairSecond)
    (by omega) (by omega) hb' (by decide) hB h₁
    (by simp [pairSecond, ringPairLeft]))
  obtain ⟨hlt, _, _⟩ := getElem_ringPair D hl (show 13 < 14 by omega)
  have hsub : ({pre.length + 3, pre.length + 5, pre.length + 8, pre.length + 10} : Finset ℕ) ⊆
      Finset.range D.levels.length := fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    omega
  rw [hsum, ← Finset.sum_subset hsub fun j hj hj' => by
    rw [Finset.mem_range] at hj
    simpa [hf, List.getElem?_eq_getElem hj] using mixedSign_eq_zero_ringPair D hl hs c' hj hj']
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton, h3, h5, h8, h10, ← hab, pairSign_add_eq_zero _ _ hopp]

include hl hs ha hb hab hopp in
/-- A ring round a pair of opposite strands of one component has self-writhe zero. -/
theorem selfWrithe_ringPair : D.selfWrithe (D.componentOf s) = 0 :=
  (selfWrithe_eq_mixedWrithe D _).trans (mixedWrithe_ringPair D hl hs ha hb hab hopp _)

end SkeinStructure.LoopExpansion
