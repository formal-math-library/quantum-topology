/-
The winding of a component through a ring that it does not link.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramBase
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnLinking
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Walk

/-!
# The winding through a ring

On levels of crossings and moves of brackets the crossings of two components are read from the
components and the directions on the cut above: a crossing exchanges two neighbours and counts
their sign.  A ring at the left of a bundle crosses each strand of the bundle twice with one sign,
so if the ring is a component that links another component zero times, the strands of the bundle
on that component go upwards as often as downwards.

* `SkeinStructure.LoopExpansion.CrossSum`: the crossings read from a word.
* `SkeinStructure.LoopExpansion.CrossSum.sum_mixedSign`: they are those of a diagram.
* `SkeinStructure.LoopExpansion.crossSum_ringBundleLeftMiddle`: the crossings of a ring.
* `SkeinStructure.LoopExpansion.sum_bundle_eq_zero`: the bundle winds zero times.
* `SkeinStructure.LoopExpansion.sum_bundle_edges_eq_zero`: the same on the edges.
-/

open scoped Manifold
open Kontsevich (Level ParenthesizedDiagram)
open Kontsevich.Level.Shape

namespace SkeinStructure.LoopExpansion

/-- The sign of a crossing of two points, each given by whether it lies on either of two components
and by its direction: it counts when the components of the points are the two. -/
def pointsSign (pos : Bool) (x y : Bool × Bool × Bool) : ℤ :=
  if (x.1 ∧ y.2.1) ∨ (x.2.1 ∧ y.1) then
    (if pos then 1 else -1) * (if x.2.2 = y.2.2 then 1 else -1)
  else 0

/-- The sign does not depend on the order of the two points. -/
theorem pointsSign_comm (pos : Bool) (x y : Bool × Bool × Bool) :
    pointsSign pos x y = pointsSign pos y x := by
  obtain ⟨a, b, u⟩ := x
  obtain ⟨a', b', u'⟩ := y
  cases a <;> cases b <;> cases u <;> cases a' <;> cases b' <;> cases u' <;> rfl

/-- The levels of crossings and moves carry the word `w` of a cut to the word `w'`, the crossings
counting `n`. -/
inductive CrossSum : List Level.Shape → List (Bool × Bool × Bool) → ℤ →
    List (Bool × Bool × Bool) → Prop
  | nil (w : List (Bool × Bool × Bool)) : CrossSum [] w 0 w
  | cross (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length)
      {A : List (Bool × Bool × Bool)} (x y : Bool × Bool × Bool)
      {B : List (Bool × Bool × Bool)} (hA : A.length = i) {ls : List Level.Shape} {n : ℤ}
      {w' : List (Bool × Bool × Bool)} (h : CrossSum ls (A ++ y :: x :: B) n w') :
      CrossSum (.crossing pos t i (hi := hi) :: ls) (A ++ x :: y :: B) (pointsSign pos x y + n) w'
  | move (rev : Bool) (t : FreeMagma Unit) (i : ℕ) (a b c : FreeMagma Unit) (hi : i < t.length)
      {ls : List Level.Shape} {w : List (Bool × Bool × Bool)} {n : ℤ}
      {w' : List (Bool × Bool × Bool)} (h : CrossSum ls w n w') :
      CrossSum (.move rev t i a b c (hi := hi) :: ls) w n w'

/-- Levels after one another. -/
theorem CrossSum.append {ls ls' : List Level.Shape} {w w' w'' : List (Bool × Bool × Bool)}
    {n n' : ℤ} (h : CrossSum ls w n w') (h' : CrossSum ls' w' n' w'') :
    CrossSum (ls ++ ls') w (n + n') w'' := by
  induction h with
  | nil => simpa using h'
  | cross pos t i hi x y hA _ ih =>
    simpa [add_assoc] using CrossSum.cross pos t i hi x y hA (ih h')
  | move rev t i a b c hi _ ih => exact CrossSum.move rev t i a b c hi (ih h')

/-- A strand passing a bundle to the right crosses each of its strands. -/
theorem crossSum_passRight (pos : Bool) : ∀ (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length)
    (s : Bool × Bool × Bool) (A W B : List (Bool × Bool × Bool)), A.length = i →
    W.length = P.length →
    CrossSum (passRight pos P t i hi) (A ++ s :: (W ++ B)) (W.map (pointsSign pos s)).sum
      (A ++ (W ++ s :: B))
  | .of _, t, i, hi, s, A, W, B, hA, hW => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (hW.trans rfl)
    simpa [passRight] using CrossSum.cross pos t i hi s x hA (CrossSum.nil (A ++ x :: s :: B))
  | .mul P Q, t, i, hi, s, A, W, B, hA, hW => by
    change W.length = P.length + Q.length at hW
    obtain ⟨U, V, rfl, hU, hV⟩ : ∃ U V, W = U ++ V ∧ U.length = P.length ∧ V.length = Q.length :=
      ⟨W.take P.length, W.drop P.length, (List.take_append_drop _ _).symm,
        by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
    have h₁ := crossSum_passRight pos P (graftLeaf (.of () * Q) t i) i
      (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)) s A U (V ++ B) hA hU
    have h₂ := crossSum_passRight pos Q (graftLeaf (P * .of ()) t i) (i + P.length)
      (add_lt_length_graftLeaf _ t hi (Nat.lt_succ_self _)) s (A ++ U) V B
      (by simp only [List.length_append]; omega) hV
    simp only [List.append_assoc] at h₁ h₂
    have := CrossSum.move false t i (.of ()) P Q hi (h₁.append
      (CrossSum.move true t i P (.of ()) Q hi
        (h₂.append (CrossSum.move false t i P Q (.of ()) hi (CrossSum.nil _)))))
    simpa [passRight, List.append_assoc] using this

/-- A strand passing a bundle to the left crosses each of its strands. -/
theorem crossSum_passLeft (pos : Bool) : ∀ (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length)
    (s : Bool × Bool × Bool) (A W B : List (Bool × Bool × Bool)), A.length = i →
    W.length = P.length →
    CrossSum (passLeft pos P t i hi) (A ++ (W ++ s :: B)) (W.map (pointsSign pos s)).sum
      (A ++ s :: (W ++ B))
  | .of _, t, i, hi, s, A, W, B, hA, hW => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (hW.trans rfl)
    simpa [passLeft, pointsSign_comm pos x s] using
      CrossSum.cross pos t i hi x s hA (CrossSum.nil (A ++ s :: x :: B))
  | .mul P Q, t, i, hi, s, A, W, B, hA, hW => by
    change W.length = P.length + Q.length at hW
    obtain ⟨U, V, rfl, hU, hV⟩ : ∃ U V, W = U ++ V ∧ U.length = P.length ∧ V.length = Q.length :=
      ⟨W.take P.length, W.drop P.length, (List.take_append_drop _ _).symm,
        by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
    have h₁ := crossSum_passLeft pos P (graftLeaf (.of () * Q) t i) i
      (add_lt_length_graftLeaf (j := 0) _ t hi (FreeMagma.length_pos _)) s A U (V ++ B) hA hU
    have h₂ := crossSum_passLeft pos Q (graftLeaf (P * .of ()) t i) (i + P.length)
      (add_lt_length_graftLeaf _ t hi (Nat.lt_succ_self _)) s (A ++ U) V B
      (by simp only [List.length_append]; omega) hV
    simp only [List.append_assoc] at h₁ h₂
    have := CrossSum.move true t i P Q (.of ()) hi (h₂.append
      (CrossSum.move false t i P (.of ()) Q hi
        (h₁.append (CrossSum.move true t i (.of ()) P Q hi (CrossSum.nil _)))))
    simpa [passLeft, List.append_assoc, add_comm] using this

/-- **A ring crosses each strand of the bundle twice with one sign.** -/
theorem crossSum_ringBundleLeftMiddle (pos : Bool) (P t : FreeMagma Unit) (hi : 0 < t.length)
    (z s : Bool × Bool × Bool) (W B : List (Bool × Bool × Bool)) (hW : W.length = P.length) :
    CrossSum (ringBundleLeftMiddle pos P t 0 hi) (z :: s :: (W ++ B))
      (2 * (W.map (pointsSign pos s)).sum) (z :: s :: (W ++ B)) := by
  have hr := crossSum_passRight pos P (graftLeaf (.of () * .of ()) t 0) (0 + 1)
    (succ_lt_pairTree t hi) s [z] W B rfl hW
  have hl := crossSum_passLeft pos P (graftLeaf (.of () * .of ()) t 0) (0 + 1)
    (succ_lt_pairTree t hi) s [z] W B rfl hW
  have := CrossSum.move true t 0 (.of ()) (.of ()) P hi (hr.append (hl.append
    (CrossSum.move false t 0 (.of ()) (.of ()) P hi (CrossSum.nil _))))
  simpa [ringBundleLeftMiddle, two_mul] using this

variable {k : ℕ} (D : ParenthesizedDiagram k) (c c' : Fin k)

/-- What the crossings of two components see at a point of a cut. -/
def pointData (x : ℕ × ℕ) : Bool × Bool × Bool :=
  (decide (x ∈ D.walk c), decide (x ∈ D.walk c'), D.isUp x)

/-- The word of a cut that the crossings of two components see. -/
def cutData (j : ℕ) : List (Bool × Bool × Bool) :=
  (List.range (cutWidth D.levels j)).map fun p => pointData D c c' (j, p)

variable {D c c'}

/-- A strand through a level looks the same below it. -/
theorem pointData_thru {j p : ℕ} (hj : j + 1 < D.levels.length)
    (hp : p < D.levels[j].above.length) (hne : ¬ D.levels[j].IsCupEnd p) :
    pointData D c c' (j + 1, D.levels[j].thru p) = pointData D c c' (j, p) := by
  obtain ⟨-, hlt, -⟩ := simpleThrough_row hp hne
  obtain ⟨u, hu⟩ : ∃ u : D.Strand, u.1 = (j, p) :=
    ⟨⟨_, D.mem_cutPoints_iff.2 ⟨show j < D.levels.length by omega,
      by rw [cutWidth_eq (by omega : j < D.levels.length)]; exact hp⟩⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : D.Strand, v.1 = (j + 1, D.levels[j].thru p) :=
    ⟨⟨_, D.mem_cutPoints_iff.2 ⟨hj, D.chained.below_eq (by omega : j < D.levels.length) ▸ hlt⟩⟩,
      rfl⟩
  have he : D.edge v = D.edge u :=
    D.edge_thru (s := u) (s' := v) (by rw [hu]; exact (by omega : j < D.levels.length))
      (by simp only [hu]; exact hne) (by simp only [hu, hv]) (by simp only [hu, hv])
  have hup : D.isUp v.1 = D.isUp u.1 := by
    rw [D.isUp_eq_isUp_edge, he, ← D.isUp_eq_isUp_edge]
  rw [hu, hv] at hup
  simp only [pointData, mem_walk_thru_iff (by omega : j < D.levels.length) hp hne, hup]

/-- **The crossings read from the word of a cut are those of the diagram.** -/
theorem CrossSum.sum_mixedSign {ls : List Level.Shape} {w w' : List (Bool × Bool × Bool)} {n : ℤ}
    (h : CrossSum ls w n w') : ∀ {a : ℕ}, a + ls.length < D.levels.length →
    (∀ d (hd : d < ls.length), D.levels[a + d]? = some ls[d]) → w = cutData D c c' a →
    ∑ d ∈ Finset.range ls.length, (D.levels[a + d]?).elim 0 (D.mixedSign c c' (a + d)) = n ∧
      w' = cutData D c c' (a + ls.length) := by
  induction h with
  | nil w => intro a _ _ hw; exact ⟨rfl, hw⟩
  | @cross pos t i hi A x y B hA ls n w' _ ih =>
    intro a hlen hls hw
    rw [List.length_cons] at hlen
    have h0 : D.levels[a]? = some (.crossing pos t i (hi := hi)) := by
      simpa using hls 0 (Nat.succ_pos _)
    obtain ⟨ha, hla⟩ := List.getElem?_eq_some_iff.1 h0
    obtain ⟨e1, e2⟩ := width_crossing pos t i hi
    have hwid : cutWidth D.levels a = A.length + B.length + 2 := by
      have := congrArg List.length hw
      simp [cutData] at this
      omega
    have hwid' : cutWidth D.levels (a + 1) = A.length + B.length + 2 := by
      rw [← D.chained.below_eq ha, ← hwid, cutWidth_eq ha, hla]
      exact e2.trans e1.symm
    have hget : ∀ (p : ℕ) (hp : p < (A ++ x :: y :: B).length),
        (A ++ x :: y :: B)[p] = pointData D c c' (a, p) := fun p hp => by
      simp [hw, cutData]
    have hnext : A ++ y :: x :: B = cutData D c c' (a + 1) := by
      refine List.ext_getElem (by simp [cutData, hwid']; omega) fun p hp hp' => ?_
      simp only [List.length_append, List.length_cons] at hp
      obtain ⟨q, hq, hqp⟩ : ∃ q, q = (if p = i then i + 1 else if p = i + 1 then i else p) ∧
          D.levels[a].thru q = p := by
        refine ⟨_, rfl, ?_⟩
        rw [hla]
        simp only [Kontsevich.Level.Shape.thru]
        split_ifs <;> omega
      have hqw : q < A.length + B.length + 2 := by subst hq; split_ifs <;> omega
      have hpt := pointData_thru (D := D) (c := c) (c' := c') (j := a) (p := q)
        (show a + 1 < D.levels.length by omega)
        (by rw [← cutWidth_eq ha, hwid]; exact hqw) (by rw [hla]; exact id)
      rw [hqp, ← hget q (by simp; omega)] at hpt
      simp only [cutData, List.getElem_map, List.getElem_range]
      rw [hpt]
      subst hq
      rcases lt_trichotomy p i with h | h | h
      · simp only [if_neg h.ne, if_neg (by omega : p ≠ i + 1)]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      · subst h
        simp only [if_true]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [hA]
      · rcases eq_or_ne p (i + 1) with h' | h'
        · subst h'
          simp only [if_neg (Nat.succ_ne_self i), if_true]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp [hA]
        · simp only [if_neg h.ne', if_neg h']
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          obtain ⟨r, hr⟩ : ∃ r, p - A.length = r + 2 := ⟨p - A.length - 2, by omega⟩
          simp [hr]
    obtain ⟨hsum, hw'⟩ := ih (a := a + 1) (by omega) (fun d hd => by
      simpa [Nat.add_right_comm, Nat.add_assoc] using hls (d + 1) (Nat.succ_lt_succ hd)) hnext
    refine ⟨?_, by rw [hw', List.length_cons]; ring_nf⟩
    rw [List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · rw [Nat.add_zero, h0]
      have hx := hget i (by simp; omega)
      have hy := hget (i + 1) (by simp; omega)
      simp [List.getElem_append_right, hA] at hx hy
      subst hx hy
      simp only [Option.elim_some, ParenthesizedDiagram.mixedSign, pointsSign, pointData,
        decide_eq_true_eq]
      split_ifs <;> simp_all
    · rw [← hsum]
      exact Finset.sum_congr rfl fun d _ => by rw [Nat.add_right_comm, Nat.add_assoc]
  | @move rev t i A B C hi ls w n w' _ ih =>
    intro a hlen hls hw
    rw [List.length_cons] at hlen
    have h0 : D.levels[a]? = some (.move rev t i A B C (hi := hi)) := by
      simpa using hls 0 (Nat.succ_pos _)
    obtain ⟨ha, hla⟩ := List.getElem?_eq_some_iff.1 h0
    have hwid' : cutWidth D.levels (a + 1) = cutWidth D.levels a := by
      rw [← D.chained.below_eq ha, cutWidth_eq ha, hla]
      exact Nat.succ_injective ((width_move rev t i A B C hi).2.trans
          (width_move rev t i A B C hi).1.symm)
    have hnext : w = cutData D c c' (a + 1) := by
      rw [hw, cutData, cutData, hwid']
      refine List.map_congr_left fun p hp => ?_
      rw [List.mem_range, cutWidth_eq ha] at hp
      have := pointData_thru (D := D) (c := c) (c' := c') (j := a) (p := p)
        (show a + 1 < D.levels.length by omega) hp
        (by rw [hla]; exact id)
      rw [hla] at this
      exact this.symm
    obtain ⟨hsum, hw'⟩ := ih (a := a + 1) (by omega) (fun d hd => by
      simpa [Nat.add_right_comm, Nat.add_assoc] using hls (d + 1) (Nat.succ_lt_succ hd)) hnext
    refine ⟨?_, by rw [hw', List.length_cons]; ring_nf⟩
    rw [List.length_cons, Finset.sum_range_succ', ← hsum, Nat.add_zero, h0]
    simp only [Option.elim_some, ParenthesizedDiagram.mixedSign, add_zero]
    exact Finset.sum_congr rfl fun d _ => by rw [Nat.add_right_comm, Nat.add_assoc]

/-- **The bundle of a ring winds zero times through it.** In a diagram presenting a link, with
the levels of a ring at the left of a bundle and the component `c` being the ring, let another
component `c'` have linking number zero with `c`.  Then the strands of the bundle that lie on `c'`
go upwards as often as downwards. -/
theorem sum_bundle_eq_zero {up down : List Level.Shape} {pos : Bool} {P t : FreeMagma Unit}
    {hi : 0 < t.length}
    (hl : D.levels = up ++ (ringBundleLeftShapes pos P t 0 hi ++ down))
    (hc : ∀ y, y ∈ D.walk c ↔ IsRingPlace up.length (ringBundleLeftMiddle pos P t 0 hi) y)
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    (hne : c ≠ c') (hlk : L.toLink.linkingNumber c c' = 0) :
    ∑ q ∈ Finset.range P.length,
      (if (up.length + 1, 2 + q) ∈ D.walk c' then
        (if D.isUp (up.length + 1, 2 + q) then -1 else 1) else 0 : ℤ) = 0 := by
  set ms := ringBundleLeftMiddle pos P t 0 hi with hms
  set u := up.length with hu
  have hl' := hl
  rw [ringBundleLeftShapes, ← hms] at hl'
  have hlen : u + 1 + ms.length < D.levels.length := by
    rw [hl']
    simp only [List.length_append, List.length_cons]
    omega
  have hmid : ∀ d (hd : d < ms.length), D.levels[u + 1 + d]? = some ms[d] := fun d hd => by
    rw [hl', List.getElem?_append_right (by omega),
      show u + 1 + d - up.length = d + 1 by omega, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_left hd,
      List.getElem?_eq_getElem hd]
  obtain ⟨hu', hcap⟩ : ∃ h : u < D.levels.length, D.levels[u] =
      .cap (graftLeaf (.of () * P) t 0) 0 (hi := leaf_lt_leftRingTree P t hi) :=
    List.getElem?_eq_some_iff.1 (by rw [hl', List.getElem?_append_right le_rfl]; simp)
  have hwid : cutWidth D.levels (u + 1) = P.length + t.length + 1 := by
    rw [← D.chained.below_eq hu', hcap, (width_cap _ _ _).2]
    have := length_graftLeaf (.of () * P) t hi
    have e : ((.of () * P : FreeMagma Unit)).length = 1 + P.length := rfl
    omega
  set g := fun p => pointData D c c' (u + 1, p) with hg
  have ht := FreeMagma.length_pos t
  have hw : cutData D c c' (u + 1) = g 0 :: g 1 ::
      ((List.range P.length).map (fun q => g (2 + q)) ++
      (List.range (t.length - 1)).map (fun q => g (2 + P.length + q))) := by
    rw [cutData, hwid, show P.length + t.length + 1 = 2 + (P.length + (t.length - 1)) by omega,
      List.range_add, List.map_append, List.map_map, List.range_add, List.map_append,
      List.map_map]
    simp [List.range_succ, hg, Function.comp_def, Nat.add_assoc]
  obtain ⟨hsum, -⟩ := (crossSum_ringBundleLeftMiddle pos P t hi (g 0) (g 1)
    ((List.range P.length).map fun q => g (2 + q))
    ((List.range (t.length - 1)).map fun q => g (2 + P.length + q))
    (by simp)).sum_mixedSign (D := D) (c := c) (c' := c') (a := u + 1) hlen hmid hw.symm
  -- the component of the ring crosses only in the ring
  have hzero : D.mixedWrithe c c' = 0 := by
    rw [hD.mixedWrithe_eq_two_mul_linkingNumber hne, hlk, mul_zero]
  have hwr : D.mixedWrithe c c' = ∑ d ∈ Finset.range ms.length,
      (D.levels[u + 1 + d]?).elim 0 (D.mixedSign c c' (u + 1 + d)) := by
    rw [ParenthesizedDiagram.mixedWrithe, List.sum_ofFn,
      Finset.sum_congr rfl (g := fun j : Fin D.levels.length =>
        (D.levels[(j : ℕ)]?).elim 0 (D.mixedSign c c' j))
        (fun j _ => by simp),
      Fin.sum_univ_eq_sum_range (fun j => (D.levels[j]?).elim 0 (D.mixedSign c c' j))]
    symm
    refine Finset.sum_bij_ne_zero (fun d _ _ => u + 1 + d)
      (fun d hd _ => Finset.mem_range.2 (by have := Finset.mem_range.1 hd; omega))
      (fun _ _ _ _ _ _ e => by omega) (fun j hj hne' => ?_) (fun _ _ _ => rfl)
    rw [Finset.mem_range] at hj
    rw [List.getElem?_eq_getElem hj, Option.elim_some] at hne'
    cases hlj : D.levels[j] with
    | @crossing pos' t' i hp =>
      rw [hlj] at hne'
      simp only [ParenthesizedDiagram.mixedSign, ne_eq, ite_eq_right_iff, not_forall] at hne'
      obtain ⟨hw', -⟩ := hne'
      obtain ⟨d, hd, hd1⟩ : ∃ d ≤ ms.length, j = u + 1 + d := by
        rcases hw' with ⟨h, -⟩ | ⟨-, h⟩ <;>
          obtain ⟨d, hd, h1, -⟩ := (hc _).1 h <;> exact ⟨d, hd, h1⟩
      rcases hd.eq_or_lt with rfl | hd'
      · exfalso
        obtain ⟨_, hcup⟩ : ∃ h : u + 1 + ms.length < D.levels.length,
            D.levels[u + 1 + ms.length] =
              .cup (graftLeaf (.of () * P) t 0) 0 (hi := leaf_lt_leftRingTree P t hi) :=
          List.getElem?_eq_some_iff.1 (by
            rw [hl', List.getElem?_append_right (by omega),
              show u + 1 + ms.length - up.length = ms.length + 1 by omega, List.cons_append,
              List.getElem?_cons_succ, List.getElem?_append_left (by simp),
              List.getElem?_append_right le_rfl]
            simp)
        subst hd1
        rw [hcup] at hlj
        cases hlj
      · refine ⟨d, Finset.mem_range.2 hd', ?_, hd1.symm⟩
        subst hd1
        rw [List.getElem?_eq_getElem hj, Option.elim_some, hlj]
        simp only [ParenthesizedDiagram.mixedSign, if_pos hw']
        cases pos' <;> split_ifs <;> norm_num
    | cap t' q => rw [hlj] at hne'; exact absurd rfl hne'
    | cup t' q => rw [hlj] at hne'; exact absurd rfl hne'
    | move r t' q A B C => rw [hlj] at hne'; exact absurd rfl hne'
  rw [hzero, hsum] at hwr
  -- the side of the ring is on the ring alone, the bundle is not on it
  have hs : (u + 1, 1) ∈ D.walk c := (hc _).2 ⟨0, Nat.zero_le _, rfl, Or.inr rfl⟩
  have hs' : (u + 1, 1) ∉ D.walk c' := fun h => hne
    ((D.componentOf_eq_iff ⟨_, D.mem_cutPoints_of_mem_walk h⟩ c).2 hs |>.symm.trans
      ((D.componentOf_eq_iff ⟨_, D.mem_cutPoints_of_mem_walk h⟩ c').2 h))
  have hterm : ∀ q, pointsSign pos (g 1) (g (2 + q)) =
      ((if pos then 1 else -1) * if D.isUp (u + 1, 1) then -1 else 1) *
        (if (u + 1, 2 + q) ∈ D.walk c' then
          (if D.isUp (u + 1, 2 + q) then -1 else 1) else 0 : ℤ) := fun q => by
    simp only [pointsSign, hg, pointData, hs, hs', decide_true, decide_false]
    by_cases h : (u + 1, 2 + q) ∈ D.walk c' <;> cases D.isUp (u + 1, 1) <;>
      cases D.isUp (u + 1, 2 + q) <;> cases pos <;> simp [h]
  simp only [List.map_map, Function.comp_def, hterm, List.sum_map_mul_left] at hwr
  have hsum' : ∀ F : ℕ → ℤ, ((List.range P.length).map F).sum = ∑ q ∈ Finset.range P.length, F q :=
    fun F => rfl
  rw [hsum'] at hwr
  have := mul_eq_zero.1 ((mul_eq_zero.1 hwr.symm).resolve_left two_ne_zero)
  refine this.resolve_left ?_
  cases pos <;> cases D.isUp (u + 1, 1) <;> norm_num

/-- **The edges of the bundle wind zero times**: the same sum over the edges `S` of the strands of
the bundle. -/
theorem sum_bundle_edges_eq_zero {up down : List Level.Shape} {pos : Bool} {P t : FreeMagma Unit}
    {hi : 0 < t.length}
    (hl : D.levels = up ++ (ringBundleLeftShapes pos P t 0 hi ++ down))
    (hc : ∀ y, y ∈ D.walk c ↔ IsRingPlace up.length (ringBundleLeftMiddle pos P t 0 hi) y)
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    (hne : c ≠ c') (hlk : L.toLink.linkingNumber c c' = 0)
    (p : Fin k → D.Strand) (hp : ∀ c, D.componentOf (p c) = c)
    {S : Finset (Fin (2 * D.maxima))}
    (hS : ∀ e, e ∈ S ↔
      ∃ z : D.Strand, ∃ q < P.length, z.1 = (up.length + 1, 2 + q) ∧ D.edge z = e) :
    ∑ e ∈ S with (D.isBase_pairBelow p hp).comp e = c',
      (if StrandChord.Plat.isUp e then (-1 : ℤ) else 1) = 0 := by
  rw [← sum_bundle_eq_zero hl hc hD hne hlk, Finset.sum_filter]
  have hu : up.length < D.levels.length ∧ up.length + 1 < D.levels.length := by
    rw [hl, ringBundleLeftShapes]
    simp only [List.length_append, List.length_cons]
    omega
  have hcap : D.levels[up.length]'hu.1 = .cap (graftLeaf (.of () * P) t 0) 0
      (hi := leaf_lt_leftRingTree P t hi) := by
    simp only [hl, ringBundleLeftShapes]
    rw [List.getElem_append_right le_rfl]
    simp
  have hmem : ∀ q ∈ Finset.range P.length,
      (up.length + 1, 2 + q) ∈ Kontsevich.Level.cutPoints D.dirs D.levels.length := fun q hq => by
    refine D.mem_cutPoints_iff.2 ⟨hu.2, ?_⟩
    rw [← D.chained.below_eq hu.1, hcap, (width_cap _ _ _).2]
    have := length_graftLeaf (.of () * P : FreeMagma Unit) t hi
    have e : ((.of () * P : FreeMagma Unit)).length = 1 + P.length := rfl
    rw [Finset.mem_range] at hq
    dsimp only
    omega
  refine (Finset.sum_bij (fun q hq => D.edge ⟨_, hmem q hq⟩)
    (fun q hq => (hS _).2 ⟨_, q, Finset.mem_range.1 hq, rfl, rfl⟩) (fun q hq q' hq' e => ?_)
    (fun e he => ?_) fun q hq => ?_).symm
  · have := congrArg (fun z : D.Strand => z.1.2) (D.edge_injective_level
      (s := ⟨_, hmem q hq⟩) (s' := ⟨_, hmem q' hq'⟩) rfl e)
    simpa using this
  · obtain ⟨z, q, hq, hz, rfl⟩ := (hS e).1 he
    exact ⟨q, Finset.mem_range.2 hq, congrArg D.edge (Subtype.ext hz.symm)⟩
  · have h1 := D.componentOf_eq_iff ⟨_, hmem q hq⟩ c'
    rw [D.comp_edge p hp, ← D.isUp_eq_isUp_edge]
    by_cases h : (up.length + 1, 2 + q) ∈ D.walk c'
    · rw [if_pos h, if_pos (h1.2 h)]
    · rw [if_neg h, if_neg fun e => h (h1.1 e)]

end SkeinStructure.LoopExpansion
