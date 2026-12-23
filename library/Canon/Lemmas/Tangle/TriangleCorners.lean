/-
The corners of the triangle of three strands, in a code of the tangle.
-/
import Canon.Lemmas.Tangle.LocalChangeCrossings

/-!
# The corners of a triangle in the code of a tangle

Let the tangles `T` and `T'` be the two sides of a triangle of three strands
(`TangleB.IsTriangleChange`), and let an oriented code `D` be placed on `T`
(`TangleB.RawPD.IsMarking`).  This file finds the triangle in the code: three ends `P`, `Q`, `S` at
the three crossings of the windows such that the arc of `D` that leaves at the end after `P`
ends at `Q`, the one after `Q` ends at `S` and the one after `S` ends at `P`, the strand along
the side that ends at `P` being the window in front.  These are the first clauses of
`TangleB.RawPD.FlipsOrientedTriangle`; the position of the six ends on the tangle is recorded as
well (`TangleB.IsTriangleCorners`).

The three windows cross pairwise, and on each window the piece between its two crossings is an
arc of the code, since the window meets nothing else of the diagram.  The signs `turn₀`, `turn₁`
of a triangle change say that the three corners turn the same way, so that going round the
triangle one turns to the next end counterclockwise at every corner; the direction in which one
goes round, with the window `0` taken first, is the cyclic order `0, 1, 2` or `0, 2, 1` of the
windows.

## Main definitions

* `TangleB.IsTriangleCorners`: the ends `P`, `Q`, `S` of a code placed on a tangle are the
  corners of the triangle of three windows, met in the cyclic order `0`, `i₁`, `i₂`.

## Main results

* `TangleB.IsTriangleChange.eq_of_proj_mem_crossings`: a point of a window over a crossing is
  one of the two crossings of the window with the other windows.
* `TangleB.IsTriangleChange.exists_isTriangleCorners`: the corners exist.
-/

open Set

namespace TangleB

variable {a b k l : ℕ} {T T' : TangleB k l} {x : Fin 3 → Fin k ⊕ Fin l} {lo hi : Fin 3 → ℝ}
  {p p' : Fin 3 → Fin 3 → ℝ} {D : RawPD a b} {o : D.Orientation} {comp : D.Dart → Fin k ⊕ Fin l}
  {par : D.Dart → ℝ}

open RawPD

/-- The ends `P`, `Q`, `S` of the code `D`, placed on the tangle `T` by `comp` and `par`, are the
corners of the triangle of three windows of the components `x 0`, `x 1`, `x 2` of `T` that cross
pairwise, the window `i` meeting the window `j` at its parameter `p i j`.  Here `i₁`, `i₂` are the
windows `1`, `2` in one of their two orders.  The window `0` arrives at `P` from its crossing
with the window `i₂`; the next end counterclockwise is on the window `i₁`, which runs from there
to `Q`; the next end after `Q` is on the window `i₂`, which runs from there to `S`; and the next
end after `S` is on the window `0`, which runs back to `P`.  So the three crossings are
different, the three pieces of the windows are arcs of the code, the strand through `P` is the
window `0`, which is in front, and the strand through `S` is behind it.  Each of the six ends
points along its window to the other crossing of that window. -/
structure IsTriangleCorners (D : RawPD a b) (o : D.Orientation) (T : TangleB k l)
    (comp : D.Dart → Fin k ⊕ Fin l) (par : D.Dart → ℝ) (x : Fin 3 → Fin k ⊕ Fin l)
    (p : Fin 3 → Fin 3 → ℝ) (i₁ i₂ : Fin 3) (P Q S : D.Crossing × ZMod 4) : Prop where
  /-- The first and the second corner are different crossings. -/
  fst_ne_PQ : P.1 ≠ Q.1
  /-- The second and the third corner are different crossings. -/
  fst_ne_QS : Q.1 ≠ S.1
  /-- The first and the third corner are different crossings. -/
  fst_ne_PS : P.1 ≠ S.1
  /-- The arc that leaves at the end after `P` ends at `Q`. -/
  edge_rot_P : D.edge (Sum.inl (D.rot P)) = Sum.inl Q
  /-- The arc that leaves at the end after `Q` ends at `S`. -/
  edge_rot_Q : D.edge (Sum.inl (D.rot Q)) = Sum.inl S
  /-- The arc that leaves at the end after `S` ends at `P`. -/
  edge_rot_S : D.edge (Sum.inl (D.rot S)) = Sum.inl P
  /-- The strand through `P` is in front. -/
  isOver_P : D.isOver P = true
  /-- The strand through `S` is behind. -/
  isOver_S : D.isOver S = false
  /-- The end `P` sits on the window `0`, at its crossing with the window `i₁`. -/
  markPoint_P : markPoint T comp par (Sum.inl P) = T.curve (x 0) (p 0 i₁)
  /-- The end `P` points to the crossing of the window `0` with the window `i₂`. -/
  out_P : o.out (Sum.inl P) = true ↔ p 0 i₁ < p 0 i₂
  /-- The end after `P` sits on the window `i₁`, at its crossing with the window `0`. -/
  markPoint_rot_P : markPoint T comp par (Sum.inl (D.rot P)) = T.curve (x i₁) (p i₁ 0)
  /-- The end after `P` points to the crossing of the window `i₁` with the window `i₂`. -/
  out_rot_P : o.out (Sum.inl (D.rot P)) = true ↔ p i₁ 0 < p i₁ i₂
  /-- The end `Q` sits on the window `i₁`, at its crossing with the window `i₂`. -/
  markPoint_Q : markPoint T comp par (Sum.inl Q) = T.curve (x i₁) (p i₁ i₂)
  /-- The end `Q` points to the crossing of the window `i₁` with the window `0`. -/
  out_Q : o.out (Sum.inl Q) = true ↔ p i₁ i₂ < p i₁ 0
  /-- The end after `Q` sits on the window `i₂`, at its crossing with the window `i₁`. -/
  markPoint_rot_Q : markPoint T comp par (Sum.inl (D.rot Q)) = T.curve (x i₂) (p i₂ i₁)
  /-- The end after `Q` points to the crossing of the window `i₂` with the window `0`. -/
  out_rot_Q : o.out (Sum.inl (D.rot Q)) = true ↔ p i₂ i₁ < p i₂ 0
  /-- The end `S` sits on the window `i₂`, at its crossing with the window `0`. -/
  markPoint_S : markPoint T comp par (Sum.inl S) = T.curve (x i₂) (p i₂ 0)
  /-- The end `S` points to the crossing of the window `i₂` with the window `i₁`. -/
  out_S : o.out (Sum.inl S) = true ↔ p i₂ 0 < p i₂ i₁
  /-- The end after `S` sits on the window `0`, at its crossing with the window `i₂`. -/
  markPoint_rot_S : markPoint T comp par (Sum.inl (D.rot S)) = T.curve (x 0) (p 0 i₂)
  /-- The end after `S` points to the crossing of the window `0` with the window `i₁`. -/
  out_rot_S : o.out (Sum.inl (D.rot S)) = true ↔ p 0 i₂ < p 0 i₁

/-- Three products `A`, `B`, `C` of real numbers with `0 < A * B` and `0 < A * C` are all
positive or all negative. -/
theorem turn_sign_cases {A B C : ℝ} (h0 : 0 < A * B) (h1 : 0 < A * C) :
    (0 < A ∧ 0 < B ∧ 0 < C) ∨ (A < 0 ∧ B < 0 ∧ C < 0) := by
  rcases lt_trichotomy A 0 with hA | hA | hA
  · exact Or.inr ⟨hA, neg_of_mul_pos_right h0 hA.le, neg_of_mul_pos_right h1 hA.le⟩
  · rw [hA, zero_mul] at h0
    exact absurd h0 (lt_irrefl _)
  · exact Or.inl ⟨hA, pos_of_mul_pos_right h0 hA.le, pos_of_mul_pos_right h1 hA.le⟩

namespace IsTriangleChange

/-! ### The crossings of the three windows -/

/-- The parameters of a window are parameters of its component. -/
theorem window_subset_familyDomain (h : IsTriangleChange T T' x lo hi p p') (i : Fin 3) :
    Icc (lo i) (hi i) ⊆ familyDomain (x i) :=
  h.base.Icc_subset_familyDomain i

/-- The parameter of a crossing of two windows is a parameter of the component. -/
theorem mem_familyDomain (h : IsTriangleChange T T' x lo hi p p') {i j : Fin 3} (hij : i ≠ j) :
    p i j ∈ familyDomain (x i) :=
  h.window_subset_familyDomain i (Ioo_subset_Icc_self (h.mem i j hij))

/-- The point of a window at its crossing with another window is a point of the tangle. -/
theorem curve_mem_carrier (h : IsTriangleChange T T' x lo hi p p') {i j : Fin 3} (hij : i ≠ j) :
    T.curve (x i) (p i j) ∈ T.carrier :=
  T.curve_mem_carrier_of_mem_familyDomain (h.mem_familyDomain hij)

/-- The points of two windows at their crossing are different. -/
theorem curve_ne (h : IsTriangleChange T T' x lo hi p p') {i j : Fin 3} (hij : i ≠ j) :
    T.curve (x i) (p i j) ≠ T.curve (x j) (p j i) := by
  intro heq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 := h.front i j hlt
    rw [heq] at h1
    exact lt_irrefl _ h1
  · have h1 := h.front j i hgt
    rw [heq] at h1
    exact lt_irrefl _ h1

/-- The point of a window at its crossing with another window lies over a crossing of the
diagram. -/
theorem proj_curve_mem_crossings (h : IsTriangleChange T T' x lo hi p p') {i j : Fin 3}
    (hij : i ≠ j) : proj (T.curve (x i) (p i j)) ∈ T.crossings :=
  ⟨_, h.curve_mem_carrier hij, _, h.curve_mem_carrier hij.symm, h.curve_ne hij, rfl,
    (h.proj_eq i j hij).symm⟩

/-- **A window meets the diagram only at its two crossings with the other windows.**  A point of
a window of the first tangle that lies over a crossing is the crossing of the window with one of
the other two windows. -/
theorem eq_of_proj_mem_crossings (h : IsTriangleChange T T' x lo hi p p') {i : Fin 3} {t : ℝ}
    (ht : t ∈ Icc (lo i) (hi i)) (hc : proj (T.curve (x i) t) ∈ T.crossings) :
    ∃ j, i ≠ j ∧ t = p i j := by
  obtain ⟨j, σ, hσ, hne, hproj⟩ := h.base.exists_of_proj_mem_crossings ht hc
  by_cases hji : j = i
  · subst hji
    exact absurd (congrArg (T.curve (x j)) (h.injOn j (Ioo_subset_Icc_self hσ) ht hproj)) hne
  · exact ⟨j, fun h' => hji h'.symm,
      (h.unique i j (fun h' => hji h'.symm) t ht σ (Ioo_subset_Icc_self hσ) hproj.symm).1⟩

/-- The two crossings of a window with the other two windows are at different parameters. -/
theorem param_ne (h : IsTriangleChange T T' x lo hi p p') {i j m : Fin 3} (hij : i ≠ j)
    (him : i ≠ m) (hjm : j ≠ m) : p i j ≠ p i m := by
  intro heq
  have h1 := h.proj_eq i j hij
  have h2 := h.proj_eq i m him
  rw [← heq] at h2
  rcases h.base.generic.2.2 _ (h.curve_mem_carrier hij.symm) _ (h.curve_mem_carrier hij) _
    (h.curve_mem_carrier him.symm) h1.symm h2 with e | e | e
  · exact h.curve_ne hij e.symm
  · rw [heq] at e
    exact h.curve_ne him e
  · obtain ⟨hx, hs⟩ := T.curve_eq_imp (h.mem_familyDomain hij.symm) (h.mem_familyDomain him.symm) e
    exact h.base.disjoint j m hjm hx (p j i) (Ioo_subset_Icc_self (h.mem j i hij.symm)) (p m i)
      (Ioo_subset_Icc_self (h.mem m i him.symm)) hs

/-! ### The ends of the code at the crossings of the windows -/

/-- At the crossing of two windows the code has an end on the first window, directed either
way. -/
theorem exists_corner (h : IsTriangleChange T T' x lo hi p p') (hm : D.IsMarking o T comp par)
    {i j : Fin 3} (hij : i ≠ j) (s : Bool) :
    ∃ d : D.Crossing × ZMod 4, markPoint T comp par (Sum.inl d) = T.curve (x i) (p i j) ∧
      o.out (Sum.inl d) = s :=
  hm.exists_markPoint_eq h.base.generic (h.curve_mem_carrier hij) (h.proj_curve_mem_crossings hij) s

/-- **The sides of the triangle are arcs of the code.**  The end of a window at one of its two
crossings that points to the other, and the end at the other crossing that points back, are
joined by an arc of the code. -/
theorem edge_eq_of_corners (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
    {d e : D.Crossing × ZMod 4}
    (hd : markPoint T comp par (Sum.inl d) = T.curve (x i) (p i j))
    (hod : o.out (Sum.inl d) = true ↔ p i j < p i m)
    (he : markPoint T comp par (Sum.inl e) = T.curve (x i) (p i m))
    (hoe : o.out (Sum.inl e) = true ↔ p i m < p i j) : D.edge (Sum.inl d) = Sum.inl e := by
  have hthird : ∀ i j m n : Fin 3, i ≠ j → i ≠ m → j ≠ m → i ≠ n → n = j ∨ n = m := by decide
  -- the case in which the window runs from the first end to the second
  have key : ∀ {j m : Fin 3}, i ≠ j → i ≠ m → j ≠ m → ∀ {d e : D.Crossing × ZMod 4},
      markPoint T comp par (Sum.inl d) = T.curve (x i) (p i j) → o.out (Sum.inl d) = true →
      markPoint T comp par (Sum.inl e) = T.curve (x i) (p i m) → o.out (Sum.inl e) = false →
      p i j < p i m → D.edge (Sum.inl d) = Sum.inl e := by
    intro j m hij him hjm d e hd hod he hoe hlt
    have hδ : 0 < p i m - p i j := sub_pos.2 hlt
    refine hm.edge_eq_of_curve (h.mem_familyDomain hij) hd hod hoe hδ ?_ ?_ ?_
    · rw [he, add_sub_cancel]
    · intro i' hi'
      have h1 := h.mem_familyDomain him
      rw [hi'] at h1
      have h2 : p i m ≤ 1 := h1.2
      linarith
    · intro θ hθ hc
      have hmem : p i j + θ ∈ Icc (lo i) (hi i) :=
        ⟨by linarith [(h.mem i j hij).1, hθ.1], by linarith [(h.mem i m him).2, hθ.2]⟩
      obtain ⟨n, hin, hn⟩ := h.eq_of_proj_mem_crossings hmem hc
      rcases hthird i j m n hij him hjm hin with rfl | rfl
      · linarith [hθ.1]
      · linarith [hθ.2]
  rcases lt_or_gt_of_ne (h.param_ne hij him hjm) with hlt | hgt
  · exact key hij him hjm hd (hod.2 hlt) he
      (Bool.eq_false_iff.2 fun h' => lt_asymm hlt (hoe.1 h')) hlt
  · have h1 := key him hij hjm.symm he (hoe.2 hgt) hd
      (Bool.eq_false_iff.2 fun h' => lt_asymm hgt (hod.1 h')) hgt
    rw [← h1, D.edge_edge]

/-- **Turning at a corner.**  At the crossing of two windows take on each the end that points to
its crossing with the third window.  If the product of the two differences of parameters and of
the determinant of the two velocities is positive, the end on the second window is the next end
counterclockwise after the end on the first. -/
theorem eq_rot_of_corners (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
    {d e : D.Crossing × ZMod 4}
    (hd : markPoint T comp par (Sum.inl d) = T.curve (x i) (p i j))
    (hod : o.out (Sum.inl d) = true ↔ p i j < p i m)
    (he : markPoint T comp par (Sum.inl e) = T.curve (x j) (p j i))
    (hoe : o.out (Sum.inl e) = true ↔ p j i < p j m)
    (hpos : 0 < (p i m - p i j) * (p j m - p j i) *
      det2 (proj (deriv (T.curve (x i)) (p i j))) (proj (deriv (T.curve (x j)) (p j i)))) :
    e = D.rot d := by
  refine hm.eq_rot_of_det2_pos h.base.generic ?_ ?_ ?_
  · rw [hd, he]
    exact h.proj_eq i j hij
  · rw [hd, he]
    exact h.curve_ne hij
  · rw [hm.markDir_eq_of_markPoint_eq_curve (h.mem_familyDomain hij) hd,
      hm.markDir_eq_of_markPoint_eq_curve (h.mem_familyDomain hij.symm) he]
    rcases lt_or_gt_of_ne (h.param_ne hij him hjm) with ha | ha <;>
      rcases lt_or_gt_of_ne (h.param_ne hij.symm hjm him) with hb | hb
    · rw [if_pos (hod.2 ha), if_pos (hoe.2 hb)]
      by_contra hD
      have hD' := not_lt.1 hD
      nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hb)]
    · rw [if_pos (hod.2 ha), if_neg fun h' => lt_asymm hb (hoe.1 h'), det2_neg_right]
      by_contra hD
      have hD' := not_lt.1 hD
      nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hb)]
    · rw [if_neg fun h' => lt_asymm ha (hod.1 h'), if_pos (hoe.2 hb), det2_neg_left]
      by_contra hD
      have hD' := not_lt.1 hD
      nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hb)]
    · rw [if_neg fun h' => lt_asymm ha (hod.1 h'), if_neg fun h' => lt_asymm hb (hoe.1 h'),
        det2_neg_left, det2_neg_right, neg_neg]
      by_contra hD
      have hD' := not_lt.1 hD
      nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hb)]

/-- The ends of one window at its two crossings belong to different crossings of the code. -/
theorem fst_ne_of_corners (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
    {d e : D.Crossing × ZMod 4}
    (hd : markPoint T comp par (Sum.inl d) = T.curve (x i) (p i j))
    (he : markPoint T comp par (Sum.inl e) = T.curve (x i) (p i m)) : d.1 ≠ e.1 := by
  intro hde
  have h1 : proj (markPoint T comp par (Sum.inl d)) = proj (markPoint T comp par (Sum.inl e)) := by
    rw [hm.proj_markPoint_eq d, hm.proj_markPoint_eq e, hde]
  rw [hd, he] at h1
  exact h.param_ne hij him hjm (h.injOn i (Ioo_subset_Icc_self (h.mem i j hij))
    (Ioo_subset_Icc_self (h.mem i m him)) h1)

/-- An end of a window at its crossing with another window lies on the strand in front exactly
when the window comes before the other. -/
theorem isOver_corner_iff (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) {i j : Fin 3} (hij : i ≠ j) {d : D.Crossing × ZMod 4}
    (hd : markPoint T comp par (Sum.inl d) = T.curve (x i) (p i j)) :
    D.isOver d = true ↔ i < j := by
  have hrot : markPoint T comp par (Sum.inl (D.rot d)) = T.curve (x j) (p j i) :=
    hm.markPoint_rot_eq_of_proj_eq h.base.generic (h.curve_mem_carrier hij.symm)
      (by rw [hd]; exact (h.curve_ne hij).symm) (by rw [hd]; exact (h.proj_eq i j hij).symm)
  rw [hm.isOver_iff_lt, hd, hrot]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨fun _ => hlt, fun _ => h.front i j hlt⟩
  · exact ⟨fun h' => absurd h' (lt_asymm (h.front j i hgt)), fun h' => absurd h' (lt_asymm hgt)⟩

/-! ### The triangle -/

/-- The corners of the triangle, for a cyclic order `0`, `i₁`, `i₂` of the windows in which
every corner turns to the left. -/
theorem exists_isTriangleCorners_of_turn (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) {i₁ i₂ : Fin 3} (h01 : (0 : Fin 3) ≠ i₁)
    (h02 : (0 : Fin 3) ≠ i₂) (h12 : i₁ ≠ i₂)
    (t₁ : 0 < (p 0 i₂ - p 0 i₁) * (p i₁ i₂ - p i₁ 0) *
      det2 (proj (deriv (T.curve (x 0)) (p 0 i₁))) (proj (deriv (T.curve (x i₁)) (p i₁ 0))))
    (t₂ : 0 < (p i₁ 0 - p i₁ i₂) * (p i₂ 0 - p i₂ i₁) *
      det2 (proj (deriv (T.curve (x i₁)) (p i₁ i₂))) (proj (deriv (T.curve (x i₂)) (p i₂ i₁))))
    (t₃ : 0 < (p i₂ i₁ - p i₂ 0) * (p 0 i₁ - p 0 i₂) *
      det2 (proj (deriv (T.curve (x i₂)) (p i₂ 0))) (proj (deriv (T.curve (x 0)) (p 0 i₂)))) :
    ∃ P Q S : D.Crossing × ZMod 4, IsTriangleCorners D o T comp par x p i₁ i₂ P Q S := by
  classical
  obtain ⟨P, hP, hoP⟩ := h.exists_corner hm h01 (decide (p 0 i₁ < p 0 i₂))
  obtain ⟨P', hP', hoP'⟩ := h.exists_corner hm h01.symm (decide (p i₁ 0 < p i₁ i₂))
  obtain ⟨Q, hQ, hoQ⟩ := h.exists_corner hm h12 (decide (p i₁ i₂ < p i₁ 0))
  obtain ⟨Q', hQ', hoQ'⟩ := h.exists_corner hm h12.symm (decide (p i₂ i₁ < p i₂ 0))
  obtain ⟨S, hS, hoS⟩ := h.exists_corner hm h02.symm (decide (p i₂ 0 < p i₂ i₁))
  obtain ⟨S', hS', hoS'⟩ := h.exists_corner hm h02 (decide (p 0 i₂ < p 0 i₁))
  have oP : o.out (Sum.inl P) = true ↔ p 0 i₁ < p 0 i₂ := by rw [hoP, decide_eq_true_iff]
  have oP' : o.out (Sum.inl P') = true ↔ p i₁ 0 < p i₁ i₂ := by rw [hoP', decide_eq_true_iff]
  have oQ : o.out (Sum.inl Q) = true ↔ p i₁ i₂ < p i₁ 0 := by rw [hoQ, decide_eq_true_iff]
  have oQ' : o.out (Sum.inl Q') = true ↔ p i₂ i₁ < p i₂ 0 := by rw [hoQ', decide_eq_true_iff]
  have oS : o.out (Sum.inl S) = true ↔ p i₂ 0 < p i₂ i₁ := by rw [hoS, decide_eq_true_iff]
  have oS' : o.out (Sum.inl S') = true ↔ p 0 i₂ < p 0 i₁ := by rw [hoS', decide_eq_true_iff]
  have eP : P' = D.rot P := h.eq_rot_of_corners hm h01 h02 h12 hP oP hP' oP' t₁
  have eQ : Q' = D.rot Q := h.eq_rot_of_corners hm h12 h01.symm h02.symm hQ oQ hQ' oQ' t₂
  have eS : S' = D.rot S := h.eq_rot_of_corners hm h02.symm h12.symm h01 hS oS hS' oS' t₃
  subst eP eQ eS
  refine ⟨P, Q, S,
    { fst_ne_PQ := ?_
      fst_ne_QS := ?_
      fst_ne_PS := ?_
      edge_rot_P := h.edge_eq_of_corners hm h01.symm h12 h02 hP' oP' hQ oQ
      edge_rot_Q := h.edge_eq_of_corners hm h12.symm h02.symm h01.symm hQ' oQ' hS oS
      edge_rot_S := h.edge_eq_of_corners hm h02 h01 h12.symm hS' oS' hP oP
      isOver_P := (h.isOver_corner_iff hm h01 hP).2 (Fin.pos_of_ne_zero h01.symm)
      isOver_S := Bool.eq_false_iff.2 fun h' =>
        absurd ((h.isOver_corner_iff hm h02.symm hS).1 h') (Fin.not_lt_zero i₂)
      markPoint_P := hP
      out_P := oP
      markPoint_rot_P := hP'
      out_rot_P := oP'
      markPoint_Q := hQ
      out_Q := oQ
      markPoint_rot_Q := hQ'
      out_rot_Q := oQ'
      markPoint_S := hS
      out_S := oS
      markPoint_rot_S := hS'
      out_rot_S := oS' }⟩
  · exact fun hPQ => h.fst_ne_of_corners hm h01.symm h12 h02 hP' hQ hPQ
  · exact fun hQS => h.fst_ne_of_corners hm h12.symm h02.symm h01.symm hQ' hS hQS
  · exact fun hPS => h.fst_ne_of_corners hm h02 h01 h12.symm hS' hP hPS.symm

/-- **The triangle of a triangle change in a code of the first tangle.**  A code placed on the
first tangle of a triangle change has three ends `P`, `Q`, `S` at the three crossings of the
windows that are the corners of the triangle: the arc leaving at the end after `P` ends at `Q`,
the arc leaving at the end after `Q` ends at `S`, the arc leaving at the end after `S` ends at
`P`, and the strand along the side that ends at `P` is the window `0`, in front of the other
two.  The windows are met in the order `0, 1, 2` or `0, 2, 1`. -/
theorem exists_isTriangleCorners (h : IsTriangleChange T T' x lo hi p p')
    (hm : D.IsMarking o T comp par) :
    ∃ (i₁ i₂ : Fin 3) (P Q S : D.Crossing × ZMod 4), (i₁ = 1 ∧ i₂ = 2 ∨ i₁ = 2 ∧ i₂ = 1) ∧
      IsTriangleCorners D o T comp par x p i₁ i₂ P Q S := by
  have e02 : det2 (proj (deriv (T.curve (x 2)) (p 2 0))) (proj (deriv (T.curve (x 0)) (p 0 2))) =
      -det2 (proj (deriv (T.curve (x 0)) (p 0 2))) (proj (deriv (T.curve (x 2)) (p 2 0))) :=
    det2_antisymm _ _
  have e12 : det2 (proj (deriv (T.curve (x 2)) (p 2 1))) (proj (deriv (T.curve (x 1)) (p 1 2))) =
      -det2 (proj (deriv (T.curve (x 1)) (p 1 2))) (proj (deriv (T.curve (x 2)) (p 2 1))) :=
    det2_antisymm _ _
  have e01 : det2 (proj (deriv (T.curve (x 1)) (p 1 0))) (proj (deriv (T.curve (x 0)) (p 0 1))) =
      -det2 (proj (deriv (T.curve (x 0)) (p 0 1))) (proj (deriv (T.curve (x 1)) (p 1 0))) :=
    det2_antisymm _ _
  rcases turn_sign_cases h.turn₀ h.turn₁ with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
  · -- the order `0, 1, 2`
    obtain ⟨P, Q, S, hc⟩ := h.exists_isTriangleCorners_of_turn hm (i₁ := 1) (i₂ := 2)
      (by decide) (by decide) (by decide) hA (by linarith) (by rw [e02]; linarith)
    exact ⟨1, 2, P, Q, S, Or.inl ⟨rfl, rfl⟩, hc⟩
  · -- the order `0, 2, 1`
    obtain ⟨P, Q, S, hc⟩ := h.exists_isTriangleCorners_of_turn hm (i₁ := 2) (i₂ := 1)
      (by decide) (by decide) (by decide) (by linarith) (by rw [e12]; linarith)
      (by rw [e01]; linarith)
    exact ⟨2, 1, P, Q, S, Or.inr ⟨rfl, rfl⟩, hc⟩

end IsTriangleChange

end TangleB
