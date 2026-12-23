/-
The products of the weights of a cup with those of other diagrams.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.Cap

/-!
# A cup in the oriented model

A diagram composed with a reflected cap on the inside has its curves at the last two inner points
joined. If they are one curve, the composite has a new closed curve, which counts
`r ^ 4 + r ^ (-4)` if it bounds a disc and `2` if it goes around the hole; if not, the turns of
the two curves and of the cup add up to the turn of the joined curve.

## Main results

* `AnnularTL.Oriented.op_mul_cup`: composing with a cup on the inside multiplies the matrices, up
  to the loop value for an erased circle.
-/

namespace AnnularTL.Oriented

open Winding (lift split)

variable {n s : ℕ}

/-- A boundary point of a diagram from `n + 2` points is one of the first `n`, or outer, or a
lift of one of the last two. -/
theorem boundary_cases (z : Boundary (n + 2) s) :
    (∃ x : Boundary n s, z = x.addTwo) ∨ (∃ q, z = Sum.inl (Point.penultimate q)) ∨
      ∃ q, z = Sum.inl (Point.ultimate q) := by
  rcases z with z | t
  · rcases z.addTwo_cases with ⟨y, rfl⟩ | h | h
    · exact Or.inl ⟨Sum.inl y, rfl⟩
    · exact Or.inr (Or.inl ⟨z.1, congrArg Sum.inl h⟩)
    · exact Or.inr (Or.inr ⟨z.1, congrArg Sum.inl h⟩)
  · exact Or.inl ⟨Sum.inr t, rfl⟩

/-- The last two points are none of the first. -/
theorem addTwo_ne (x : Boundary n s) (q : ℤ) :
    x.addTwo ≠ Sum.inl (Point.penultimate q) ∧ x.addTwo ≠ Sum.inl (Point.ultimate q) := by
  rcases x with ⟨a, i⟩ | x
  · have := i.isLt
    constructor <;> intro h <;>
      simp [Boundary.addTwo, Point.addTwo, Point.penultimate, Point.ultimate, Fin.ext_iff] at h <;>
      omega
  · exact ⟨nofun, nofun⟩

/-- Translating a lift of the last but one point. -/
theorem translate_penultimate (q c : ℤ) :
    Boundary.translate c (Sum.inl (Point.penultimate q) : Boundary (n + 2) s) =
      Sum.inl (Point.penultimate (q + c)) :=
  rfl

/-- Translating a lift of the last point. -/
theorem translate_ultimate (q c : ℤ) :
    Boundary.translate c (Sum.inl (Point.ultimate q) : Boundary (n + 2) s) =
      Sum.inl (Point.ultimate (q + c)) :=
  rfl

variable (E : Diagram (n + 2) s)

/-- The curves at the last two inner points are either one curve or two with their other ends
elsewhere. -/
theorem arc_last_cases :
    (∃ c, E.arc (Sum.inl (Point.penultimate 0)) = Sum.inl (Point.ultimate c)) ∨
      ∃ x₁ x₂ : Boundary n s, E.arc (Sum.inl (Point.penultimate 0)) = x₁.addTwo ∧
        E.arc (Sum.inl (Point.ultimate 0)) = x₂.addTwo := by
  rcases boundary_cases (E.arc (Sum.inl (Point.penultimate 0))) with ⟨x₁, h₁⟩ | ⟨q, hq⟩ | ⟨c, hc⟩
  · rcases boundary_cases (E.arc (Sum.inl (Point.ultimate 0))) with ⟨x₂, h₂⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inr ⟨x₁, x₂, h₁, h₂⟩
    · have h := congrArg E.arc (congrArg (Boundary.translate (-q)) hq.symm)
      rw [translate_penultimate, E.arc_translate, E.arc_arc, add_neg_cancel, h₁,
        translate_ultimate] at h
      exact absurd h (addTwo_ne x₁ _).2
    · exfalso
      have h := congrArg E.arc hq
      rw [E.arc_arc, show (Sum.inl (Point.ultimate q) : Boundary (n + 2) s) =
        Boundary.translate q (Sum.inl (Point.ultimate 0)) by rw [translate_ultimate, zero_add],
        E.arc_translate, hq, translate_ultimate] at h
      have hqq : q = 0 := by
        have := congrArg Prod.fst (Sum.inl_injective h)
        simp only [Point.ultimate] at this
        omega
      subst hqq
      exact E.arc_ne _ hq
  · exfalso
    have h := congrArg E.arc hq
    rw [E.arc_arc, show (Sum.inl (Point.penultimate q) : Boundary (n + 2) s) =
      Boundary.translate q (Sum.inl (Point.penultimate 0)) by rw [translate_penultimate, zero_add],
      E.arc_translate, hq, translate_penultimate] at h
    have hqq : q = 0 := by
      have := congrArg Prod.fst (Sum.inl_injective h)
      simp only [Point.penultimate] at this
      omega
    subst hqq
    exact E.arc_ne _ hq
  · exact Or.inl ⟨c, hc⟩

/-- Where a walk through the gluing of a diagram and a cup arrives along a curve of the diagram
that ends at `z`. -/
def arriveAt : Boundary (n + 2) s → Boundary n s ⊕ Gluing.State (n + 2)
  | Sum.inl v => Sum.inr (v, false)
  | Sum.inr t => Sum.inl (Sum.inr t)

/-- A step along the diagram. -/
theorem step_true_cup (u : Point (n + 2)) :
    Gluing.step E (Diagram.lastCap n).adjoint (u, true) = arriveAt (E.arc (Sum.inl u)) := by
  rcases h : E.arc (Sum.inl u) with v | t <;> simp [Gluing.step, arriveAt, h]

/-- The first curve of a walk from a boundary point is that of the diagram there. -/
theorem exists_walk_start (x : Boundary n s) :
    ∃ k, Gluing.walk E (Diagram.lastCap n).adjoint k
      (Gluing.start E (Diagram.lastCap n).adjoint x) = arriveAt (E.arc x.addTwo) := by
  rcases x with a | t
  · refine ⟨1, ?_⟩
    have hs : Gluing.start E (Diagram.lastCap n).adjoint (Sum.inl a) =
        Sum.inr (a.addTwo, true) := rfl
    rw [hs, Gluing.walk_succ', step_true_cup, Gluing.walk_zero]
    rfl
  · refine ⟨0, ?_⟩
    rcases h : E.arc (Sum.inr t) with v | t' <;>
      simp [Gluing.start, Gluing.walk_zero, arriveAt, Boundary.addTwo, h]

/-- An arrival at one of the first points leaves. -/
theorem walk_arriveAt_addTwo (y : Boundary n s) :
    Gluing.walk E (Diagram.lastCap n).adjoint 1 (arriveAt y.addTwo) = Sum.inl y := by
  rcases y with ⟨q, i⟩ | t
  · simp [arriveAt, Boundary.addTwo, Point.addTwo, Gluing.walk_succ', Gluing.step,
      Diagram.adjoint, Diagram.lastCap, Gluing.walk_zero]
  · simp [arriveAt, Boundary.addTwo, Gluing.walk_inl]

/-- An arrival at one of the last two points goes on along the curve at the other. -/
theorem walk_arriveAt_last (q : ℤ) :
    Gluing.walk E (Diagram.lastCap n).adjoint 2 (arriveAt (Sum.inl (Point.penultimate q))) =
        arriveAt (E.arc (Sum.inl (Point.ultimate q))) ∧
      Gluing.walk E (Diagram.lastCap n).adjoint 2 (arriveAt (Sum.inl (Point.ultimate q))) =
        arriveAt (E.arc (Sum.inl (Point.penultimate q))) := by
  constructor
  · have : Gluing.step E (Diagram.lastCap n).adjoint (Point.penultimate q, false) =
        Sum.inr (Point.ultimate q, true) := by
      simp [Gluing.step, Diagram.adjoint, Diagram.lastCap, Point.penultimate]
    rw [arriveAt, Gluing.walk_succ', this, Gluing.walk_succ', step_true_cup, Gluing.walk_zero]
  · have : Gluing.step E (Diagram.lastCap n).adjoint (Point.ultimate q, false) =
        Sum.inr (Point.penultimate q, true) := by
      simp [Gluing.step, Diagram.adjoint, Diagram.lastCap, Point.ultimate]
    rw [arriveAt, Gluing.walk_succ', this, Gluing.walk_succ', step_true_cup, Gluing.walk_zero]

/-- A curve of the diagram between two of the first points is one of the composite. -/
theorem comp_cup_arc {x y : Boundary n s} (h : E.arc x.addTwo = y.addTwo) :
    (E.comp (Diagram.lastCap n).adjoint).arc x = y := by
  obtain ⟨k, hk⟩ := exists_walk_start E x
  refine (Gluing.eq_arc_of_walk (k := 1 + k) ?_).symm
  rw [Gluing.walk_add, hk, h, walk_arriveAt_addTwo]

/-- The curves at the last two points are joined. -/
theorem comp_cup_arc_penultimate {x y : Boundary n s} {q : ℤ}
    (h : E.arc x.addTwo = Sum.inl (Point.penultimate q))
    (h' : E.arc (Sum.inl (Point.ultimate q)) = y.addTwo) :
    (E.comp (Diagram.lastCap n).adjoint).arc x = y := by
  obtain ⟨k, hk⟩ := exists_walk_start E x
  refine (Gluing.eq_arc_of_walk (k := 1 + (2 + k)) ?_).symm
  rw [Gluing.walk_add, Gluing.walk_add, hk, h, (walk_arriveAt_last E q).1, h',
    walk_arriveAt_addTwo]

/-- If the curves at the last two points end elsewhere, the composite has no new closed curve. -/
theorem circles_comp_cup_of_two {x₁ x₂ : Boundary n s}
    (h₁ : E.arc (Sum.inl (Point.penultimate 0)) = x₁.addTwo)
    (h₂ : E.arc (Sum.inl (Point.ultimate 0)) = x₂.addTwo) :
    E.circles (Diagram.lastCap n).adjoint = 0 ∧
      (E.comp (Diagram.lastCap n).adjoint).loops = E.loops := by
  have key : ∀ z,
      (Gluing.walk E (Diagram.lastCap n).adjoint (2 * (n + 2)) (arriveAt z)).isLeft := by
    intro z
    rcases boundary_cases z with ⟨y, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [Winding.walk_eq_of_inl _ _ (walk_arriveAt_addTwo E y)]
      rfl
    · have := E.arc_translate q (Sum.inl (Point.ultimate 0))
      rw [translate_ultimate, zero_add, h₂, Boundary.translate_addTwo] at this
      rw [Winding.walk_eq_of_inl _ _ (k := 1 + 2) (b := Boundary.translate q x₂) (by
        rw [Gluing.walk_add, (walk_arriveAt_last E q).1, this, walk_arriveAt_addTwo])]
      rfl
    · have := E.arc_translate q (Sum.inl (Point.penultimate 0))
      rw [translate_penultimate, zero_add, h₁, Boundary.translate_addTwo] at this
      rw [Winding.walk_eq_of_inl _ _ (k := 1 + 2) (b := Boundary.translate q x₁) (by
        rw [Gluing.walk_add, (walk_arriveAt_last E q).2, this, walk_arriveAt_addTwo])]
      rfl
  have h := Gluing.circles_eq_zero_of_isLeft E (Diagram.lastCap n).adjoint fun v => by
    rcases v with ⟨u, _ | _⟩
    · exact key (Sum.inl u)
    · have hk := key (E.arc (Sum.inl u))
      rw [← step_true_cup] at hk
      have e : Gluing.walk E (Diagram.lastCap n).adjoint (2 * (n + 2) + 1) (Sum.inr (u, true)) =
          Gluing.walk E (Diagram.lastCap n).adjoint (2 * (n + 2))
            (Gluing.step E (Diagram.lastCap n).adjoint (u, true)) := Gluing.walk_succ' _ _ _ _
      obtain ⟨b, hb⟩ := Sum.isLeft_iff.1 hk
      rw [Winding.walk_eq_of_inl _ _ (e.trans hb)]
      rfl
  refine ⟨h.1, ?_⟩
  show 0 + E.loops + Gluing.essentialCircles E (Diagram.lastCap n).adjoint = E.loops
  rw [h.2, zero_add, add_zero]

/-- If the curve at the last but one point ends at a lift of the last, the composite has a new
closed curve, which bounds a disc exactly when the lift is that of the same period. -/
theorem circles_comp_cup_of_one {c : ℤ}
    (hc : E.arc (Sum.inl (Point.penultimate 0)) = Sum.inl (Point.ultimate c)) :
    E.circles (Diagram.lastCap n).adjoint = (if c = 0 then 1 else 0) ∧
      (E.comp (Diagram.lastCap n).adjoint).loops = (if c = 0 then 0 else 1) + E.loops := by
  have hpen : ∀ q, E.arc (Sum.inl (Point.penultimate q)) = Sum.inl (Point.ultimate (c + q)) := by
    intro q
    have := E.arc_translate q (Sum.inl (Point.penultimate 0))
    rwa [hc, translate_penultimate, translate_ultimate, zero_add] at this
  have hult : ∀ q, E.arc (Sum.inl (Point.ultimate q)) = Sum.inl (Point.penultimate (q - c)) := by
    intro q
    rw [show q = c + (q - c) by ring, ← hpen, E.arc_arc]
    simp
  let P : ℤ → Boundary n s ⊕ Gluing.State (n + 2) := fun q => Sum.inr (Point.penultimate q, true)
  have h2 : ∀ q, Gluing.walk E (Diagram.lastCap n).adjoint 2 (P q) = P (c + q) := by
    intro q
    show Gluing.walk E _ (1 + 1) _ = _
    rw [Gluing.walk_succ', step_true_cup, hpen, arriveAt, Gluing.walk_succ', Gluing.walk_zero]
    simp [P, Gluing.step, Diagram.adjoint, Diagram.lastCap, Point.ultimate, Point.penultimate]
  have heven : ∀ j : ℕ, Gluing.walk E (Diagram.lastCap n).adjoint (2 * j) (P 0) = P (c * j) := by
    intro j
    induction j with
    | zero => simp [Gluing.walk_zero]
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 + 2 * j by ring, Gluing.walk_add, ih, h2]
      push_cast
      ring_nf
  have hodd : ∀ j : ℕ, Gluing.walk E (Diagram.lastCap n).adjoint (2 * j + 1) (P 0) =
      Sum.inr (Point.ultimate (c + c * j), false) := by
    intro j
    rw [Gluing.walk_succ, heven]
    simp [P, Gluing.step, hpen]
  let i₀ : Fin (n + 2) := penIndex n
  have hclosed : Gluing.IsClosedAt E (Diagram.lastCap n).adjoint i₀ := by
    show (Gluing.walk E _ (2 * (n + 2)) (P 0)).isRight
    rw [heven]
    rfl
  have hfirst : Gluing.IsFirstAt E (Diagram.lastCap n).adjoint i₀ := by
    rintro ⟨k, hk⟩
    show Sum.elim (fun _ => True) (fun v => i₀ ≤ v.1.2) (Gluing.walk E _ k (P 0))
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · rw [heven]
      exact le_refl _
    · rw [hodd]
      exact Nat.le_succ n
  have hret : Gluing.ReturnsAt E (Diagram.lastCap n).adjoint i₀ ↔ c = 0 := by
    constructor
    · rintro ⟨⟨k, hk⟩, h⟩
      change Gluing.walk E _ (k + 1) (P 0) = P 0 at h
      obtain ⟨j, hj | hj⟩ : ∃ j, k + 1 = 2 * j ∨ k + 1 = 2 * j + 1 := ⟨(k + 1) / 2, by omega⟩
      · rw [hj, heven] at h
        simp only [P, Sum.inr.injEq, Prod.ext_iff, Point.penultimate, and_true] at h
        rcases mul_eq_zero.1 h with h | h
        · exact h
        · omega
      · rw [hj, hodd] at h
        simp [P] at h
    · rintro rfl
      exact ⟨⟨1, by omega⟩, (h2 0).trans (by rw [zero_add]; rfl)⟩
  have honly : ∀ i, Gluing.IsClosedAt E (Diagram.lastCap n).adjoint i →
      Gluing.IsFirstAt E (Diagram.lastCap n).adjoint i → i = i₀ := by
    intro i hi hf
    by_contra hne
    rcases (show i.val < n ∨ i.val = n ∨ i.val = n + 1 by omega) with h | h | h
    · obtain ⟨y, hy⟩ : ∃ y : Boundary n s, E.arc (Sum.inl (0, i)) = y.addTwo := by
        have hi' : (Sum.inl (0, i) : Boundary (n + 2) s) =
            Boundary.addTwo (Sum.inl (0, ⟨i.val, h⟩) : Boundary n s) := rfl
        rcases boundary_cases (E.arc (Sum.inl (0, i))) with he | ⟨q, hq⟩ | ⟨q, hq⟩
        · exact he
        · have := congrArg E.arc hq
          rw [E.arc_arc, hpen, hi'] at this
          exact absurd this (addTwo_ne _ _).2
        · have := congrArg E.arc hq
          rw [E.arc_arc, hult, hi'] at this
          exact absurd this (addTwo_ne _ _).1
      have hw : Gluing.walk E (Diagram.lastCap n).adjoint (1 + 1) (Sum.inr ((0, i), true)) =
          Sum.inl y := by
        rw [Gluing.walk_succ', step_true_cup, hy, walk_arriveAt_addTwo]
      rw [Gluing.IsClosedAt, Winding.walk_eq_of_inl _ _ hw] at hi
      exact absurd hi nofun
    · exact hne (Fin.ext h)
    · have := hf ⟨1, by omega⟩
      rw [show i = ultIndex n from Fin.ext h] at this
      simp [Gluing.walk_succ', Gluing.walk_zero, Gluing.step,
        show E.arc (Sum.inl (0, ultIndex n)) = _ from hult 0, Point.penultimate,
        Fin.le_def] at this
  constructor
  · show Gluing.contractibleCircles E _ = _
    unfold Gluing.contractibleCircles
    split_ifs with h
    · refine Finset.card_eq_one.2 ⟨i₀, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hh => honly i hh.1 hh.2.2, fun e => e ▸ ⟨hclosed, hret.2 h, hfirst⟩⟩
    · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hh =>
        h (hret.1 (honly i hh.1 hh.2.2 ▸ hh.2.1)))
  · show 0 + E.loops + Gluing.essentialCircles E _ = _
    rw [zero_add, add_comm]
    congr 1
    unfold Gluing.essentialCircles
    split_ifs with h
    · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hh =>
        (honly i hh.1 hh.2.2 ▸ hh.2.1) (hret.2 h))
    · refine Finset.card_eq_one.2 ⟨i₀, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hh => honly i hh.1 hh.2.2, fun e => e ▸ ⟨hclosed, fun hr => h (hret.1 hr), hfirst⟩⟩

/-- The product with a cup sums over the two orientations of its curve. -/
theorem mul_cup_apply (r : ℝ) (hr : r ≠ 0) (g : Fin s → Bool) (f : Fin n → Bool) :
    (op r E * op r (Diagram.lastCap n).adjoint) g f =
      r ^ (2 : ℤ) * op r E g (pair f true) + r ^ (-2 : ℤ) * op r E g (pair f false) := by
  have hne : pair f true ≠ pair f false := fun h => by
    simpa [pair_penIndex] using congrFun h (penIndex n)
  rw [Matrix.mul_apply, Finset.sum_eq_add (pair f true) (pair f false) hne]
  · simp only [op_adjoint, Matrix.transpose_apply, op_lastCap_apply r hr, pair_castAdd, if_true,
      capWeight, pair_penIndex, pair_ultIndex]
    simp [mul_comm]
  · intro F _ hF
    rw [op_adjoint, Matrix.transpose_apply, op_lastCap_apply r hr]
    split_ifs with h
    · rw [capWeight, if_neg, mul_zero]
      intro hd
      rcases hv : F (penIndex n) with _ | _ <;>
        [exact hF.2 (by rw [eq_pair hd, ← h, hv]); exact hF.1 (by rw [eq_pair hd, ← h, hv])]
    · rw [mul_zero]
  · simp
  · simp

/-- The product with a cup, when one curve joins the last two inner points. -/
theorem op_mul_cup_of_one (r : ℝ) (hr : r ≠ 0) {c : ℤ}
    (hc : E.arc (Sum.inl (Point.penultimate 0)) = Sum.inl (Point.ultimate c)) :
    op r E * op r (Diagram.lastCap n).adjoint =
      loopValue r ^ E.circles (Diagram.lastCap n).adjoint •
        op r (E.comp (Diagram.lastCap n).adjoint) := by
  obtain ⟨hcirc, hloop⟩ := circles_comp_cup_of_one E hc
  set Z := E.comp (Diagram.lastCap n).adjoint
  have hpen : ∀ q, E.arc (Sum.inl (Point.penultimate q)) = Sum.inl (Point.ultimate (c + q)) := by
    intro q
    have := E.arc_translate q (Sum.inl (Point.penultimate 0))
    rwa [hc, translate_penultimate, translate_ultimate, zero_add] at this
  have hfree : ∀ x : Boundary n s, E.arc x.addTwo = (Z.arc x).addTwo := by
    intro x
    rcases boundary_cases (E.arc x.addTwo) with ⟨y, hy⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [hy, comp_cup_arc E hy]
    · have := congrArg E.arc hq
      rw [E.arc_arc, hpen] at this
      exact absurd this (addTwo_ne x _).2
    · have := congrArg E.arc hq
      rw [E.arc_arc, show q = c + (q - c) by ring, ← hpen, E.arc_arc] at this
      exact absurd this (addTwo_ne x _).1
  have hle : c ≤ 0 := by
    by_contra hlt
    refine E.noncrossing (Sum.inl (Point.penultimate 0)) (Sum.inl (Point.penultimate 1)) ?_ ?_ ?_
    all_goals simp only [hc, hpen, Boundary.Before]
    all_goals simp only [Point.pos_lt_pos_iff, Point.penultimate, Point.ultimate]
    all_goals omega
  ext g f
  rw [mul_cup_apply E r hr, Matrix.smul_apply, smul_eq_mul, hcirc]
  have hcons : ∀ v, Consistent E (pair f v) g ↔ Consistent Z f g := by
    intro v
    constructor
    · intro h i
      have := h.inward_arc (lift 0 i : Boundary n s).addTwo
      rwa [hfree, inward_addTwo, inward_addTwo, pair_castAdd] at this
    · intro h i
      rcases boundary_cases (lift 0 i : Boundary (n + 2) s) with ⟨y, hy⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
      · rw [hy, hfree, inward_addTwo, inward_addTwo, pair_castAdd]
        exact h.inward_arc y
      · rw [hq, hpen]
        show pair f v (ultIndex n) = !pair f v (penIndex n)
        rw [pair_ultIndex, pair_penIndex]
      · rw [hq, show E.arc (Sum.inl (Point.ultimate q)) = Sum.inl (Point.penultimate (q - c)) by
          rw [show q = c + (q - c) by ring, ← hpen, E.arc_arc, add_sub_cancel_left]]
        show pair f v (penIndex n) = !pair f v (ultIndex n)
        rw [pair_ultIndex, pair_penIndex, Bool.not_not]
  have hult : ∀ F, endTurn E F g (Sum.inl (Point.ultimate c)) =
      endTurn E F g (Sum.inl (Point.ultimate 0)) := fun F => by
    rw [← zero_add c, ← translate_ultimate, endTurn_translate]
  have hturn : ∀ v, turn E (pair f v) g = turn Z f g +
      (if c = 0 then (if v then (2 : ℤ) else -2) else (if v then -2 else 2)) := by
    intro v
    rw [turn_addTwo, Finset.sum_congr rfl fun i _ =>
      endTurn_addTwo (pair f v) g (hfree (lift 0 i)), pair_castAdd, ← hult]
    rcases hle.lt_or_eq with hneg | rfl
    · obtain ⟨e₁, e₂⟩ := endTurn_of_before (pair f v) g
        (show E.arc (Sum.inl (Point.ultimate c)) = Sum.inl (Point.penultimate 0) by
          rw [← hc, E.arc_arc]) rfl
        (show (Point.ultimate c).pos < (Point.penultimate (n := n) 0).pos by
          simp only [Point.pos_lt_pos_iff, Point.penultimate, Point.ultimate]
          omega)
      rw [e₁, e₂, if_neg hneg.ne,
        show inward (pair f v) g (Sum.inl (Point.ultimate c)) = !v from pair_ultIndex f v,
        show inward (pair f v) g (Sum.inl (Point.penultimate 0)) = v from pair_penIndex f v]
      cases v <;> simp [turn] <;> ring
    · obtain ⟨e₁, e₂⟩ := endTurn_of_before (pair f v) g hc rfl
        (show (Point.penultimate (n := n) 0).pos < (Point.ultimate 0).pos by
          simp [Point.pos, Point.penultimate, Point.ultimate])
      rw [e₁, e₂, if_pos rfl,
        show inward (pair f v) g (Sum.inl (Point.ultimate 0)) = !v from pair_ultIndex f v,
        show inward (pair f v) g (Sum.inl (Point.penultimate 0)) = v from pair_penIndex f v]
      cases v <;> simp [turn] <;> ring
  simp only [op, Matrix.of_apply, hcons, hturn, hloop]
  by_cases h : Consistent Z f g
  · simp only [h, if_true, Bool.false_eq_true, if_false, loopValue, zpow_add₀ hr]
    have h4 : r ^ (4 : ℤ) = r ^ (2 : ℤ) * r ^ (2 : ℤ) := by rw [← zpow_add₀ hr]; norm_num
    have h4' : r ^ (-4 : ℤ) = r ^ (-2 : ℤ) * r ^ (-2 : ℤ) := by rw [← zpow_add₀ hr]; norm_num
    have h0 : r ^ (2 : ℤ) * r ^ (-2 : ℤ) = 1 := by rw [← zpow_add₀ hr]; norm_num
    rw [h4, h4']
    split_ifs
    · simp only [pow_one, zero_add]
      ring
    · simp only [pow_zero, pow_add, pow_one, one_mul]
      linear_combination (2 * 2 ^ E.loops * r ^ turn Z f g) * h0
  · simp [h]

end AnnularTL.Oriented
