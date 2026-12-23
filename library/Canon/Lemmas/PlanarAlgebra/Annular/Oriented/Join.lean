/-
A cup joins two curves: the turns add up.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.Cup

/-!
# Joining two curves by a cup

## Main results

* `AnnularTL.Oriented.endTurn_join`: the turns of two curves at neighbouring points and of the
  cup between them add up to the turn of the joined curve.
* `AnnularTL.Oriented.op_mul_cup`: composing with a cup on the inside multiplies the matrices, up
  to the loop value for an erased circle.
-/

namespace AnnularTL.Oriented

open Winding (lift split)

variable {n p s : ℕ}

/-- A curve between the two circles does not turn. -/
theorem endTurn_of_side_ne {D : Diagram n p} (f : Fin n → Bool) (g : Fin p → Bool)
    {x y : Boundary n p} (hxy : D.arc x = y) (hs : y.isLeft ≠ x.isLeft) :
    endTurn D f g x = 0 ∧ endTurn D f g y = 0 := by
  have hyx : D.arc y = x := by rw [← hxy, D.arc_arc]
  exact ⟨by simp [endTurn, hxy, hs], by simp [endTurn, hyx, Ne.symm hs]⟩

variable (E : Diagram (n + 2) s) {x₁ x₂ : Boundary n s}

/-- The turns of two curves at the last two inner points and of the cup that joins them add up
to the turn of the joined curve. -/
theorem endTurn_join (h₁ : E.arc (Sum.inl (Point.penultimate 0)) = x₁.addTwo)
    (h₂ : E.arc (Sum.inl (Point.ultimate 0)) = x₂.addTwo) (Z : Diagram n s)
    (hZ : Z.arc x₁ = x₂) (f : Fin n → Bool) (g : Fin s → Bool)
    (hin : inward f g x₂ = !inward f g x₁) {v : Bool} (hv : v = !inward f g x₁) :
    endTurn E (pair f v) g x₁.addTwo + endTurn E (pair f v) g (Sum.inl (Point.penultimate 0)) +
        endTurn E (pair f v) g x₂.addTwo +
        endTurn E (pair f v) g (Sum.inl (Point.ultimate 0)) + (if v then 2 else -2) =
      endTurn Z f g x₁ + endTurn Z f g x₂ := by
  have hP : inward (pair f v) g (Sum.inl (Point.penultimate 0)) = v := pair_penIndex f v
  have hU : inward (pair f v) g (Sum.inl (Point.ultimate 0)) = !v := pair_ultIndex f v
  have hA : inward (pair f v) g x₁.addTwo = !v := by
    rw [inward_addTwo, pair_castAdd, hv, Bool.not_not]
  have hB : inward (pair f v) g x₂.addTwo = v := by
    rw [inward_addTwo, pair_castAdd, hin, hv]
  have hX : inward f g x₁ = !v := by rw [hv, Bool.not_not]
  have hY : inward f g x₂ = v := by rw [hin, hv]
  have h₁' := congrArg E.arc h₁
  have h₂' := congrArg E.arc h₂
  rw [E.arc_arc] at h₁' h₂'
  have hnc := E.noncrossing
  have hpen : (Point.penultimate (n := n) 0).pos = n := by simp [Point.penultimate, Point.pos]
  have hult : (Point.ultimate (n := n) 0).pos = n + 1 := by simp [Point.ultimate, Point.pos]
  have hne : x₁ ≠ x₂ := fun e => Z.arc_ne x₁ (hZ.trans e.symm)
  have hoff : ∀ a : Point n, a.addTwo.pos ≠ n ∧ a.addTwo.pos ≠ n + 1 := fun a =>
    ⟨fun e => (addTwo_ne (s := s) (Sum.inl a) 0).1
        (congrArg Sum.inl (Point.pos_injective (e.trans hpen.symm))),
      fun e => (addTwo_ne (s := s) (Sum.inl a) 0).2
        (congrArg Sum.inl (Point.pos_injective (e.trans hult.symm)))⟩
  have hmono : ∀ a b : Point n, a.addTwo.pos < b.addTwo.pos ↔ a.pos < b.pos := fun a b =>
    Boundary.before_addTwo (x := (Sum.inl a : Boundary n s)) (y := Sum.inl b)
  rcases x₁ with a | a <;> rcases x₂ with b | b
  · -- both curves return
    have hab : a.pos ≠ b.pos := fun e => hne (congrArg Sum.inl (Point.pos_injective e))
    have hAB : a.addTwo.pos ≠ b.addTwo.pos := fun e => by
      have := hmono a b
      have := hmono b a
      omega
    obtain ⟨hAP, hAU⟩ := hoff a
    obtain ⟨hBP, hBU⟩ := hoff b
    have n₁ : ¬ (a.addTwo.pos < b.addTwo.pos ∧ b.addTwo.pos < n) := fun hh => by
      refine hnc (Boundary.addTwo (Sum.inl a)) (Boundary.addTwo (Sum.inl b)) hh.1 ?_ ?_
      · rw [← h₁']
        show b.addTwo.pos < (Point.penultimate (n := n) 0).pos
        omega
      · rw [← h₁', ← h₂']
        show (Point.penultimate (n := n) 0).pos < (Point.ultimate 0).pos
        omega
    have n₂ : ¬ ((n : ℤ) + 1 < a.addTwo.pos ∧ a.addTwo.pos < b.addTwo.pos) := fun hh => by
      refine hnc (Sum.inl (Point.penultimate 0)) (Sum.inl (Point.ultimate 0)) ?_ ?_ ?_
      · show (Point.penultimate (n := n) 0).pos < (Point.ultimate 0).pos
        omega
      · rw [h₁]
        show (Point.ultimate (n := n) 0).pos < a.addTwo.pos
        omega
      · rw [h₁, h₂]
        exact hh.2
    have n₃ : ¬ (b.addTwo.pos < n ∧ (n : ℤ) + 1 < a.addTwo.pos) := fun hh => by
      refine hnc (Boundary.addTwo (Sum.inl b)) (Sum.inl (Point.penultimate 0)) ?_ ?_ ?_
      · show b.addTwo.pos < (Point.penultimate (n := n) 0).pos
        omega
      · rw [← h₂']
        show (Point.penultimate (n := n) 0).pos < (Point.ultimate 0).pos
        omega
      · rw [← h₂', h₁]
        show (Point.ultimate (n := n) 0).pos < a.addTwo.pos
        omega
    rcases (show (a.addTwo.pos < n ∧ b.addTwo.pos < n ∧ b.addTwo.pos < a.addTwo.pos) ∨
        ((n : ℤ) + 1 < a.addTwo.pos ∧ (n : ℤ) + 1 < b.addTwo.pos ∧
          b.addTwo.pos < a.addTwo.pos) ∨
        (a.addTwo.pos < n ∧ (n : ℤ) + 1 < b.addTwo.pos ∧ a.addTwo.pos < b.addTwo.pos) by omega)
      with ⟨ha, hb, hab'⟩ | ⟨ha, hb, hab'⟩ | ⟨ha, hb, hab'⟩
    · obtain ⟨e₁, e₂⟩ := endTurn_of_before (pair f v) g h₁'.symm rfl
        (show a.addTwo.pos < (Point.penultimate (n := n) 0).pos by omega)
      obtain ⟨e₃, e₄⟩ := endTurn_of_before (pair f v) g h₂'.symm rfl
        (show b.addTwo.pos < (Point.ultimate (n := n) 0).pos by omega)
      obtain ⟨e₅, e₆⟩ := endTurn_of_before f g (show Z.arc (Sum.inl b) = Sum.inl a by
        rw [← hZ, Z.arc_arc]) rfl ((hmono b a).1 hab')
      rw [e₁, e₂, e₃, e₄, e₅, e₆, hP, hU, hA, hB, hX, hY]
      cases v <;> rfl
    · obtain ⟨e₂, e₁⟩ := endTurn_of_before (pair f v) g h₁ rfl
        (show (Point.penultimate (n := n) 0).pos < a.addTwo.pos by omega)
      obtain ⟨e₄, e₃⟩ := endTurn_of_before (pair f v) g h₂ rfl
        (show (Point.ultimate (n := n) 0).pos < b.addTwo.pos by omega)
      obtain ⟨e₅, e₆⟩ := endTurn_of_before f g (show Z.arc (Sum.inl b) = Sum.inl a by
        rw [← hZ, Z.arc_arc]) rfl ((hmono b a).1 hab')
      rw [e₁, e₂, e₃, e₄, e₅, e₆, hP, hU, hA, hB, hX, hY]
      cases v <;> rfl
    · obtain ⟨e₁, e₂⟩ := endTurn_of_before (pair f v) g h₁'.symm rfl
        (show a.addTwo.pos < (Point.penultimate (n := n) 0).pos by omega)
      obtain ⟨e₄, e₃⟩ := endTurn_of_before (pair f v) g h₂ rfl
        (show (Point.ultimate (n := n) 0).pos < b.addTwo.pos by omega)
      obtain ⟨e₅, e₆⟩ := endTurn_of_before f g hZ rfl ((hmono a b).1 hab')
      rw [e₁, e₂, e₃, e₄, e₅, e₆, hP, hU, hA, hB, hX, hY]
      cases v <;> rfl
  · -- the first returns and the second crosses
    obtain ⟨hAP, hAU⟩ := hoff a
    have ha : a.addTwo.pos < n := by
      by_contra hlt
      refine hnc (Sum.inl (Point.penultimate 0)) (Sum.inl (Point.ultimate 0)) ?_ ?_ ?_
      · show (Point.penultimate (n := n) 0).pos < (Point.ultimate 0).pos
        omega
      · rw [h₁]
        show (Point.ultimate (n := n) 0).pos < a.addTwo.pos
        omega
      · rw [h₁, h₂]
        exact trivial
    obtain ⟨e₁, e₂⟩ := endTurn_of_before (pair f v) g h₁'.symm rfl
      (show a.addTwo.pos < (Point.penultimate (n := n) 0).pos by omega)
    obtain ⟨e₃, e₄⟩ := endTurn_of_side_ne (pair f v) g h₂'.symm
      (by simp [Boundary.addTwo])
    obtain ⟨e₅, e₆⟩ := endTurn_of_side_ne f g hZ (by simp)
    rw [e₁, e₂, e₃, e₄, e₅, e₆, hP, hA]
    cases v <;> rfl
  · -- the first crosses and the second returns
    obtain ⟨hBP, hBU⟩ := hoff b
    have hb : (n : ℤ) + 1 < b.addTwo.pos := by
      by_contra hlt
      refine hnc (Boundary.addTwo (Sum.inl b)) (Sum.inl (Point.penultimate 0)) ?_ ?_ ?_
      · show b.addTwo.pos < (Point.penultimate (n := n) 0).pos
        omega
      · rw [← h₂']
        show (Point.penultimate (n := n) 0).pos < (Point.ultimate 0).pos
        omega
      · rw [← h₂', h₁]
        exact trivial
    obtain ⟨e₁, e₂⟩ := endTurn_of_side_ne (pair f v) g h₁'.symm
      (by simp [Boundary.addTwo])
    obtain ⟨e₄, e₃⟩ := endTurn_of_before (pair f v) g h₂ rfl
      (show (Point.ultimate (n := n) 0).pos < b.addTwo.pos by omega)
    obtain ⟨e₅, e₆⟩ := endTurn_of_side_ne f g hZ (by simp)
    rw [e₁, e₂, e₃, e₄, e₅, e₆, hU, hB]
    cases v <;> rfl
  · -- both cross
    have hab : a.pos < b.pos := by
      have hab : a.pos ≠ b.pos := fun e => hne (congrArg Sum.inr (Point.pos_injective e))
      by_contra hlt
      refine hnc (Sum.inl (Point.penultimate 0)) (Sum.inl (Point.ultimate 0)) ?_ ?_ ?_
      · show (Point.penultimate (n := n) 0).pos < (Point.ultimate 0).pos
        omega
      · rw [h₁]
        exact trivial
      · rw [h₁, h₂]
        show b.pos < a.pos
        omega
    obtain ⟨e₁, e₂⟩ := endTurn_of_side_ne (pair f v) g h₁'.symm
      (by simp [Boundary.addTwo])
    obtain ⟨e₃, e₄⟩ := endTurn_of_side_ne (pair f v) g h₂'.symm
      (by simp [Boundary.addTwo])
    obtain ⟨e₅, e₆⟩ := endTurn_of_before f g (show Z.arc (Sum.inr b) = Sum.inr a by
      rw [← hZ, Z.arc_arc]) rfl (show Boundary.Before (Sum.inr b : Boundary n s) (Sum.inr a)
        from hab)
    rw [e₁, e₂, e₃, e₄, e₅, e₆, hX, hY]
    cases v <;> rfl

/-- The product with a cup, when the curves at the last two inner points end elsewhere. -/
theorem op_mul_cup_of_two (r : ℝ) (hr : r ≠ 0)
    (h₁ : E.arc (Sum.inl (Point.penultimate 0)) = x₁.addTwo)
    (h₂ : E.arc (Sum.inl (Point.ultimate 0)) = x₂.addTwo) :
    op r E * op r (Diagram.lastCap n).adjoint =
      loopValue r ^ E.circles (Diagram.lastCap n).adjoint •
        op r (E.comp (Diagram.lastCap n).adjoint) := by
  obtain ⟨hcirc, hloop⟩ := circles_comp_cup_of_two E h₁ h₂
  set Z := E.comp (Diagram.lastCap n).adjoint
  have hpen : ∀ q, E.arc (Sum.inl (Point.penultimate q)) = (x₁.translate q).addTwo := fun q => by
    rw [← zero_add q, ← translate_penultimate, E.arc_translate, h₁, Boundary.translate_addTwo,
      zero_add]
  have hult : ∀ q, E.arc (Sum.inl (Point.ultimate q)) = (x₂.translate q).addTwo := fun q => by
    rw [← zero_add q, ← translate_ultimate, E.arc_translate, h₂, Boundary.translate_addTwo,
      zero_add]
  have hZ : Z.arc x₁ = x₂ := comp_cup_arc_penultimate E
    (q := 0) (by rw [← h₁, E.arc_arc]) h₂
  have hcases : ∀ x : Boundary n s, E.arc x.addTwo = (Z.arc x).addTwo ∨
      (∃ q, x = x₁.translate q ∧ E.arc x.addTwo = Sum.inl (Point.penultimate q)) ∨
      ∃ q, x = x₂.translate q ∧ E.arc x.addTwo = Sum.inl (Point.ultimate q) := by
    intro x
    rcases boundary_cases (E.arc x.addTwo) with ⟨y, hy⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl (by rw [hy, comp_cup_arc E hy])
    · refine Or.inr (Or.inl ⟨q, Boundary.addTwo_injective ?_, hq⟩)
      rw [← hpen, ← hq, E.arc_arc]
    · refine Or.inr (Or.inr ⟨q, Boundary.addTwo_injective ?_, hq⟩)
      rw [← hult, ← hq, E.arc_arc]
  ext g f
  rw [mul_cup_apply E r hr, Matrix.smul_apply, smul_eq_mul, hcirc, pow_zero, one_mul]
  set v₀ : Bool := !inward f g x₁ with hv₀
  have hcons : ∀ v, Consistent E (pair f v) g ↔ Consistent Z f g ∧ v = v₀ := by
    intro v
    constructor
    · intro h
      have hP := h.inward_arc (Sum.inl (Point.penultimate 0))
      have hU := h.inward_arc (Sum.inl (Point.ultimate 0))
      rw [h₁, inward_addTwo, pair_castAdd,
        show inward (pair f v) g (Sum.inl (Point.penultimate 0)) = v from pair_penIndex f v] at hP
      rw [h₂, inward_addTwo, pair_castAdd,
        show inward (pair f v) g (Sum.inl (Point.ultimate 0)) = !v from pair_ultIndex f v,
        Bool.not_not] at hU
      refine ⟨fun i => ?_, by rw [hv₀, hP, Bool.not_not]⟩
      rcases hcases (lift 0 i) with he | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
      · have := h.inward_arc (lift 0 i : Boundary n s).addTwo
        rwa [he, inward_addTwo, inward_addTwo, pair_castAdd] at this
      · rw [hq, Z.arc_translate, hZ, inward_translate, inward_translate, hP, hU, Bool.not_not]
      · rw [hq, Z.arc_translate, ← hZ, Z.arc_arc, inward_translate, inward_translate, hP, hZ, hU]
    · rintro ⟨h, rfl⟩ i
      have hin : inward f g x₂ = v₀ := by rw [← hZ, h.inward_arc]
      rcases boundary_cases (lift 0 i : Boundary (n + 2) s) with ⟨y, hy⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
      · rw [hy, inward_addTwo, pair_castAdd]
        rcases hcases y with he | ⟨q, rfl, he⟩ | ⟨q, rfl, he⟩
        · rw [he, inward_addTwo, pair_castAdd]
          exact h.inward_arc y
        · rw [he, inward_translate]
          exact pair_penIndex f v₀
        · rw [he, inward_translate, hin]
          exact pair_ultIndex f v₀
      · rw [hq, hpen, inward_addTwo, pair_castAdd, inward_translate,
          show inward (pair f v₀) g (Sum.inl (Point.penultimate q)) = v₀ from pair_penIndex f v₀,
          hv₀, Bool.not_not]
      · rw [hq, hult, inward_addTwo, pair_castAdd, inward_translate, hin,
          show inward (pair f v₀) g (Sum.inl (Point.ultimate q)) = !v₀ from pair_ultIndex f v₀,
          Bool.not_not]
  by_cases h : Consistent Z f g
  · have hin : inward f g x₂ = !inward f g x₁ := by rw [← hZ, h.inward_arc]
    set i₁ := (split x₁).1
    set i₂ := (split x₂).1
    have hne : i₁ ≠ i₂ := by
      intro e
      have hl : ∀ x : Boundary n s, inward f g x = inward f g (lift 0 (split x).1) := by
        rintro (x | x) <;> rfl
      have h₄ : inward f g x₂ = inward f g x₁ := by
        rw [hl x₂, hl x₁, show (split x₁).1 = (split x₂).1 from e]
      rw [hin] at h₄
      revert h₄
      cases inward f g x₁ <;> simp
    have hjoin := endTurn_join E h₁ h₂ Z hZ f g hin hv₀
    have hsum : ∑ i, (endTurn E (pair f v₀) g (lift 0 i : Boundary n s).addTwo -
          endTurn Z f g (lift 0 i)) =
        (endTurn E (pair f v₀) g x₁.addTwo - endTurn Z f g x₁) +
          (endTurn E (pair f v₀) g x₂.addTwo - endTurn Z f g x₂) := by
      have htr : ∀ x : Boundary n s, endTurn E (pair f v₀) g x.addTwo - endTurn Z f g x =
          endTurn E (pair f v₀) g (lift 0 (split x).1 : Boundary n s).addTwo -
            endTurn Z f g (lift 0 (split x).1) := fun x => by
        conv_lhs =>
          rw [eq_translate_lift x, ← Boundary.translate_addTwo, endTurn_translate,
            endTurn_translate]
      rw [htr x₁, htr x₂]
      refine Fintype.sum_eq_add i₁ i₂ hne fun i hi => ?_
      rcases hcases (lift 0 i) with he | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
      · rw [endTurn_addTwo (pair f v₀) g he, pair_castAdd, sub_self]
      · refine absurd ?_ hi.1
        have := congrArg (fun z => (split z).1) hq
        rw [eq_translate_lift x₁, Winding.translate_lift, Winding.translate_lift] at this
        simp only [Winding.split_lift] at this
        exact this
      · refine absurd ?_ hi.2
        have := congrArg (fun z => (split z).1) hq
        rw [eq_translate_lift x₂, Winding.translate_lift, Winding.translate_lift] at this
        simp only [Winding.split_lift] at this
        exact this
    rw [Finset.sum_sub_distrib] at hsum
    have hturn : turn E (pair f v₀) g + (if v₀ then 2 else -2) = turn Z f g := by
      rw [turn_addTwo]
      simp only [turn] at hsum ⊢
      linarith
    simp only [op, Matrix.of_apply, hcons, h, true_and, hloop, ← hturn, zpow_add₀ hr]
    cases v₀ <;> simp <;> ring
  · simp [op, hcons, h]

/-- Composing with a cup on the inside multiplies the matrices, up to the loop value for an
erased circle. -/
theorem op_mul_cup (r : ℝ) (hr : r ≠ 0) :
    op r E * op r (Diagram.lastCap n).adjoint =
      loopValue r ^ E.circles (Diagram.lastCap n).adjoint •
        op r (E.comp (Diagram.lastCap n).adjoint) := by
  rcases arc_last_cases E with ⟨c, hc⟩ | ⟨x₁, x₂, h₁, h₂⟩
  · exact op_mul_cup_of_one E r hr hc
  · exact op_mul_cup_of_two E r hr h₁ h₂

end AnnularTL.Oriented
