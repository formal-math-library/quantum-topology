/-
The weights of a cap and their products with those of other diagrams.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.Weight
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.ShadedFactor

/-!
# A cap in the oriented model

## Main definitions

* `AnnularTL.Oriented.capWeight`: the weight of a cap at an orientation of its inner circle.

## Main results

* `AnnularTL.Oriented.op_eq_capWeight_mul`: a diagram with a curve between the last two inner
  points has the weight of that curve times that of the rest.
* `AnnularTL.Oriented.op_mul_lastCap`: composing with a cap on the inside multiplies the matrices.
-/

namespace AnnularTL.Oriented

open Winding (lift split)

variable {n p : ℕ}

/-- The last but one of `n + 2` marked points. -/
abbrev penIndex (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩

/-- The last of `n + 2` marked points. -/
abbrev ultIndex (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

/-- An orientation of `n + 2` points from one of the first `n` and a value at the last two,
which are oriented oppositely. -/
def pair (f : Fin n → Bool) (v : Bool) (i : Fin (n + 2)) : Bool :=
  if h : i.val < n then f ⟨i, h⟩ else if i.val = n then v else !v

/-- The first `n` values of a paired orientation. -/
theorem pair_castAdd (f : Fin n → Bool) (v : Bool) : pair f v ∘ Fin.castAdd 2 = f := by
  funext i
  simp [pair, i.isLt]

/-- The value of a paired orientation at the last but one point. -/
theorem pair_penIndex (f : Fin n → Bool) (v : Bool) : pair f v (penIndex n) = v := by
  simp [pair]

/-- The value of a paired orientation at the last point. -/
theorem pair_ultIndex (f : Fin n → Bool) (v : Bool) : pair f v (ultIndex n) = !v := by
  simp [pair]

/-- An orientation of `n + 2` points whose last two values differ is paired. -/
theorem eq_pair {F : Fin (n + 2) → Bool} (h : F (penIndex n) ≠ F (ultIndex n)) :
    F = pair (F ∘ Fin.castAdd 2) (F (penIndex n)) := by
  funext i
  by_cases hi : i.val < n
  · simp only [pair, dif_pos hi, Function.comp]
    exact congrArg F (Fin.ext rfl)
  · rcases (show i.val = n ∨ i.val = n + 1 by omega) with h' | h'
    · rw [show i = penIndex n from Fin.ext h', pair_penIndex]
    · rw [show i = ultIndex n from Fin.ext h', pair_ultIndex]
      revert h
      cases F (penIndex n) <;> cases F (ultIndex n) <;> simp

/-- The weight of a cap at an orientation of its inner points. -/
noncomputable def capWeight (r : ℝ) (F : Fin (n + 2) → Bool) : ℝ :=
  if F (penIndex n) ≠ F (ultIndex n) then r ^ (if F (penIndex n) then (2 : ℤ) else -2) else 0

/-- The turns at the two ends of a returning curve, in their order along the boundary. -/
theorem endTurn_of_before {D : Diagram n p} (f : Fin n → Bool) (g : Fin p → Bool)
    {x y : Boundary n p} (hxy : D.arc x = y) (hs : y.isLeft = x.isLeft)
    (hb : Boundary.Before x y) :
    endTurn D f g x = (if inward f g x then 1 else -1) ∧
      endTurn D f g y = (if inward f g y then -1 else 1) := by
  have hyx : D.arc y = x := by rw [← hxy, D.arc_arc]
  have hb' : ¬ Boundary.Before y x := fun h =>
    Boundary.before_irrefl _ (Boundary.before_trans h hb)
  constructor
  · simp only [endTurn, hxy, hs, if_true, decide_eq_true hb]
  · simp only [endTurn, hyx, hs, if_true, decide_eq_false hb']
    cases inward f g y <;> simp

/-- A sum over `n + 2` marked points splits off the last two. -/
theorem sum_addTwo (w : Fin (n + 2) → ℤ) :
    ∑ i, w i = (∑ i : Fin n, w (i.castAdd 2)) + w (penIndex n) + w (ultIndex n) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

/-- The orientation at a point of a diagram from `n` points among `n + 2`. -/
theorem inward_addTwo (F : Fin (n + 2) → Bool) (g : Fin p → Bool) (x : Boundary n p) :
    inward F g x.addTwo = inward (F ∘ Fin.castAdd 2) g x := by
  rcases x with x | x <;> rfl

/-- The side of a point of a diagram from `n` points among `n + 2`. -/
theorem isLeft_addTwo (x : Boundary n p) : x.addTwo.isLeft = x.isLeft := by
  rcases x with x | x <;> rfl

/-- The turn at a point whose curve is that of a diagram from `n` points. -/
theorem endTurn_addTwo {Y : Diagram (n + 2) p} {X : Diagram n p} (F : Fin (n + 2) → Bool)
    (g : Fin p → Bool) {x : Boundary n p} (h : Y.arc x.addTwo = (X.arc x).addTwo) :
    endTurn Y F g x.addTwo = endTurn X (F ∘ Fin.castAdd 2) g x := by
  simp only [endTurn, h, isLeft_addTwo, inward_addTwo,
    decide_eq_decide.2 (Boundary.before_addTwo (x := x) (y := X.arc x))]

/-- The turns of a diagram from `n + 2` points: those at the first `n` and the outer points, and
the two at the last points. -/
theorem turn_addTwo (Y : Diagram (n + 2) p) (F : Fin (n + 2) → Bool) (g : Fin p → Bool) :
    turn Y F g = (∑ i, endTurn Y F g (lift 0 i : Boundary n p).addTwo) +
      endTurn Y F g (Sum.inl (Point.penultimate 0)) +
      endTurn Y F g (Sum.inl (Point.ultimate 0)) := by
  simp only [turn, Fintype.sum_sum_type, sum_addTwo]
  simp only [lift, Sum.map_inl, Sum.map_inr, Boundary.addTwo, Point.addTwo, Point.penultimate,
    Point.ultimate, id_eq]
  ring

/-- A diagram with a curve between the last two inner points has the weight of that curve times
that of the diagram without it. -/
theorem op_eq_capWeight_mul (r : ℝ) (hr : r ≠ 0) (Y : Diagram (n + 2) p)
    (h : Y.arc (Sum.inl (Point.penultimate 0)) = Sum.inl (Point.ultimate 0))
    (g : Fin p → Bool) (F : Fin (n + 2) → Bool) :
    op r Y g F = capWeight r F * op r (Y.removeLast h) g (F ∘ Fin.castAdd 2) := by
  have hc : Consistent Y F g ↔
      F (penIndex n) ≠ F (ultIndex n) ∧ Consistent (Y.removeLast h) (F ∘ Fin.castAdd 2) g := by
    constructor
    · intro hY
      refine ⟨?_, fun i => ?_⟩
      · have := hY.inward_arc (Sum.inl (Point.penultimate 0))
        rw [h] at this
        simp only [inward, Sum.elim_inl, Point.penultimate, Point.ultimate] at this
        intro he
        rw [show F (penIndex n) = _ from he] at this
        revert this
        cases F (ultIndex n) <;> simp
      · rw [← inward_addTwo, ← inward_addTwo, Y.addTwo_removeLast_arc h]
        exact hY.inward_arc _
    · rintro ⟨hne, hX⟩ (i | i)
      · by_cases hi : i.val < n
        · have := hX.inward_arc (lift 0 (Sum.inl ⟨i, hi⟩))
          rw [← inward_addTwo, ← inward_addTwo, Y.addTwo_removeLast_arc h] at this
          exact this
        · rcases (show i.val = n ∨ i.val = n + 1 by omega) with h' | h'
          · rw [show lift 0 (Sum.inl i) = (Sum.inl (Point.penultimate 0) : Boundary (n + 2) p) from
              congrArg Sum.inl (Prod.ext rfl (Fin.ext h')), h]
            simp only [inward, Sum.elim_inl, Point.penultimate, Point.ultimate]
            revert hne
            cases F (penIndex n) <;> cases F (ultIndex n) <;> simp
          · have h2 := congrArg Y.arc h
            rw [Y.arc_arc] at h2
            rw [show lift 0 (Sum.inl i) = (Sum.inl (Point.ultimate 0) : Boundary (n + 2) p) from
              congrArg Sum.inl (Prod.ext rfl (Fin.ext h')), ← h2]
            simp only [inward, Sum.elim_inl, Point.penultimate, Point.ultimate]
            revert hne
            cases F (penIndex n) <;> cases F (ultIndex n) <;> simp
      · have := hX.inward_arc (lift 0 (Sum.inr i))
        rw [← inward_addTwo, ← inward_addTwo, Y.addTwo_removeLast_arc h] at this
        exact this
  by_cases hne : F (penIndex n) ≠ F (ultIndex n)
  · have ht : turn Y F g =
        (if F (penIndex n) then (2 : ℤ) else -2) +
          turn (Y.removeLast h) (F ∘ Fin.castAdd 2) g := by
      obtain ⟨e₁, e₂⟩ := endTurn_of_before F g h rfl
        (show (Point.penultimate (n := n) 0).pos < (Point.ultimate 0).pos by
          simp [Point.penultimate, Point.ultimate, Point.pos])
      rw [turn_addTwo, Finset.sum_congr rfl fun i _ =>
        endTurn_addTwo F g (Y.addTwo_removeLast_arc h (lift 0 i)).symm, e₁, e₂]
      rw [show inward F g (Sum.inl (Point.penultimate 0)) = F (penIndex n) from rfl,
        show inward F g (Sum.inl (Point.ultimate 0)) = F (ultIndex n) from rfl]
      revert hne
      cases F (penIndex n) <;> cases F (ultIndex n) <;> simp [turn] <;> ring
    have hloops : (Y.removeLast h).loops = Y.loops := rfl
    simp only [op, Matrix.of_apply, hc, hne, true_and, capWeight, if_true, hloops, ne_eq,
      not_false_eq_true, ht, zpow_add₀ hr]
    split_ifs <;> ring
  · simp only [op, Matrix.of_apply, hc, hne, false_and, capWeight, if_false, zero_mul]

/-- The cap joins the last two inner points. -/
theorem lastCap_arc_penultimate (n : ℕ) :
    (Diagram.lastCap n).arc (Sum.inl (Point.penultimate 0)) = Sum.inl (Point.ultimate 0) := by
  simp [Diagram.lastCap, Point.penultimate]

/-- A cap without its curve is radial. -/
theorem removeLast_lastCap (n : ℕ) :
    (Diagram.lastCap n).removeLast (lastCap_arc_penultimate n) = Diagram.id n := by
  refine Diagram.ext (funext fun x => Boundary.addTwo_injective ?_) rfl
  rw [Diagram.addTwo_removeLast_arc]
  rcases x with ⟨q, i⟩ | x
  · simp [Boundary.addTwo, Point.addTwo, Diagram.lastCap, Diagram.id]
  · rfl

/-- The matrix of a cap. -/
theorem op_lastCap_apply (r : ℝ) (hr : r ≠ 0) (f : Fin n → Bool) (F : Fin (n + 2) → Bool) :
    op r (Diagram.lastCap n) f F = if f = F ∘ Fin.castAdd 2 then capWeight r F else 0 := by
  rw [op_eq_capWeight_mul r hr _ (lastCap_arc_penultimate n), removeLast_lastCap, op_id,
    Matrix.one_apply]
  simp

section Composite

variable (X : Diagram n p)

/-- A curve through a middle point of a gluing with a cap leaves after two steps. -/
theorem walk_two_lastCap (v : Gluing.State n) :
    (Gluing.walk X (Diagram.lastCap n) 2 (Sum.inr v)).isLeft := by
  rcases v with ⟨u, _ | _⟩
  · rfl
  · rw [Gluing.walk_succ']
    rcases hu : X.arc (Sum.inl u) with y | y <;>
      simp [Gluing.step, hu, Gluing.walk, Diagram.lastCap]

/-- A cap on the inside erases no circle and makes none around the hole. -/
theorem circles_comp_lastCap :
    X.circles (Diagram.lastCap n) = 0 ∧ (X.comp (Diagram.lastCap n)).loops = X.loops := by
  have h := Gluing.circles_eq_zero_of_isLeft X (Diagram.lastCap n) fun v => by
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (walk_two_lastCap X v)
    rw [Winding.walk_eq_of_inl _ _ hy]
    rfl
  refine ⟨h.1, ?_⟩
  show 0 + X.loops + Gluing.essentialCircles X (Diagram.lastCap n) = X.loops
  rw [h.2, zero_add, add_zero]

/-- The composite with a cap joins the last two inner points. -/
theorem comp_lastCap_arc_penultimate :
    (X.comp (Diagram.lastCap n)).arc (Sum.inl (Point.penultimate 0)) =
      Sum.inl (Point.ultimate 0) := by
  show Gluing.arc X (Diagram.lastCap n) _ = _
  refine (Gluing.eq_arc_of_walk (k := 0) ?_).symm
  simp [Gluing.start, lastCap_arc_penultimate, Gluing.walk_zero]

/-- The composite with a cap without its curve is the diagram. -/
theorem removeLast_comp_lastCap :
    (X.comp (Diagram.lastCap n)).removeLast (comp_lastCap_arc_penultimate X) = X := by
  refine Diagram.ext (funext fun x => Boundary.addTwo_injective ?_) (circles_comp_lastCap X).2
  rw [Diagram.addTwo_removeLast_arc]
  rcases x with ⟨q, i⟩ | t
  · rcases hy : X.arc (Sum.inl (q, i)) with y | y
    · refine (Gluing.eq_arc_of_walk (k := 2) ?_).symm
      simp [Gluing.start, Boundary.addTwo, Point.addTwo, Diagram.lastCap, Gluing.walk_succ',
        Gluing.step, hy, Gluing.walk_zero]
    · refine (Gluing.eq_arc_of_walk (k := 1) ?_).symm
      simp [Gluing.start, Boundary.addTwo, Point.addTwo, Diagram.lastCap, Gluing.walk_succ',
        Gluing.step, hy, Gluing.walk_zero]
  · rcases hy : X.arc (Sum.inr t) with y | y
    · refine (Gluing.eq_arc_of_walk (k := 1) ?_).symm
      simp [Gluing.start, Boundary.addTwo, Point.addTwo, Diagram.lastCap, Gluing.walk_succ',
        Gluing.step, hy, Gluing.walk_zero]
    · refine (Gluing.eq_arc_of_walk (k := 0) ?_).symm
      simp [Gluing.start, Boundary.addTwo, hy, Gluing.walk_zero]

/-- Composing with a cap on the inside multiplies the matrices. -/
theorem op_mul_lastCap (r : ℝ) (hr : r ≠ 0) :
    op r X * op r (Diagram.lastCap n) = op r (X.comp (Diagram.lastCap n)) := by
  ext g F
  rw [Matrix.mul_apply, op_eq_capWeight_mul r hr _ (comp_lastCap_arc_penultimate X),
    removeLast_comp_lastCap, Finset.sum_eq_single (F ∘ Fin.castAdd 2)]
  · rw [op_lastCap_apply r hr, if_pos rfl, mul_comm]
  · intro b _ hb
    rw [op_lastCap_apply r hr, if_neg hb, mul_zero]
  · simp

end Composite

end AnnularTL.Oriented
