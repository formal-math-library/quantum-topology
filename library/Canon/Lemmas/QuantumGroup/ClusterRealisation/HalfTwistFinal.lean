import Canon.Lemmas.Cluster.FlipValues
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistPermutation
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistSeed

/-!
# The tropical seed after the half twist

The final seed at the vertices of the twisted triangles: at a point off the sides `x = 0` it is
the old unit vector of the same point of a triangle of the other disc, and at a point with `x = 0`
it is a signed sum of old unit vectors along two rows.

## Main results

* `stageFour_zero_inner`, …, `stageFour_three_inner`: the inner points of the four triangles.
* `stageFour_zero_boundary`, `stageFour_one_middle`, `stageFour_three_boundary`: the points with
  `x = 0`.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster FlipSeed

variable {n : ℕ}

/-- The unit vector at the point with the first two weights `a`, `b` of an initial triangle. -/
def unitPoint (n : ℕ) (t : Fin 4) (a b : ℕ) : TwiceVertex n → ℤ :=
  pointSeed (unitSeed n) (initialTriangle n t) a b

/-- The unit vector at a point of an initial triangle. -/
theorem unitPoint_eq (t : Fin 4) {a b : ℕ} (p : TriangleVertex (n + 1)) (ha : p.x = a)
    (hb : p.y = b) : unitPoint n t a b = Pi.single (initialTriangle n t p) 1 :=
  pointSeed_eq _ _ p ha hb

/-- A sum split at its two ends. -/
theorem sum_range_succ_ends {L : Type*} [AddCommGroup L] (f : ℕ → L) {y : ℕ} (hy : 0 < y) :
    ∑ j ∈ Finset.range (y + 1), f j = f 0 + ∑ j ∈ Finset.range (y - 1), f (j + 1) + f y := by
  obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.add_sub_cancel]
  abel

section Vertices

/-- The side `y = 0` of the outer left triangle is a side of the upper triangle of the first
flip. -/
theorem initial_zero_eq_upper (p q : TriangleVertex (n + 1)) (hy : p.y = 0) (hx : q.x = p.x)
    (hq : q.y = p.z) :
    initialTriangle n 0 p = Flip.upper (firstPair n).1 (firstPair n).2 q := by
  have := p.sum_eq; have := q.sum_eq; have := p.x_lt; have := p.z_lt
  refine vertexCode_injective ?_
  simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
    TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
    code_initial_one, code_initial_two, code_initial_three] at *
  (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

/-- The side `y = 0` of the outer right triangle is a side of the lower triangle of the first
flip. -/
theorem initial_three_eq_lower (p q : TriangleVertex (n + 1)) (hy : p.y = 0) (hx : q.x = p.x)
    (hq : q.y = p.z) :
    initialTriangle n 3 p = Flip.lower (firstPair n).1 (firstPair n).2 q := by
  have := p.sum_eq; have := q.sum_eq; have := p.x_lt; have := p.z_lt
  refine vertexCode_injective ?_
  simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
    TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
    code_initial_one, code_initial_two, code_initial_three] at *
  (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

/-- The common vertices of the lower triangles of the second and of the third flip. -/
theorem lower_second_eq_lower_third (q r : TriangleVertex (n + 1)) (hz : q.z = 0) (hr : r.z = 0)
    (h : r.x = q.y) :
    Flip.lower (secondPair n).1 (secondPair n).2 q =
      Flip.lower (thirdPair n).1 (thirdPair n).2 r := by
  have := q.sum_eq; have := r.sum_eq; have := q.x_lt; have := q.y_lt
  refine vertexCode_injective ?_
  simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
    TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
    code_initial_one, code_initial_two, code_initial_three] at *
  (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

/-- The side `z = 0` of the lower triangle of the third flip. -/
theorem lower_third_eq_second (q r : TriangleVertex (n + 1)) (hz : q.z = 0) (hr : r.y = 0)
    (h : r.x = q.y) :
    Flip.lower (thirdPair n).1 (thirdPair n).2 q = (thirdPair n).2 r := by
  have := q.sum_eq; have := r.sum_eq; have := q.x_lt; have := q.y_lt
  refine vertexCode_injective ?_
  simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
    TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
    code_initial_one, code_initial_two, code_initial_three] at *
  (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

/-- The middle side of the inner triangles. -/
theorem initial_one_eq_two (p q : TriangleVertex (n + 1)) (hp : p.x = 0) (hq : q.x = 0)
    (h : q.y = p.z) : initialTriangle n 1 p = initialTriangle n 2 q := by
  have := p.sum_eq; have := q.sum_eq; have := p.y_lt; have := p.z_lt
  refine vertexCode_injective ?_
  simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
    TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
    code_initial_one, code_initial_two, code_initial_three] at *
  (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

end Vertices

variable (hn : 1 ≤ n)
include hn

/-- The first flip. -/
theorem isFlipOf_stageOne :
    IsFlipOf (two_le_succ hn) (firstPair n).1 (firstPair n).2 (unitSeed n) (stageOne n) :=
  let h := flip_mutations _ quiverForm_twiceMatrix_skew _ (unitSeed n)
    (isFlipPair_firstPair hn) (isRest_firstPair hn) form_unitSeed
  ⟨h.2.1, h.2.2.1⟩

/-- The second flip. -/
theorem isFlipOf_stageTwo :
    IsFlipOf (two_le_succ hn) (secondPair n).1 (secondPair n).2 (stageOne n) (stageTwo n) :=
  let h := flip_mutations _ quiverForm_twiceMatrix_skew _ (stageOne n)
    (isFlipPair_secondPair hn) (isRest_secondPair hn) (form_stageOne hn)
  ⟨h.2.1, h.2.2.1⟩

/-- The third flip. -/
theorem isFlipOf_stageThree :
    IsFlipOf (two_le_succ hn) (thirdPair n).1 (thirdPair n).2 (stageTwo n) (stageThree n) :=
  let h := flip_mutations _ quiverForm_twiceMatrix_skew _ (stageTwo n)
    (isFlipPair_thirdPair hn) (isRest_thirdPair hn) (form_stageTwo hn)
  ⟨h.2.1, h.2.2.1⟩

/-- The fourth flip. -/
theorem isFlipOf_stageFour :
    IsFlipOf (two_le_succ hn) (fourthPair n).1 (fourthPair n).2 (stageThree n) (stageFour n) :=
  let h := flip_mutations _ quiverForm_twiceMatrix_skew _ (stageThree n)
    (isFlipPair_fourthPair hn) (isRest_fourthPair hn) (form_stageThree hn)
  ⟨h.2.1, h.2.2.1⟩

/-- The first flip keeps the outer left triangle off its side `y = 0`. -/
theorem stageOne_initial_zero (p : TriangleVertex (n + 1)) (hy : 0 < p.y) :
    stageOne n (initialTriangle n 0 p) = Pi.single (initialTriangle n 0 p) 1 := by
  have := p.sum_eq
  refine (isFlipOf_stageOne hn).eq_of_side (fun q hq => ?_) fun q hq => ?_ <;>
  · have := q.sum_eq; have := q.x_lt; have := q.y_lt
    have hc := congrArg vertexCode hq
    simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
      TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
      code_initial_one, code_initial_two, code_initial_three] at *
    (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

/-- The first two flips keep the outer right triangle off its side `y = 0`. -/
theorem stageTwo_initial_three (p : TriangleVertex (n + 1)) (hy : 0 < p.y) :
    stageTwo n (initialTriangle n 3 p) = Pi.single (initialTriangle n 3 p) 1 := by
  have := p.sum_eq
  rw [(isFlipOf_stageTwo hn).eq_of_side (fun q hq => ?_) fun q hq => ?_,
    (isFlipOf_stageOne hn).eq_of_side (fun q hq => ?_) fun q hq => ?_]
  · rfl
  all_goals
    have := q.sum_eq; have := q.x_lt; have := q.y_lt
    have hc := congrArg vertexCode hq
    simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
      TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
      code_initial_one, code_initial_two, code_initial_three] at *
    (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

/-- The second flip keeps the lower triangle of the first off the new diagonal. -/
theorem stageTwo_lower_first (q : TriangleVertex (n + 1)) (hy : 0 < q.y) :
    stageTwo n (Flip.lower (firstPair n).1 (firstPair n).2 q) =
      stageOne n (Flip.lower (firstPair n).1 (firstPair n).2 q) := by
  have := q.sum_eq; have := q.x_lt; have := q.z_lt
  refine (isFlipOf_stageTwo hn).eq_of_side (fun r hr => ?_) fun r hr => ?_ <;>
  · have := r.sum_eq; have := r.x_lt; have := r.y_lt
    have hc := congrArg vertexCode hr
    simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
      TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
      code_initial_one, code_initial_two, code_initial_three] at *
    (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

/-- The third flip keeps the lower triangle of the second off the side `z = 0`. -/
theorem stageThree_lower_second (q : TriangleVertex (n + 1)) (hz : 0 < q.z) :
    stageThree n (Flip.lower (secondPair n).1 (secondPair n).2 q) =
      stageTwo n (Flip.lower (secondPair n).1 (secondPair n).2 q) := by
  have := q.sum_eq; have := q.x_lt; have := q.y_lt; have := q.z_lt
  refine (isFlipOf_stageThree hn).eq_of_side (fun r hr => ?_) fun r hr => ?_ <;>
  · have := r.sum_eq; have := r.x_lt; have := r.y_lt
    have hc := congrArg vertexCode hr
    simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
      TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
      code_initial_one, code_initial_two, code_initial_three] at *
    (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

/-- The third flip keeps the upper triangle of the second off the new diagonal. -/
theorem stageThree_upper_second (q : TriangleVertex (n + 1)) (hy : 0 < q.y) :
    stageThree n (Flip.upper (secondPair n).1 (secondPair n).2 q) =
      stageTwo n (Flip.upper (secondPair n).1 (secondPair n).2 q) := by
  have := q.sum_eq; have := q.x_lt; have := q.y_lt; have := q.z_lt
  refine (isFlipOf_stageThree hn).eq_of_side (fun r hr => ?_) fun r hr => ?_ <;>
  · have := r.sum_eq; have := r.x_lt; have := r.y_lt
    have hc := congrArg vertexCode hr
    simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
      TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
      code_initial_one, code_initial_two, code_initial_three] at *
    (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

-- The vertices of the triangles are compared case by case.
set_option maxHeartbeats 500000 in
/-- The last flip keeps the upper triangle of the second off the new diagonal. -/
theorem stageFour_upper_second (q : TriangleVertex (n + 1)) (hy : 0 < q.y) :
    stageFour n (Flip.upper (secondPair n).1 (secondPair n).2 q) =
      stageTwo n (Flip.upper (secondPair n).1 (secondPair n).2 q) := by
  rw [(isFlipOf_stageFour hn).eq_of_side (fun r hr => ?_) fun r hr => ?_,
    stageThree_upper_second hn q hy]
  all_goals
    have := q.sum_eq; have := q.x_lt; have := q.y_lt; have := q.z_lt
    have := r.sum_eq; have := r.x_lt; have := r.y_lt
    have hc := congrArg vertexCode hr
    simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
      TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
      code_initial_one, code_initial_two, code_initial_three] at *
    (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

-- The vertices of the triangles are compared case by case.
set_option maxHeartbeats 500000 in
/-- The last flip keeps the upper triangle of the third off the new diagonal. -/
theorem stageFour_upper_third (q : TriangleVertex (n + 1)) (hy : 0 < q.y) :
    stageFour n (Flip.upper (thirdPair n).1 (thirdPair n).2 q) =
      stageThree n (Flip.upper (thirdPair n).1 (thirdPair n).2 q) := by
  have := q.sum_eq; have := q.x_lt; have := q.y_lt; have := q.z_lt
  refine (isFlipOf_stageFour hn).eq_of_side (fun r hr => ?_) fun r hr => ?_ <;>
  · have := r.sum_eq; have := r.x_lt; have := r.y_lt
    have hc := congrArg vertexCode hr
    simp only [fourthPair, secondPair, thirdPair, firstPair, Flip.upper, Flip.lower,
      TriangleVertex.fromBCA, TriangleVertex.fromCAB, apply_dite vertexCode, code_initial_zero,
      code_initial_one, code_initial_two, code_initial_three] at *
    (repeat' split at *) <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

/-- An inner point of the upper triangle after the first flip. -/
theorem stageOne_upper (q : TriangleVertex (n + 1)) (hy : 0 < q.y) (hz : 0 < q.z) :
    stageOne n (Flip.upper (firstPair n).1 (firstPair n).2 q) = unitPoint n 2 q.z q.x := by
  rw [(isFlipOf_stageOne hn).upper q hy hz, pointSeed_eq _ _ q rfl rfl,
    unitPoint_eq 2 q.fromBCA (a := q.z) (b := q.x) rfl rfl]
  rfl

/-- An inner point of the lower triangle after the first flip. -/
theorem stageOne_lower (q : TriangleVertex (n + 1)) (hy : 0 < q.y) (hz : 0 < q.z) :
    stageOne n (Flip.lower (firstPair n).1 (firstPair n).2 q) = unitPoint n 1 q.z q.x := by
  rw [(isFlipOf_stageOne hn).lower q hy hz, pointSeed_eq _ _ q rfl rfl,
    unitPoint_eq 1 q.fromBCA (a := q.z) (b := q.x) rfl rfl]
  rfl

/-- A side point of the upper triangle after the first flip. -/
theorem stageOne_upper_side (q : TriangleVertex (n + 1)) (hz : q.z = 0) :
    stageOne n (Flip.upper (firstPair n).1 (firstPair n).2 q) =
      ∑ j ∈ Finset.range (q.x + 1), unitPoint n 1 j q.y := by
  have := q.sum_eq; have := q.x_lt; have := q.y_lt
  rw [(isFlipOf_stageOne hn).upper_side q hz, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [pointSeed_eq _ _ (.of q.y (q.x - j) j (by omega)) rfl (by simp only; omega),
    unitPoint_eq 1 (.of j q.y (q.x - j) (by omega)) rfl rfl]
  rfl

/-- A side point of the lower triangle after the first flip. -/
theorem stageOne_lower_side (q : TriangleVertex (n + 1)) (hz : q.z = 0) :
    stageOne n (Flip.lower (firstPair n).1 (firstPair n).2 q) =
      ∑ j ∈ Finset.range (q.x + 1), unitPoint n 2 j q.y := by
  have := q.sum_eq; have := q.x_lt; have := q.y_lt
  rw [(isFlipOf_stageOne hn).lower_side firstPair_agree q hz, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [pointSeed_eq _ _ (.of q.y (q.x - j) j (by omega)) rfl (by simp only; omega),
    unitPoint_eq 2 (.of j q.y (q.x - j) (by omega)) rfl rfl]
  rfl

/-- A point of the new diagonal after the first flip. -/
theorem stageOne_diagonal (q : TriangleVertex (n + 1)) (hy : q.y = 0) :
    stageOne n (Flip.upper (firstPair n).1 (firstPair n).2 q) =
      -((∑ j ∈ Finset.range q.x, unitPoint n 1 j q.z) +
        ∑ j ∈ Finset.range (q.z - 1), unitPoint n 2 (j + 1) q.x) := by
  have := q.sum_eq; have := q.x_lt; have := q.z_lt
  rw [(isFlipOf_stageOne hn).upper_diagonal q hy]
  congr 2
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [pointSeed_eq _ _ (.of q.z (q.x - j) j (by omega)) rfl (by simp only; omega),
      unitPoint_eq 1 (.of j q.z (q.x - j) (by omega)) rfl rfl]
    rfl
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [pointSeed_eq _ _ (.of q.x (q.z - 1 - j) (j + 1) (by omega)) rfl rfl,
      unitPoint_eq 2 (.of (j + 1) q.x (q.z - 1 - j) (by omega)) rfl rfl]
    rfl

/-- An inner point of the upper triangle after the second flip. -/
theorem stageTwo_upper (q : TriangleVertex (n + 1)) (hy : 0 < q.y) (hz : 0 < q.z) :
    stageTwo n (Flip.upper (secondPair n).1 (secondPair n).2 q) = unitPoint n 2 q.z q.x := by
  rw [(isFlipOf_stageTwo hn).upper q hy hz, pointSeed_eq _ _ q rfl rfl]
  exact stageOne_upper hn q hy hz

/-- An inner point of the lower triangle of the second flip before the last flip. -/
theorem stageThree_lower_second_inner (q : TriangleVertex (n + 1)) (hy : 0 < q.y) (hz : 0 < q.z) :
    stageThree n (Flip.lower (secondPair n).1 (secondPair n).2 q) = unitPoint n 0 q.y q.z := by
  rw [stageThree_lower_second hn q hz, (isFlipOf_stageTwo hn).lower q hy hz,
    pointSeed_eq _ _ q rfl rfl]
  exact (stageOne_initial_zero hn q.fromCAB hz).trans (unitPoint_eq 0 q.fromCAB rfl rfl).symm

/-- An inner point of the lower triangle of the third flip. -/
theorem stageThree_lower_third_inner (q : TriangleVertex (n + 1)) (hy : 0 < q.y) (hz : 0 < q.z) :
    stageThree n (Flip.lower (thirdPair n).1 (thirdPair n).2 q) = unitPoint n 3 q.y q.z := by
  rw [(isFlipOf_stageThree hn).lower q hy hz, pointSeed_eq _ _ q rfl rfl]
  exact (stageTwo_initial_three hn q.fromCAB hz).trans (unitPoint_eq 3 q.fromCAB rfl rfl).symm

/-- The common side point of the lower triangles of the second and third flip before the last
flip. -/
theorem stageThree_lower_side (q : TriangleVertex (n + 1)) (hz : q.z = 0) :
    stageThree n (Flip.lower (secondPair n).1 (secondPair n).2 q) =
      (∑ j ∈ Finset.range q.y, unitPoint n 1 (j + 1) q.x) +
        ∑ j ∈ Finset.range (q.x + 1), unitPoint n 2 j q.y := by
  have := q.sum_eq; have := q.x_lt; have := q.y_lt
  let r : TriangleVertex (n + 1) := .of q.y q.x 0 (by omega)
  let d : TriangleVertex (n + 1) := .of q.x 0 q.y (by omega)
  let e : TriangleVertex (n + 1) := .of q.y 0 q.x (by omega)
  have hvert := lower_second_eq_lower_third q r hz rfl rfl
  have h0 : pointSeed (stageTwo n) (thirdPair n).2 q.x 0 =
      stageTwo n (Flip.lower (secondPair n).1 (secondPair n).2 q) := by
    rw [pointSeed_eq _ _ d rfl rfl, hvert, lower_third_eq_second r d rfl rfl rfl]
  rw [hvert, (isFlipOf_stageThree hn).lower_side thirdPair_agree r rfl]
  show ∑ j ∈ Finset.range (q.y + 1), pointSeed (stageTwo n) (thirdPair n).2 q.x j = _
  rw [sum_range_succ_ends _ (show 0 < q.y by omega), h0,
    (isFlipOf_stageTwo hn).lower_side secondPair_agree q hz,
    sum_range_succ_ends _ (show 0 < q.x by omega)]
  have hA : pointSeed (stageOne n) (secondPair n).2 q.y 0 =
      -((∑ j ∈ Finset.range q.y, unitPoint n 1 j q.x) +
        ∑ j ∈ Finset.range (q.x - 1), unitPoint n 2 (j + 1) q.y) := by
    rw [pointSeed_eq _ _ e rfl rfl]
    exact stageOne_diagonal hn e rfl
  have hB : ∑ j ∈ Finset.range (q.x - 1), pointSeed (stageOne n) (secondPair n).2 q.y (j + 1) =
      ∑ j ∈ Finset.range (q.x - 1), unitPoint n 2 (j + 1) q.y := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [pointSeed_eq _ _ (.of q.y (q.x - 1 - j) (j + 1) (by omega)) rfl (by simp only; omega)]
    exact stageOne_upper hn _ (by simp only; omega) (Nat.succ_pos j)
  have hC : pointSeed (stageOne n) (secondPair n).2 q.y q.x =
      ∑ j ∈ Finset.range (q.y + 1), unitPoint n 1 j q.x := by
    rw [pointSeed_eq _ _ r rfl rfl]
    exact stageOne_upper_side hn r rfl
  have hD : ∑ j ∈ Finset.range (q.y - 1), pointSeed (stageTwo n) (thirdPair n).2 q.x (j + 1) =
      ∑ j ∈ Finset.range (q.y - 1), unitPoint n 1 (j + 1) q.x := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [pointSeed_eq _ _ (.of q.x (q.y - 1 - j) (j + 1) (by omega)) rfl (by simp only; omega)]
    exact (stageTwo_lower_first hn _ (by simp only; omega)).trans
      (stageOne_lower hn _ (by simp only; omega) (Nat.succ_pos j))
  have hE : pointSeed (stageTwo n) (thirdPair n).2 q.x q.y =
      ∑ j ∈ Finset.range (q.x + 1), unitPoint n 2 j q.y := by
    rw [pointSeed_eq _ _ q rfl rfl]
    exact (stageTwo_lower_first hn _ (by omega)).trans (stageOne_lower_side hn q hz)
  rw [hA, hB, hC, hD, hE, Finset.sum_range_succ _ q.y,
    show Finset.range q.y = Finset.range (q.y - 1 + 1) by congr 1; omega,
    Finset.sum_range_succ (fun j => unitPoint n 1 (j + 1) q.x),
    show q.y - 1 + 1 = q.y by omega]
  abel

/-- The outer left triangle after the half twist, off the sides `x = 0` and `z = 0`. -/
theorem stageFour_zero_inner (p : TriangleVertex (n + 1)) (hx : 0 < p.x) (hz : 0 < p.z) :
    stageFour n (twistedTriangle n 0 p) = unitPoint n 2 p.x p.y := by
  show stageFour n (Flip.upper (secondPair n).1 (secondPair n).2 p.fromCAB) = _
  rw [stageFour_upper_second hn p.fromCAB hz]
  exact stageTwo_upper hn p.fromCAB hz hx

/-- The inner left triangle of the twisted triangulation, off the sides `x = 0` and `y = 0`. -/
theorem stageFour_one (p : TriangleVertex (n + 1)) (hx : 0 < p.x) (hy : 0 < p.y) :
    stageFour n (twistedTriangle n 1 p) = unitPoint n 3 p.x p.y := by
  show stageFour n (Flip.upper (fourthPair n).1 (fourthPair n).2 p.fromBCA) = _
  rw [(isFlipOf_stageFour hn).upper p.fromBCA hx hy, pointSeed_eq _ _ p.fromBCA rfl rfl]
  exact stageThree_lower_third_inner hn p.fromBCA hx hy

/-- The inner right triangle of the twisted triangulation, off the sides `x = 0` and `y = 0`. -/
theorem stageFour_two (p : TriangleVertex (n + 1)) (hx : 0 < p.x) (hy : 0 < p.y) :
    stageFour n (twistedTriangle n 2 p) = unitPoint n 0 p.x p.y := by
  show stageFour n (Flip.lower (fourthPair n).1 (fourthPair n).2 p.fromBCA) = _
  rw [(isFlipOf_stageFour hn).lower p.fromBCA hx hy, pointSeed_eq _ _ p.fromBCA rfl rfl]
  exact stageThree_lower_second_inner hn p.fromBCA hx hy

/-- The outer right triangle after the half twist, off the sides `x = 0` and `z = 0`. -/
theorem stageFour_three_inner (p : TriangleVertex (n + 1)) (hx : 0 < p.x) (hz : 0 < p.z) :
    stageFour n (twistedTriangle n 3 p) = unitPoint n 1 p.x p.y := by
  show stageFour n (Flip.upper (thirdPair n).1 (thirdPair n).2 p.fromCAB) = _
  rw [stageFour_upper_third hn p.fromCAB hz, (isFlipOf_stageThree hn).upper p.fromCAB hz hx,
    pointSeed_eq _ _ p.fromCAB rfl rfl]
  exact (stageTwo_lower_first hn p.fromCAB hz).trans (stageOne_lower hn p.fromCAB hz hx)

/-- The outer left triangle after the half twist on its side `z = 0`. -/
theorem stageFour_zero_side (p : TriangleVertex (n + 1)) (hz : p.z = 0) :
    stageFour n (twistedTriangle n 0 p) = unitPoint n 2 p.x p.y := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt
  let r : TriangleVertex (n + 1) := .of p.x 0 p.y (by omega)
  have hg : twistedTriangle n 0 p = twistedTriangle n 1 r :=
    (twistedTriangle_glue_left true r p rfl hz rfl).symm
  rw [hg]
  show stageFour n (Flip.upper (fourthPair n).1 (fourthPair n).2 r.fromBCA) = _
  rw [(isFlipOf_stageFour hn).upper_side r.fromBCA rfl]
  show ∑ j ∈ Finset.range (p.y + 1), pointSeed (stageThree n) (fourthPair n).1 p.x j = _
  rw [sum_range_succ_ends _ (show 0 < p.y by omega)]
  let q : TriangleVertex (n + 1) := .of p.x p.y 0 (by omega)
  have hA : pointSeed (stageThree n) (fourthPair n).1 p.x 0 =
      -((∑ j ∈ Finset.range p.y, pointSeed (stageOne n) (secondPair n).1 p.x (j + 1)) +
        ∑ j ∈ Finset.range (p.x - 1), unitPoint n 2 (j + 1) p.y) := by
    rw [pointSeed_eq _ _ r rfl rfl]
    show stageThree n (Flip.lower (secondPair n).1 (secondPair n).2 r) = _
    rw [stageThree_lower_second hn r (show 0 < p.y by omega),
      (isFlipOf_stageTwo hn).lower_diagonal r rfl]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj' : j < p.x - 1 := hj
    rw [pointSeed_eq _ _ (.of p.y (p.x - 1 - j) (j + 1) (by omega)) rfl rfl]
    exact stageOne_upper hn _ (by simp only; omega) (Nat.succ_pos j)
  have hB : ∀ j ∈ Finset.range (p.y - 1),
      pointSeed (stageThree n) (fourthPair n).1 p.x (j + 1) =
        pointSeed (stageOne n) (secondPair n).1 p.x (j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    let u : TriangleVertex (n + 1) := .of p.x (j + 1) (p.y - 1 - j) (by omega)
    rw [pointSeed_eq _ _ u rfl rfl, pointSeed_eq _ _ u rfl rfl]
    exact (stageThree_lower_second_inner hn u (Nat.succ_pos j)
      (show 0 < p.y - 1 - j by omega)).trans ((unitPoint_eq 0 u.fromCAB rfl rfl).trans
        (stageOne_initial_zero hn u.fromCAB (show 0 < p.y - 1 - j by omega)).symm)
  have hC : pointSeed (stageThree n) (fourthPair n).1 p.x p.y =
      (∑ j ∈ Finset.range p.y, unitPoint n 1 (j + 1) p.x) +
        ∑ j ∈ Finset.range (p.x + 1), unitPoint n 2 j p.y := by
    rw [pointSeed_eq _ _ q rfl rfl]
    exact stageThree_lower_side hn q rfl
  have hD : pointSeed (stageOne n) (secondPair n).1 p.x p.y =
      ∑ j ∈ Finset.range (p.y + 1), unitPoint n 1 j p.x := by
    rw [pointSeed_eq _ _ q rfl rfl]
    show stageOne n (initialTriangle n 0 q.fromCAB) = _
    rw [initial_zero_eq_upper q.fromCAB (.of p.y p.x 0 (by omega)) rfl rfl rfl,
      stageOne_upper_side hn _ rfl]
  have hE : unitPoint n 1 0 p.x = unitPoint n 2 0 p.y := by
    rw [unitPoint_eq 1 (.of 0 p.x p.y (by omega)) rfl rfl,
      unitPoint_eq 2 (.of 0 p.y p.x (by omega)) rfl rfl,
      initial_one_eq_two (.of 0 p.x p.y (by omega)) (.of 0 p.y p.x (by omega)) rfl rfl rfl]
  rw [hA, Finset.sum_congr rfl hB, hC, sum_range_succ_ends (fun j => unitPoint n 2 j p.y)
      (show 0 < p.x by omega),
    show Finset.range p.y = Finset.range (p.y - 1 + 1) by congr 1; omega,
    Finset.sum_range_succ (fun j => pointSeed (stageOne n) (secondPair n).1 p.x (j + 1)),
    show p.y - 1 + 1 = p.y by omega, hD, Finset.sum_range_succ' (fun j => unitPoint n 1 j p.x),
    hE]
  abel

/-- The outer right triangle after the half twist on its side `z = 0`. -/
theorem stageFour_three_side (p : TriangleVertex (n + 1)) (hz : p.z = 0) :
    stageFour n (twistedTriangle n 3 p) = unitPoint n 1 p.x p.y := by
  have := p.sum_eq; have := p.x_lt; have := p.y_lt
  let r : TriangleVertex (n + 1) := .of p.x 0 p.y (by omega)
  have hg : twistedTriangle n 3 p = twistedTriangle n 2 r :=
    (twistedTriangle_glue_right false r p rfl hz rfl).symm
  rw [hg]
  show stageFour n (Flip.lower (fourthPair n).1 (fourthPair n).2 r.fromBCA) = _
  rw [(isFlipOf_stageFour hn).lower_side fourthPair_agree r.fromBCA rfl]
  show ∑ j ∈ Finset.range (p.y + 1), pointSeed (stageThree n) (fourthPair n).2 p.x j = _
  rw [sum_range_succ_ends _ (show 0 < p.y by omega)]
  let q : TriangleVertex (n + 1) := .of p.x p.y 0 (by omega)
  let q' : TriangleVertex (n + 1) := .of p.y p.x 0 (by omega)
  have hA : pointSeed (stageThree n) (fourthPair n).2 p.x 0 =
      -((∑ j ∈ Finset.range p.y, pointSeed (stageTwo n) (thirdPair n).1 p.x (j + 1)) +
        ∑ j ∈ Finset.range (p.x - 1), unitPoint n 1 (j + 1) p.y) := by
    rw [pointSeed_eq _ _ r rfl rfl]
    show stageThree n (Flip.lower (thirdPair n).1 (thirdPair n).2 r) = _
    rw [(isFlipOf_stageThree hn).lower_diagonal r rfl]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj' : j < p.x - 1 := hj
    rw [pointSeed_eq _ _ (.of p.y (p.x - 1 - j) (j + 1) (by omega)) rfl rfl]
    exact (stageTwo_lower_first hn _ (by simp only; omega)).trans
      (stageOne_lower hn _ (by simp only; omega) (Nat.succ_pos j))
  have hB : ∀ j ∈ Finset.range (p.y - 1),
      pointSeed (stageThree n) (fourthPair n).2 p.x (j + 1) =
        pointSeed (stageTwo n) (thirdPair n).1 p.x (j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    let u : TriangleVertex (n + 1) := .of p.x (j + 1) (p.y - 1 - j) (by omega)
    rw [pointSeed_eq _ _ u rfl rfl, pointSeed_eq _ _ u rfl rfl]
    exact (stageThree_lower_third_inner hn u (Nat.succ_pos j)
      (show 0 < p.y - 1 - j by omega)).trans ((unitPoint_eq 3 u.fromCAB rfl rfl).trans
        (stageTwo_initial_three hn u.fromCAB (show 0 < p.y - 1 - j by omega)).symm)
  have hC : pointSeed (stageThree n) (fourthPair n).2 p.x p.y =
      (∑ j ∈ Finset.range p.x, unitPoint n 1 (j + 1) p.y) +
        ∑ j ∈ Finset.range (p.y + 1), unitPoint n 2 j p.x := by
    rw [pointSeed_eq _ _ q rfl rfl]
    show stageThree n (Flip.lower (thirdPair n).1 (thirdPair n).2 q) = _
    rw [← lower_second_eq_lower_third q' q rfl rfl rfl]
    exact stageThree_lower_side hn q' rfl
  have hD : pointSeed (stageTwo n) (thirdPair n).1 p.x p.y =
      ∑ j ∈ Finset.range (p.y + 1), unitPoint n 2 j p.x := by
    rw [pointSeed_eq _ _ q rfl rfl]
    show stageTwo n (initialTriangle n 3 q.fromCAB) = _
    rw [initial_three_eq_lower q.fromCAB q' rfl rfl rfl,
      stageTwo_lower_first hn q' (show 0 < p.x by omega), stageOne_lower_side hn q' rfl]
  rw [hA, Finset.sum_congr rfl hB, hC,
    show Finset.range p.x = Finset.range (p.x - 1 + 1) by congr 1; omega,
    Finset.sum_range_succ (fun j => unitPoint n 1 (j + 1) p.y),
    show p.x - 1 + 1 = p.x by omega,
    show Finset.range p.y = Finset.range (p.y - 1 + 1) by congr 1; omega,
    Finset.sum_range_succ (fun j => pointSeed (stageTwo n) (thirdPair n).1 p.x (j + 1)),
    show p.y - 1 + 1 = p.y by omega, hD]
  abel

/-- The left boundary arc after the half twist. -/
theorem stageFour_zero_boundary (p : TriangleVertex (n + 1)) (hx : p.x = 0) :
    stageFour n (twistedTriangle n 0 p) =
      (∑ j ∈ Finset.range p.y, unitPoint n 0 j (p.y - j)) +
        ∑ j ∈ Finset.range (p.y + 1), unitPoint n 1 j p.z := by
  have := p.sum_eq; have := p.y_lt; have := p.z_lt
  show stageFour n (Flip.upper (secondPair n).1 (secondPair n).2 p.fromCAB) = _
  rw [stageFour_upper_second hn p.fromCAB (show 0 < p.z by omega),
    (isFlipOf_stageTwo hn).upper_side p.fromCAB hx]
  show ∑ j ∈ Finset.range (p.y + 1), pointSeed (stageOne n) (secondPair n).1 p.z j = _
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    let u : TriangleVertex (n + 1) := .of p.z j (p.y - j) (by omega)
    rw [pointSeed_eq _ _ u rfl rfl]
    exact (stageOne_initial_zero hn u.fromCAB (show 0 < p.y - j by omega)).trans
      (unitPoint_eq 0 u.fromCAB rfl rfl).symm
  · let u : TriangleVertex (n + 1) := .of p.z p.y 0 (by omega)
    rw [pointSeed_eq _ _ u rfl rfl]
    show stageOne n (initialTriangle n 0 u.fromCAB) = _
    rw [initial_zero_eq_upper u.fromCAB (.of p.y p.z 0 (by omega)) rfl rfl rfl,
      stageOne_upper_side hn _ rfl]

/-- The right boundary arc after the half twist. -/
theorem stageFour_three_boundary (p : TriangleVertex (n + 1)) (hx : p.x = 0) :
    stageFour n (twistedTriangle n 3 p) =
      (∑ j ∈ Finset.range p.y, unitPoint n 3 j (p.y - j)) +
        ∑ j ∈ Finset.range (p.y + 1), unitPoint n 2 j p.z := by
  have := p.sum_eq; have := p.y_lt; have := p.z_lt
  show stageFour n (Flip.upper (thirdPair n).1 (thirdPair n).2 p.fromCAB) = _
  rw [stageFour_upper_third hn p.fromCAB (show 0 < p.z by omega),
    (isFlipOf_stageThree hn).upper_side p.fromCAB hx]
  show ∑ j ∈ Finset.range (p.y + 1), pointSeed (stageTwo n) (thirdPair n).1 p.z j = _
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    let u : TriangleVertex (n + 1) := .of p.z j (p.y - j) (by omega)
    rw [pointSeed_eq _ _ u rfl rfl]
    exact (stageTwo_initial_three hn u.fromCAB (show 0 < p.y - j by omega)).trans
      (unitPoint_eq 3 u.fromCAB rfl rfl).symm
  · let u : TriangleVertex (n + 1) := .of p.z p.y 0 (by omega)
    let q : TriangleVertex (n + 1) := .of p.y p.z 0 (by omega)
    rw [pointSeed_eq _ _ u rfl rfl]
    show stageTwo n (initialTriangle n 3 u.fromCAB) = _
    rw [initial_three_eq_lower u.fromCAB q rfl rfl rfl,
      stageTwo_lower_first hn q (show 0 < p.z by omega), stageOne_lower_side hn q rfl]

/-- The middle arc after the half twist. -/
theorem stageFour_one_middle (p : TriangleVertex (n + 1)) (hx : p.x = 0) :
    stageFour n (twistedTriangle n 1 p) =
      -((∑ j ∈ Finset.range (p.z - 1), unitPoint n 0 (j + 1) (p.z - 1 - j)) +
        (∑ j ∈ Finset.range p.z, unitPoint n 1 (j + 1) p.y) +
        (∑ j ∈ Finset.range (p.y + 1), unitPoint n 2 j p.z) +
        ∑ j ∈ Finset.range (p.y - 1), unitPoint n 3 (p.y - 1 - j) (j + 1)) := by
  have := p.sum_eq; have := p.y_lt; have := p.z_lt
  show stageFour n (Flip.upper (fourthPair n).1 (fourthPair n).2 p.fromBCA) = _
  rw [(isFlipOf_stageFour hn).upper_diagonal p.fromBCA hx]
  show -((∑ j ∈ Finset.range p.z, pointSeed (stageThree n) (fourthPair n).1 p.y (j + 1)) +
      ∑ j ∈ Finset.range (p.y - 1),
        pointSeed (stageThree n) (fourthPair n).2 p.z (p.y - 1 - j)) = _
  have hA : ∀ j ∈ Finset.range (p.z - 1),
      pointSeed (stageThree n) (fourthPair n).1 p.y (j + 1) =
        unitPoint n 0 (j + 1) (p.z - 1 - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [pointSeed_eq _ _ (.of p.y (j + 1) (p.z - 1 - j) (by omega)) rfl rfl]
    exact stageThree_lower_second_inner hn _ (Nat.succ_pos j) (show 0 < p.z - 1 - j by omega)
  have hB : ∀ j ∈ Finset.range (p.y - 1),
      pointSeed (stageThree n) (fourthPair n).2 p.z (p.y - 1 - j) =
        unitPoint n 3 (p.y - 1 - j) (j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [pointSeed_eq _ _ (.of p.z (p.y - 1 - j) (j + 1) (by omega)) rfl rfl]
    exact stageThree_lower_third_inner hn _ (show 0 < p.y - 1 - j by omega) (Nat.succ_pos j)
  have hC : pointSeed (stageThree n) (fourthPair n).1 p.y p.z =
      (∑ j ∈ Finset.range p.z, unitPoint n 1 (j + 1) p.y) +
        ∑ j ∈ Finset.range (p.y + 1), unitPoint n 2 j p.z := by
    rw [pointSeed_eq _ _ (.of p.y p.z 0 (by omega)) rfl rfl]
    exact stageThree_lower_side hn _ rfl
  rw [show Finset.range p.z = Finset.range (p.z - 1 + 1) by congr 1; omega, Finset.sum_range_succ,
    show p.z - 1 + 1 = p.z by omega, hC, Finset.sum_congr rfl hA, Finset.sum_congr rfl hB]
  abel

end QuantumGroup.ClusterRealisation
