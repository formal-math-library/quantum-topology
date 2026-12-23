import Canon.Models.PLTorus.Header
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homeomorph.Lemmas

open Set LagrangianTorusModel

noncomputable section

namespace PLTorusModel

/-- The tent of height `1` and half-width `1/3` at `0` on `ℝ/ℤ`. -/
def circTent (s : T) : ℝ := max 0 (1 - 3 * ‖s‖)

/-- The inverse angle `ℝ/ℤ → ℝ³`: coordinate `i` is the tent at `i/3`. -/
def unangle (s : T) : Fin 3 → ℝ := fun i => circTent (s - ((((i : ℕ) : ℝ) / 3 : ℝ) : T))

/-- The inverse angle is continuous. -/
theorem continuous_unangle : Continuous unangle :=
  continuous_pi fun _ => continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_norm.comp (continuous_sub_right _))))

/-- `‖y‖ = |y|` on `ℝ/ℤ` when `|y| ≤ 1/2`. -/
theorem normT_coe_of_abs_le {y : ℝ} (h : |y| ≤ 1 / 2) : ‖(y : T)‖ = |y| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by rw [abs_one]; exact h)

/-- The tent at `t/3`, `0 ≤ t ≤ 1`, is `1 - t`. -/
theorem circTent_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : circTent ((t / 3 : ℝ) : T) = 1 - t := by
  have h : |t / 3| = t / 3 := abs_of_nonneg (by linarith [ht.1])
  rw [circTent, normT_coe_of_abs_le (by rw [h]; linarith [ht.2]), h,
    max_eq_right (by linarith [ht.2])]
  ring

/-- The tent at `(t - 1)/3`, `0 ≤ t ≤ 1`, is `t`. -/
theorem circTent_neg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    circTent (((t - 1) / 3 : ℝ) : T) = t := by
  have h : |(t - 1) / 3| = (1 - t) / 3 := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
  rw [circTent, normT_coe_of_abs_le (by rw [h]; linarith [ht.1]), h,
    max_eq_right (by linarith [ht.1])]
  ring

/-- The tent vanishes at `y` with `1/3 ≤ y ≤ 2/3`. -/
theorem circTent_far {y : ℝ} (h1 : 1 / 3 ≤ y) (h2 : y ≤ 2 / 3) : circTent (y : T) = 0 := by
  rw [circTent, max_eq_left]
  rcases le_or_gt y (1 / 2) with h | h
  · rw [normT_coe_of_abs_le (by rw [abs_of_nonneg (by linarith)]; linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · have e : (y : T) = ((y - 1 : ℝ) : T) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [e, normT_coe_of_abs_le (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith)]
    linarith

/-- The tent is `1`-periodic. -/
theorem circTent_add_one (z : ℝ) : circTent ((z + 1 : ℝ) : T) = circTent (z : T) := by
  rw [AddCircle.coe_add_period]

/-- On the third `[j/3, (j+1)/3]` of the circle the inverse angle is the edge `e_j → e_{j+1}`. -/
theorem unangle_param (j : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    unangle (((((j : ℕ) : ℝ) + t) / 3 : ℝ) : T) =
      AffineMap.lineMap (Pi.single j 1 : Fin 3 → ℝ) (Pi.single (j + 1) 1) t := by
  funext i
  rw [unangle, ← AddCircle.coe_sub, AffineMap.lineMap_apply_module]
  fin_cases j <;> fin_cases i
  all_goals simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceAdd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ne_eq, Pi.single_eq_same, Pi.single_eq_of_ne, Fin.reduceEq,
    not_false_eq_true, mul_one, mul_zero, add_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  · rw [show t / 3 - 0 / 3 = t / 3 by ring]; exact circTent_pos ht
  · rw [show t / 3 - 1 / 3 = (t - 1) / 3 by ring]; exact circTent_neg ht
  · rw [← circTent_add_one]; exact circTent_far (by linarith [ht.1]) (by linarith [ht.2])
  · exact circTent_far (by linarith [ht.1]) (by linarith [ht.2])
  · rw [show (1 + t) / 3 - 1 / 3 = t / 3 by ring]; exact circTent_pos ht
  · rw [show (1 + t) / 3 - 2 / 3 = (t - 1) / 3 by ring]; exact circTent_neg ht
  · rw [show (2 + t) / 3 - 0 / 3 = (t - 1) / 3 + 1 by ring, circTent_add_one]
    exact circTent_neg ht
  · exact circTent_far (by linarith [ht.1]) (by linarith [ht.2])
  · rw [show (2 + t) / 3 - 2 / 3 = t / 3 by ring]; exact circTent_pos ht

/-- Reals differing by an integer have the same image in `ℝ/ℤ`. -/
theorem coeT_eq_of_eq_add_int {a b : ℝ} (n : ℤ) (h : a = b + n) : (a : T) = b := by
  rw [h, AddCircle.coe_add,
    (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := (n : ℝ))).2 ⟨n, by rw [zsmul_eq_mul, mul_one]⟩,
    add_zero]

/-- Every point of `ℝ/ℤ` is `(j + t)/3` with `j ∈ {0, 1, 2}` and `0 ≤ t ≤ 1`. -/
theorem exists_angle_param (s : T) :
    ∃ (j : Fin 3) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ s = (((((j : ℕ) : ℝ) + t) / 3 : ℝ) : T) := by
  induction s using QuotientAddGroup.induction_on with
  | H y =>
    have h0 : 0 ≤ 3 * Int.fract y := by linarith [Int.fract_nonneg y]
    have hk : ⌊3 * Int.fract y⌋₊ < 3 :=
      (Nat.floor_lt h0).2 (by push_cast; linarith [Int.fract_lt_one y])
    refine ⟨⟨_, hk⟩, 3 * Int.fract y - ⌊3 * Int.fract y⌋₊,
      ⟨by linarith [Nat.floor_le h0], by linarith [Nat.lt_floor_add_one (3 * Int.fract y)]⟩, ?_⟩
    exact coeT_eq_of_eq_add_int ⌊y⌋ (by linarith [Int.fract_add_floor y])

/-- The point `(1 - t) e_j + t e_{j+1}`, `0 ≤ t ≤ 1`, lies on `∂Δ²`. -/
theorem lineMap_mem_circ (j : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (Pi.single j 1 : Fin 3 → ℝ) (Pi.single (j + 1) 1) t ∈
      stdSimplex ℝ (Fin 3) ∧
    ∃ i, AffineMap.lineMap (Pi.single j 1 : Fin 3 → ℝ) (Pi.single (j + 1) 1) t i = 0 := by
  rw [AffineMap.lineMap_apply_module]
  refine ⟨⟨fun i => ?_, ?_⟩, j + 2, ?_⟩ <;> fin_cases j
  all_goals try fin_cases i
  all_goals simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceFinMk, Fin.reduceAdd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, ne_eq, Pi.single_eq_same, Pi.single_eq_of_ne,
    Fin.reduceEq, not_false_eq_true, mul_one, mul_zero, add_zero, zero_add, le_refl]
  all_goals linarith [ht.1, ht.2]

/-- Every point of `∂Δ²` lies on an edge `e_j → e_{j+1}`. -/
theorem exists_edge (x : Circ) : ∃ (j : Fin 3) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
    x.1 = AffineMap.lineMap (Pi.single j 1 : Fin 3 → ℝ) (Pi.single (j + 1) 1) t := by
  obtain ⟨⟨hnn, hsum⟩, k, hk⟩ := x.2
  rw [Fin.sum_univ_three] at hsum
  fin_cases k <;> simp only [Fin.isValue, Fin.reduceFinMk] at hk
  · refine ⟨1, x.1 2, ⟨hnn 2, by linarith [hnn 1]⟩, ?_⟩
    funext i
    rw [AffineMap.lineMap_apply_module]
    fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceAdd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ne_eq, Pi.single_eq_same, Pi.single_eq_of_ne, Fin.reduceEq,
      not_false_eq_true, mul_one, mul_zero, add_zero, zero_add] <;> linarith
  · refine ⟨2, x.1 0, ⟨hnn 0, by linarith [hnn 2]⟩, ?_⟩
    funext i
    rw [AffineMap.lineMap_apply_module]
    fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceAdd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ne_eq, Pi.single_eq_same, Pi.single_eq_of_ne, Fin.reduceEq,
      not_false_eq_true, mul_one, mul_zero, add_zero, zero_add] <;> linarith
  · refine ⟨0, x.1 1, ⟨hnn 1, by linarith [hnn 0]⟩, ?_⟩
    funext i
    rw [AffineMap.lineMap_apply_module]
    fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ne_eq, Pi.single_eq_same, Pi.single_eq_of_ne, Fin.reduceEq,
      not_false_eq_true, mul_one, mul_zero, add_zero, zero_add] <;> linarith

/-- A point on two edges gives the same angle from both (the vertices `e_1, e_2, e_0` sit at
`1/3, 2/3, 1 = 0`). -/
theorem angle_wd (j j' : Fin 3) {t t' : ℝ}
    (h : AffineMap.lineMap (Pi.single j 1 : Fin 3 → ℝ) (Pi.single (j + 1) 1) t =
      AffineMap.lineMap (Pi.single j' 1 : Fin 3 → ℝ) (Pi.single (j' + 1) 1) t') :
    (((((j : ℕ) : ℝ) + t) / 3 : ℝ) : T) = (((((j' : ℕ) : ℝ) + t') / 3 : ℝ) : T) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at h0 h1 h2
  fin_cases j <;> fin_cases j'
  all_goals simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceAdd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ne_eq, Pi.single_eq_same, Pi.single_eq_of_ne, Fin.reduceEq,
    not_false_eq_true, mul_one, mul_zero, add_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at h0 h1 h2 ⊢
  all_goals first
    | exact coeT_eq_of_eq_add_int 0 (by push_cast; linarith)
    | exact coeT_eq_of_eq_add_int 1 (by push_cast; linarith)
    | exact coeT_eq_of_eq_add_int (-1) (by push_cast; linarith)

/-- The inverse angle lands in `∂Δ²`. -/
theorem unangle_mem (s : T) : unangle s ∈ stdSimplex ℝ (Fin 3) ∧ ∃ i, unangle s i = 0 := by
  obtain ⟨j, t, ht, rfl⟩ := exists_angle_param s
  rw [unangle_param j ht]
  exact lineMap_mem_circ j ht

/-- The inverse angle as a map `ℝ/ℤ → ∂Δ²`. -/
def unangleCirc (s : T) : Circ := ⟨unangle s, unangle_mem s⟩

/-- The inverse angle is a bijection `ℝ/ℤ → ∂Δ²`. -/
theorem unangleCirc_bijective : Function.Bijective unangleCirc := by
  refine ⟨fun s s' h => ?_, fun x => ?_⟩
  · obtain ⟨j, t, ht, rfl⟩ := exists_angle_param s
    obtain ⟨j', t', ht', rfl⟩ := exists_angle_param s'
    have h' : unangle (((((j : ℕ) : ℝ) + t) / 3 : ℝ) : T) =
        unangle (((((j' : ℕ) : ℝ) + t') / 3 : ℝ) : T) := congrArg Subtype.val h
    rw [unangle_param j ht, unangle_param j' ht'] at h'
    exact angle_wd j j' h'
  · obtain ⟨j, t, ht, hx⟩ := exists_edge x
    exact ⟨_, Subtype.ext ((unangle_param j ht).trans hx.symm)⟩

/-- The angle `∂Δ² ≃ₜ ℝ/ℤ`: the inverse of the continuous bijection `unangleCirc` from the
compact `ℝ/ℤ` to the Hausdorff `∂Δ²`. -/
def circAngle : Circ ≃ₜ T :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ unangleCirc_bijective)
    (continuous_unangle.subtype_mk _)).symm

/-- `circAngle` runs affinely from `j/3` to `(j+1)/3` on the edge `e_j → e_{j+1}`. -/
theorem isAngle_circAngle : IsAngle circAngle := by
  intro j t x ht hx
  rw [circAngle, Homeomorph.symm_apply_eq]
  exact Subtype.ext (hx.trans (unangle_param j ht).symm)

/-- The circle `∂Δ²` is the circle `ℝ/ℤ`, by the angle. -/
theorem circleGoal : CircleGoal := ⟨circAngle, isAngle_circAngle⟩

end PLTorusModel
