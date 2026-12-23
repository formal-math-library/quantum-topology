import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FourFourFourTwo
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSwap
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The pair of graphs `2D2` is rigid

The principal graph is a chain to depth two, two vertices at depth three, four at depth four and
one at depth five over the two middle ones; duality exchanges two of the vertices of depth four.
The dual graph is a chain to depth two, two vertices at depth three with a common successor and a
path from it to depth six. The index is `3 + √5`. A gauge makes nineteen values positive and the
unitarity relations give the others, which are real.

## Main definitions

* `FarTopology.Subfactor.twoDTwoGraded`, `FarTopology.Subfactor.twoDTwoDualGraded`: the square and
  that of the dual pair.

## Main results

* `FarTopology.Subfactor.twoDTwo_gaugeEq`: two biunitary families differ by a gauge.
* `FarTopology.Subfactor.twoDTwoGraded_isomorphic`,
  `FarTopology.Subfactor.twoDTwoDualGraded_isomorphic`: the uniqueness.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

/-- The inverse `φ - 1` of the golden ratio. -/
def twoDTwoInv : ℝ := Real.goldenRatio - 1

/-- The absolute value of the largest entry at the vertices of depth three. -/
def twoDTwoRoot : ℝ := √twoDTwoInv

/-- The absolute value off the diagonal in the blocks at depth four. -/
def twoDTwoEdge : ℝ := √2 * twoDTwoInv

/-- The relations among the numbers. -/
theorem twoDTwo_relations :
    0 < twoDTwoInv ∧ twoDTwoInv ^ 2 + twoDTwoInv = 1 ∧ q4442Side = 3 + 2 * twoDTwoInv ∧
    q4442Modulus ^ 2 = 2 * (1 + twoDTwoInv) ^ 2 ∧ twoDTwoRoot ^ 2 = twoDTwoInv ∧
    0 < twoDTwoRoot ∧ twoDTwoEdge ^ 2 = 2 * twoDTwoInv ^ 2 ∧ 0 < twoDTwoEdge := by
  have h0 : 0 < twoDTwoInv := sub_pos.2 Real.one_lt_goldenRatio
  have h1 : twoDTwoInv ^ 2 + twoDTwoInv = 1 := by
    unfold twoDTwoInv
    linear_combination Real.goldenRatio_sq
  have h2 : q4442Side = 3 + 2 * twoDTwoInv := by
    unfold q4442Side twoDTwoInv Real.goldenRatio
    ring
  obtain ⟨-, -, -, hd, -⟩ := q4442_relations
  refine ⟨h0, h1, h2, by linear_combination hd + h2 - 2 * h1, Real.sq_sqrt h0.le,
    Real.sqrt_pos.2 h0, ?_, mul_pos (Real.sqrt_pos.2 two_pos) h0⟩
  rw [twoDTwoEdge, mul_pow, Real.sq_sqrt two_pos.le]

/-- The edges of the larger graph. -/
def twoDTwoTop : Fin 6 → Fin 4 → Bool := fun x y =>
  (![[0], [0, 1, 2], [1], [1, 3], [2, 3], [2]] x : List (Fin 4)).contains y

/-- The same edges after duality, which exchanges the two univalent vertices of depth four. -/
def twoDTwoLeft : Fin 6 → Fin 4 → Bool := fun x z =>
  (![[0], [0, 1, 2], [2], [1, 3], [2, 3], [1]] x : List (Fin 4)).contains z

/-- The edges of the smaller graph. -/
def twoDTwoBottom : Fin 4 → Fin 4 → Bool := fun u z =>
  (![[0], [0, 1, 2], [1, 2, 3], [3]] u : List (Fin 4)).contains z

/-- The square with depths and bases. -/
abbrev twoDTwoGraded : GradedSquare (Fin 6) (Fin 4) (Fin 4) (Fin 4) where
  top := twoDTwoTop
  left := twoDTwoLeft
  right y u := twoDTwoBottom u y
  bottom z u := twoDTwoBottom u z
  wX := ![1, q4442Side, 1 + twoDTwoInv, 2 + twoDTwoInv, 2 + twoDTwoInv, 1 + twoDTwoInv]
  wY := ![q4442Modulus, q4442Modulus * (1 + twoDTwoInv), q4442Modulus * (1 + twoDTwoInv),
    q4442Modulus]
  wZ := ![q4442Modulus, q4442Modulus * (1 + twoDTwoInv), q4442Modulus * (1 + twoDTwoInv),
    q4442Modulus]
  wU := ![1, q4442Side, q4442Side, 1]
  dX := ![0, 2, 4, 4, 4, 4]
  dY := ![1, 3, 3, 5]
  dZ := ![1, 3, 3, 5]
  dU := ![0, 2, 4, 6]
  x₀ := 0
  u₀ := 0
  dX_base := rfl
  dU_base := rfl
  even_dX := by decide
  odd_dY := by decide
  odd_dZ := by decide
  even_dU := by decide
  dist_top := by decide
  dist_bottom := by decide
  dist_left := by decide
  dist_right := by decide
  wX_pos x := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    obtain ⟨hP, -⟩ := q4442_relations
    fin_cases x <;> simp <;> linarith
  wY_pos y := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    obtain ⟨-, hd, -⟩ := q4442_relations
    have := mul_pos hd (show 0 < 1 + twoDTwoInv by linarith)
    fin_cases y <;> simp <;> linarith
  wZ_pos z := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    obtain ⟨-, hd, -⟩ := q4442_relations
    have := mul_pos hd (show 0 < 1 + twoDTwoInv by linarith)
    fin_cases z <;> simp <;> linarith
  wU_pos u := by
    obtain ⟨hP, -⟩ := q4442_relations
    fin_cases u <;> simp <;> linarith

/-- The square of the dual pair, with the smaller graph as principal graph. -/
abbrev twoDTwoDualGraded : GradedSquare (Fin 4) (Fin 4) (Fin 4) (Fin 6) :=
  twoDTwoGraded.swap (by decide) (by decide)

/-- Nineteen cells, each with an edge that is on none of the later ones. -/
def twoDTwoTree : List ((Fin 6 × Fin 4 × Fin 4 × Fin 4) × Edge (Fin 6) (Fin 4) (Fin 4) (Fin 4)) :=
  [((0, 1, 0, 0), .inr (.inr (0, 1))),
    ((0, 0, 0, 0), .inl (.inl (0, 0))),
    ((1, 0, 0, 0), .inl (.inl (1, 0))),
    ((3, 1, 1, 1), .inl (.inl (3, 1))),
    ((2, 1, 2, 1), .inr (.inr (1, 1))),
    ((2, 2, 2, 1), .inl (.inl (2, 1))),
    ((4, 1, 2, 2), .inl (.inr (2, 1))),
    ((5, 1, 1, 2), .inl (.inr (1, 1))),
    ((5, 2, 1, 2), .inl (.inl (5, 2))),
    ((3, 3, 3, 3), .inr (.inl (3, 3))),
    ((4, 3, 3, 3), .inl (.inr (3, 3))),
    ((4, 2, 3, 2), .inl (.inr (3, 2))),
    ((4, 2, 2, 2), .inl (.inl (4, 2))),
    ((1, 2, 1, 2), .inr (.inr (2, 2))),
    ((3, 2, 1, 3), .inl (.inl (3, 3))),
    ((4, 2, 2, 3), .inl (.inl (4, 3))),
    ((1, 2, 2, 1), .inl (.inr (2, 2))),
    ((1, 1, 0, 2), .inl (.inl (1, 2))),
    ((1, 2, 1, 1), .inl (.inl (1, 1)))]

/-- The normal form of the values. -/
def twoDTwoValues : List ((Fin 6 × Fin 4 × Fin 4 × Fin 4) × ℂ) :=
  let i : ℂ := twoDTwoInv
  let r : ℂ := twoDTwoRoot
  let f : ℂ := twoDTwoEdge
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((1, 0, 0, 0), 1), ((1, 1, 0, 0), -i ^ 3),
    ((1, 1, 0, 1), f * r), ((1, 1, 0, 2), f * r), ((1, 1, 1, 0), -(f * r)),
    ((1, 1, 1, 1), i ^ 2), ((1, 1, 1, 2), -i), ((1, 1, 2, 0), -(f * r)), ((1, 1, 2, 1), -i),
    ((1, 1, 2, 2), i ^ 2), ((1, 2, 1, 1), r), ((1, 2, 1, 2), i), ((1, 2, 2, 1), i),
    ((1, 2, 2, 2), -r)] ++
  [((2, 1, 2, 1), 1), ((2, 2, 2, 1), 1), ((3, 1, 1, 1), 1), ((3, 2, 1, 1), -(r * i)),
    ((3, 2, 1, 3), f), ((3, 2, 3, 1), f), ((3, 2, 3, 3), r * i), ((3, 3, 3, 3), 1),
    ((4, 1, 2, 2), 1), ((4, 2, 2, 2), r * i), ((4, 2, 2, 3), f), ((4, 2, 3, 2), f),
    ((4, 2, 3, 3), -(r * i)), ((4, 3, 3, 3), 1), ((5, 1, 1, 2), 1), ((5, 2, 1, 2), 1)]

variable {W : Cells (Fin 6) (Fin 4) (Fin 4) (Fin 4)}

/-- The absolute values in the blocks at depth four and at the branches. -/
private theorem twoDTwo_norms (hW : twoDTwoGraded.toSquare.IsBiunitary W) :
    (‖W 3 2 1 3‖ = twoDTwoEdge ∧ ‖W 4 2 2 3‖ = twoDTwoEdge ∧ ‖W 4 2 3 2‖ = twoDTwoEdge ∧
      ‖W 4 2 2 2‖ = twoDTwoRoot * twoDTwoInv) ∧
    (‖W 1 2 1 1‖ = twoDTwoRoot ∧ ‖W 1 2 1 2‖ = twoDTwoInv ∧ ‖W 1 2 2 1‖ = twoDTwoInv) ∧
    ‖W 1 1 0 1‖ = twoDTwoEdge * twoDTwoRoot ∧ ‖W 1 1 0 2‖ = twoDTwoEdge * twoDTwoRoot ∧
      ‖W 1 1 1 1‖ = twoDTwoInv ^ 2 := by
  obtain ⟨hi, hi2, hP, hd2, hr2, hr, hf2, hf⟩ := twoDTwo_relations
  have hP0 : 0 < 3 + 2 * twoDTwoInv := by linarith
  have h20 : 0 < 2 + twoDTwoInv := by linarith
  have n1 : ∀ {x u z y}, twoDTwoGraded.left x z = true → twoDTwoGraded.bottom z u = true →
      (∀ y', twoDTwoGraded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have four : ∀ x z y, (x, z, y) ∈ ([(3, 1, 3), (4, 2, 3), (4, 3, 2)] :
      List (Fin 6 × Fin 4 × Fin 4)) → ‖W x 2 z y‖ ^ 2 = 2 * twoDTwoInv ^ 2 := by
    intro x z y h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    have h' := hW.sum_norm_sq_X z y 2
      (by rcases h with h | h | h <;> simp [h] <;> decide)
      (by rcases h with h | h | h <;> simp [h] <;> decide)
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, hP] at h' <;>
      field_simp at h' <;>
      refine mul_left_cancel₀ (mul_pos h20 hP0).ne' ?_ <;>
      grind
  have low : ∀ x z, (x, z) ∈ ([(3, 1), (4, 2)] : List (Fin 6 × Fin 4)) →
      ‖W x 2 z z‖ ^ 2 = twoDTwoInv ^ 3 := by
    intro x z h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    have h' := hW.sum_norm_sq_Y x 2 z
      (by rcases h with h | h <;> simp [h] <;> decide)
      (by rcases h with h | h <;> simp [h] <;> decide)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, four 3 1 3 (by simp)] at h'
      grind
    · simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, four 4 2 3 (by simp)] at h'
      grind
  have a : ‖W 1 2 1 1‖ ^ 2 = twoDTwoInv := by
    have h := hW.sum_norm_sq_X 1 1 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, hP, low 3 1 (by simp)] at h
    field_simp at h
    refine mul_left_cancel₀ (mul_pos hP0 hP0).ne' ?_
    grind
  have b : ‖W 1 2 1 2‖ ^ 2 = twoDTwoInv ^ 2 := by
    have h := hW.sum_norm_sq_Y 1 2 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, a] at h
    linear_combination h - hi2
  have c : ‖W 1 2 2 1‖ ^ 2 = twoDTwoInv ^ 2 := by
    have h := hW.sum_norm_sq_Z 1 2 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, a] at h
    linear_combination h - hi2
  have base : ∀ y, y = 1 ∨ y = 2 → ‖W 1 1 0 y‖ ^ 2 = 2 * twoDTwoInv ^ 3 := by
    intro y hy
    have h' := hW.sum_norm_sq_X 0 y 1
      (by rcases hy with rfl | rfl <;> decide) (by rcases hy with rfl | rfl <;> decide)
    rcases hy with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, hP] at h' <;>
      field_simp at h' <;>
      refine mul_left_cancel₀ (mul_pos hP0 hP0).ne' ?_ <;>
      grind
  have m : ‖W 1 1 1 1‖ ^ 2 = twoDTwoInv ^ 4 := by
    have a3111 : ‖W 3 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
    have h := hW.sum_norm_sq_X 1 1 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, hP, a3111] at h
    field_simp at h
    refine mul_left_cancel₀ (mul_pos hP0 hP0).ne' ?_
    grind
  exact ⟨⟨norm_eq_of_sq_eq hf.le (by rw [hf2]; exact four 3 1 3 (by simp)),
      norm_eq_of_sq_eq hf.le (by rw [hf2]; exact four 4 2 3 (by simp)),
      norm_eq_of_sq_eq hf.le (by rw [hf2]; exact four 4 3 2 (by simp)),
      norm_eq_of_sq_eq (by positivity) (by rw [low 4 2 (by simp), mul_pow, hr2]; ring)⟩,
    ⟨norm_eq_of_sq_eq hr.le (by rw [hr2, a]), norm_eq_of_sq_eq hi.le b,
      norm_eq_of_sq_eq hi.le c⟩,
    norm_eq_of_sq_eq (by positivity) (by rw [base 1 (.inl rfl), mul_pow, hf2, hr2]; ring),
    norm_eq_of_sq_eq (by positivity) (by rw [base 2 (.inr rfl), mul_pow, hf2, hr2]; ring),
    norm_eq_of_sq_eq (by positivity) (by rw [m]; ring)⟩

/-- The values on `twoDTwoTree`. -/
private theorem twoDTwo_tree_values (hW : twoDTwoGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ twoDTwoTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (W 0 0 0 0 = 1 ∧ W 0 1 0 0 = 1 ∧ W 1 0 0 0 = 1 ∧ W 2 1 2 1 = 1 ∧ W 2 2 2 1 = 1 ∧
      W 3 1 1 1 = 1 ∧ W 4 1 2 2 = 1 ∧ W 5 1 1 2 = 1 ∧ W 5 2 1 2 = 1 ∧ W 3 3 3 3 = 1 ∧
      W 4 3 3 3 = 1) ∧
    W 3 2 1 3 = twoDTwoEdge ∧ W 4 2 2 3 = twoDTwoEdge ∧ W 4 2 3 2 = twoDTwoEdge ∧
      W 4 2 2 2 = twoDTwoRoot * twoDTwoInv ∧ W 1 2 1 1 = twoDTwoRoot ∧ W 1 2 1 2 = twoDTwoInv ∧
      W 1 2 2 1 = twoDTwoInv ∧ W 1 1 0 2 = twoDTwoEdge * twoDTwoRoot := by
  obtain ⟨⟨e1, e2, e3, e4⟩, ⟨e5, e6, e7⟩, -, e9, -⟩ := twoDTwo_norms hW
  have n1 : ∀ {x u z y}, twoDTwoGraded.left x z = true → twoDTwoGraded.bottom z u = true →
      (∀ y', twoDTwoGraded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0100 : ‖W 0 1 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1000 : ‖W 1 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2121 : ‖W 2 1 2 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2221 : ‖W 2 2 2 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3111 : ‖W 3 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4122 : ‖W 4 1 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5112 : ‖W 5 1 1 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5212 : ‖W 5 2 1 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3333 : ‖W 3 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4333 : ‖W 4 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  simp only [twoDTwoTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, a0000, a0100, a1000, a2121, a2221, a3111, a4122, a5112, a5212, a3333,
    a4333, e1, e2, e3, e4, e5, e6, e7, e9, Complex.ofReal_one, Complex.ofReal_mul] at hn
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19⟩ :=
    hn
  exact ⟨⟨t2, t1, t3, t5, t6, t4, t7, t8, t9, t10, t11⟩, t15, t16, t12, t13, t19, t14, t17, t18⟩

/-- **A normal family has the values `twoDTwoValues`.** -/
theorem twoDTwo_eq_values (hW : twoDTwoGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ twoDTwoTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    ∀ p ∈ twoDTwoValues, W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨⟨t0000, t0100, t1000, t2121, t2221, t3111, t4122, t5112, t5212, t3333, t4333⟩, t3213,
    t4223, t4232, t4222, t1211, t1212, t1221, t1102⟩ := twoDTwo_tree_values hW hn
  obtain ⟨-, -, e1101, -, e1111⟩ := twoDTwo_norms hW
  obtain ⟨hi, hi2, hP, hd2, hr2, hr, hf2, hf⟩ := twoDTwo_relations
  have hic : (twoDTwoInv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hi.ne'
  have hrc : (twoDTwoRoot : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hfc : (twoDTwoEdge : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hf.ne'
  have hPc : (3 : ℂ) + 2 * twoDTwoInv ≠ 0 := by
    rw [show (3 : ℂ) + 2 * twoDTwoInv = ((3 + 2 * twoDTwoInv : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_ne_zero]
    linarith
  have h2c : (2 : ℂ) + twoDTwoInv ≠ 0 := by
    rw [show (2 : ℂ) + twoDTwoInv = ((2 + twoDTwoInv : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_ne_zero]
    linarith
  have hi2c : (twoDTwoInv : ℂ) ^ 2 + twoDTwoInv = 1 := by exact_mod_cast hi2
  have hr2c : (twoDTwoRoot : ℂ) ^ 2 = twoDTwoInv := by exact_mod_cast hr2
  have hf2c : (twoDTwoEdge : ℂ) ^ 2 = 2 * twoDTwoInv ^ 2 := by exact_mod_cast hf2
  have hP3 : ((3 : ℂ) + 2 * twoDTwoInv) * twoDTwoInv ^ 3 = 1 := by
    linear_combination (2 * (twoDTwoInv : ℂ) ^ 2 + twoDTwoInv + 1) * hi2c
  have v1100 : W 1 1 0 0 = -(twoDTwoInv : ℂ) ^ 3 := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, t0000, t1000, t0100, hP] at h
    exact mul_left_cancel₀ hPc (by linear_combination h + hP3)
  have v1222 : W 1 2 2 2 = -(twoDTwoRoot : ℂ) := by
    have h := hW.sum_Y 1 2 2 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, t1221, t1211, t1212] at h
    exact mul_left_cancel₀ hic (by linear_combination h)
  have v4233 : W 4 2 3 3 = -((twoDTwoRoot : ℂ) * twoDTwoInv) := by
    have h := hW.sum_Y 4 2 3 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, t4232, t4222, t4223] at h
    exact mul_left_cancel₀ hfc (by linear_combination h)
  have v1112 : W 1 1 1 2 = -(twoDTwoInv : ℂ) := by
    have h := hW.sum_X 1 2 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t5112, t5212, t1212, hP] at h
    exact mul_left_cancel₀ (mul_ne_zero hPc hic)
      (by linear_combination h + (2 * twoDTwoInv + 1) * hi2c)
  have v1121 : W 1 1 2 1 = -(twoDTwoInv : ℂ) := by
    have h := hW.sum_X 2 1 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t2121, t2221, t1221, hP] at h
    exact mul_left_cancel₀ (mul_ne_zero hPc hic)
      (by linear_combination h + (2 * twoDTwoInv + 1) * hi2c)
  have v1122 : W 1 1 2 2 = (twoDTwoInv : ℂ) ^ 2 := by
    have h := hW.sum_X 2 2 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t4122, t4222, v1222, hP] at h
    refine mul_left_cancel₀ (mul_ne_zero hPc hrc) ?_
    grind
  have v3233 : W 3 2 3 3 = (twoDTwoRoot : ℂ) * twoDTwoInv := by
    have h := hW.sum_X 3 3 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t3333, t4333, v4233] at h
    exact mul_left_cancel₀ h2c (by linear_combination h)
  have e1 : (twoDTwoEdge * twoDTwoRoot) ^ 2 = 2 * twoDTwoInv ^ 3 := by
    rw [mul_pow, hf2, hr2]; ring
  have rel : (twoDTwoInv : ℂ) * W 1 1 1 1 =
      (twoDTwoEdge : ℂ) * twoDTwoRoot * W 1 1 0 1 - (twoDTwoInv : ℂ) ^ 3 := by
    have h := hW.sum_Z 1 1 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, t1102, v1112, v1121, v1122] at h
    linear_combination -h
  have v1101 : W 1 1 0 1 = (twoDTwoEdge : ℂ) * twoDTwoRoot := by
    have hq : 0 < twoDTwoEdge * twoDTwoRoot := mul_pos hf hr
    have hre : (W 1 1 0 1).re * (W 1 1 0 1).re + (W 1 1 0 1).im * (W 1 1 0 1).im =
        2 * twoDTwoInv ^ 3 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, e1101, e1]
    have h' := congrArg Complex.normSq rel
    rw [map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (W 1 1 1 1), e1111,
      Complex.normSq_apply, ← Complex.ofReal_mul, ← Complex.ofReal_pow] at h'
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h'
    have h1 : (W 1 1 0 1).re = twoDTwoEdge * twoDTwoRoot := by
      refine mul_left_cancel₀ (mul_pos hq (pow_pos hi 3)).ne' ?_
      linear_combination h' / 2 + (twoDTwoEdge * twoDTwoRoot) ^ 2 / 2 * hre
    have h2 : (W 1 1 0 1).im = 0 := by
      rw [h1] at hre
      exact mul_self_eq_zero.1 (by linear_combination hre - e1)
    exact Complex.ext (by simp [h1]) (by simp [h2])
  have v1111 : W 1 1 1 1 = (twoDTwoInv : ℂ) ^ 2 := by
    refine mul_left_cancel₀ hic ?_
    rw [rel, v1101]
    grind
  have v1120 : W 1 1 2 0 = -((twoDTwoEdge : ℂ) * twoDTwoRoot) := by
    have h := hW.sum_Y 1 1 2 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, v1100, v1101, t1102, v1121, v1122,
      map_pow] at h
    refine mul_left_cancel₀ (pow_ne_zero 3 hic) ?_
    grind
  have v1110 : W 1 1 1 0 = -((twoDTwoEdge : ℂ) * twoDTwoRoot) := by
    have h := hW.sum_Z 1 1 0 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, v1100, t1102, v1112, v1120, v1122] at h
    refine mul_left_cancel₀ hic ?_
    grind
  have v3211 : W 3 2 1 1 = -((twoDTwoRoot : ℂ) * twoDTwoInv) := by
    have h := hW.sum_X 1 1 2 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t3111, t1211, v1111, hP] at h
    refine mul_left_cancel₀ h2c ?_
    grind
  have v3231 : W 3 2 3 1 = (twoDTwoEdge : ℂ) := by
    have h := hW.sum_Y 3 2 3 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, v3211, v3233, t3213] at h
    exact mul_left_cancel₀ (mul_ne_zero hrc hic) (by linear_combination -h)
  simp only [twoDTwoValues, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨t0000, t0100, t1000, v1100, v1101, t1102, v1110, v1111, v1112, v1120, v1121, v1122, t1211,
    t1212, t1221, v1222, t2121, t2221, t3111, v3211, t3213, v3231, v3233, t3333, t4122, t4222,
    t4223, t4232, v4233, t4333, t5112, t5212⟩

/-- **Two biunitary families differ by a gauge.** -/
theorem twoDTwo_gaugeEq {W' : Cells (Fin 6) (Fin 4) (Fin 4) (Fin 4)}
    (hW : twoDTwoGraded.toSquare.IsBiunitary W) (hW' : twoDTwoGraded.toSquare.IsBiunitary W') :
    GaugeEq W W' := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W twoDTwoTree (by decide +kernel) (by decide +kernel)
  obtain ⟨g', hg'⟩ := exists_act_eq_norm W' twoDTwoTree (by decide +kernel) (by decide +kernel)
  have hv := twoDTwo_eq_values (hW.act g) fun p hp => by rw [hg p hp]; simp
  have hv' := twoDTwo_eq_values (hW'.act g') fun p hp => by rw [hg' p hp]; simp
  refine GaugeEq.trans ⟨g, ?_⟩ (GaugeEq.symm ⟨g', rfl⟩)
  refine (hW.act g).ext_mem (hW'.act g') (twoDTwoValues.map Prod.fst) ?_
    (List.forall_mem_map.2 fun p hp => (hv p hp).trans (hv' p hp).symm)
  rw [show twoDTwoValues.map Prod.fst =
    [(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 0, 2),
      (1, 1, 1, 0), (1, 1, 1, 1), (1, 1, 1, 2), (1, 1, 2, 0), (1, 1, 2, 1), (1, 1, 2, 2),
      (1, 2, 1, 1), (1, 2, 1, 2), (1, 2, 2, 1), (1, 2, 2, 2), (2, 1, 2, 1), (2, 2, 2, 1),
      (3, 1, 1, 1), (3, 2, 1, 1), (3, 2, 1, 3), (3, 2, 3, 1), (3, 2, 3, 3), (3, 3, 3, 3),
      (4, 1, 2, 2), (4, 2, 2, 2), (4, 2, 2, 3), (4, 2, 3, 2), (4, 2, 3, 3), (4, 3, 3, 3),
      (5, 1, 1, 2), (5, 2, 1, 2)] from rfl]
  decide +kernel

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] [Ring 𝔅]
  [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- **Uniqueness for `2D2`.** Two λ-lattices of one modulus whose graphs are matched with the
square are isomorphic. -/
theorem twoDTwoGraded_isomorphic (hd : L.modulus = L'.modulus)
    {f : twoDTwoGraded.topShape.V ≃ L.PrincipalVertex}
    {g : twoDTwoGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : twoDTwoGraded.topShape.V ≃ L'.PrincipalVertex}
    {g' : twoDTwoGraded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L twoDTwoGraded.topShape twoDTwoGraded.bottomShape
      twoDTwoGraded.sideShape f g)
    (h' : IsShapeMatching L' twoDTwoGraded.topShape twoDTwoGraded.bottomShape
      twoDTwoGraded.sideShape f' g') : L.Isomorphic L' :=
  twoDTwoGraded.isomorphic_of_isShapeMatching hd (by decide)
    (fun _ _ hW hW' => twoDTwoGraded.exists_symmetry_gaugeEq (twoDTwo_gaugeEq hW hW')) h h'

/-- **Uniqueness for the dual of `2D2`.** Two λ-lattices of one modulus whose graphs are matched
with the exchanged square are isomorphic. -/
theorem twoDTwoDualGraded_isomorphic (hd : L.modulus = L'.modulus)
    {f : twoDTwoDualGraded.topShape.V ≃ L.PrincipalVertex}
    {g : twoDTwoDualGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : twoDTwoDualGraded.topShape.V ≃ L'.PrincipalVertex}
    {g' : twoDTwoDualGraded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L twoDTwoDualGraded.topShape twoDTwoDualGraded.bottomShape
      twoDTwoDualGraded.sideShape f g)
    (h' : IsShapeMatching L' twoDTwoDualGraded.topShape twoDTwoDualGraded.bottomShape
      twoDTwoDualGraded.sideShape f' g') : L.Isomorphic L' :=
  twoDTwoDualGraded.isomorphic_of_isShapeMatching hd (by decide)
    (fun _ _ => twoDTwoGraded.rigid_swap fun _ _ hW hW' =>
      twoDTwoGraded.exists_symmetry_gaugeEq (twoDTwo_gaugeEq hW hW')) h h'

end FarTopology.Subfactor

end
