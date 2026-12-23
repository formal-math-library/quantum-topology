import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FourFourFourTwoCorner
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Rigidity
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSymmetry
import Mathlib.Tactic.Linarith

/-!
# The pair of graphs `4442` carries one λ-lattice at most

Both graphs of the pair are a quadruple spoke: a chain up to depth four, three vertices at depth
five of which two go on to depth eight and one to depth six; duality exchanges the two long arms.
The index is `3 + √5`. A gauge makes twenty-seven values positive. The corner at the centre then is
circulant with `-1` on one pattern and a pair of phases of sum `-2 / g`, the other values follow
from the unitarity relations, and the exchange of the long arms exchanges the two choices of the
pair. So the square is rigid.

## Main definitions

* `FarTopology.Subfactor.q4442Graded`: the square.

## Main results

* `FarTopology.Subfactor.q4442_gaugeEq`: two biunitary families differ by a gauge and a symmetry.
* `FarTopology.Subfactor.q4442Graded_isomorphic`: the uniqueness.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

/-- The weight `2 + √5` of the vertices of depth two and six on the long arms. -/
def q4442Side : ℝ := 2 + √5

/-- The modulus `√(3 + √5)`. -/
def q4442Modulus : ℝ := √(3 + √5)

/-- The weight at depths three and five on the long arms. -/
def q4442Arm : ℝ := q4442Modulus * (q4442Side - 1)

/-- The weight of the centre. -/
def q4442Centre : ℝ := 3 * q4442Side

/-- The scaled absolute value in the corner between an arm and the short branch. -/
def q4442Long : ℝ := √(12 * q4442Side)

/-- The absolute value off the diagonal in the blocks of size two. -/
def q4442Edge : ℝ := √(4 / q4442Side)

/-- The relations among the numbers. -/
theorem q4442_relations :
    4 < q4442Side ∧ 0 < q4442Modulus ∧ q4442Side ^ 2 = 4 * q4442Side + 1 ∧
    q4442Modulus ^ 2 = q4442Side + 1 ∧ q4442Modulus * q4442Arm = 4 * q4442Side ∧
    q4442Arm ^ 2 = 3 * q4442Side ^ 2 + 1 ∧ 2 < q4442Arm ∧ q4442Long ^ 2 = 12 * q4442Side ∧
    0 < q4442Long ∧ q4442Edge ^ 2 = 4 / q4442Side ∧ 0 < q4442Edge := by
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2 : (2 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hP : (4 : ℝ) < 2 + √5 := by linarith
  have hd : √(3 + √5) ^ 2 = 2 + √5 + 1 := by rw [Real.sq_sqrt (by positivity)]; ring
  have hd0 : 1 < √(3 + √5) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  simp only [q4442Side, q4442Modulus, q4442Arm, q4442Long, q4442Edge]
  refine ⟨hP, by linarith, by linear_combination h5, hd, ?_, ?_, by nlinarith,
    Real.sq_sqrt (by positivity), by positivity, Real.sq_sqrt (by positivity), by positivity⟩
  · linear_combination (1 + √5) * hd + h5
  · linear_combination (1 + √5) ^ 2 * hd + √5 * h5 + 2 * h5

/-- The edges out of the even vertices. -/
def q4442Top : Fin 8 → Fin 7 → Bool := fun x y =>
  (![[0], [0, 1], [1, 2, 3, 4], [2, 5], [3, 6], [4], [5], [6]] x : List (Fin 7)).contains y

/-- The same edges after duality, which exchanges the two long arms. -/
def q4442Left : Fin 8 → Fin 7 → Bool := fun x z =>
  (![[0], [0, 1], [1, 2, 3, 4], [3, 6], [2, 5], [4], [6], [5]] x : List (Fin 7)).contains z

/-- The square with depths and bases. -/
abbrev q4442Graded : GradedSquare (Fin 8) (Fin 7) (Fin 7) (Fin 8) where
  top := q4442Top
  left := q4442Left
  right y u := q4442Left u y
  bottom z u := q4442Top u z
  wX := ![1, q4442Side, q4442Centre, q4442Side, q4442Side, 3, 1, 1]
  wY := ![q4442Modulus, q4442Arm, q4442Arm, q4442Arm, 3 * q4442Modulus, q4442Modulus,
    q4442Modulus]
  wZ := ![q4442Modulus, q4442Arm, q4442Arm, q4442Arm, 3 * q4442Modulus, q4442Modulus,
    q4442Modulus]
  wU := ![1, q4442Side, q4442Centre, q4442Side, q4442Side, 3, 1, 1]
  dX := ![0, 2, 4, 6, 6, 6, 8, 8]
  dY := ![1, 3, 5, 5, 5, 7, 7]
  dZ := ![1, 3, 5, 5, 5, 7, 7]
  dU := ![0, 2, 4, 6, 6, 6, 8, 8]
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
    obtain ⟨hP, -⟩ := q4442_relations
    fin_cases x <;> simp [q4442Centre] <;> linarith
  wY_pos y := by
    obtain ⟨-, hd, -, -, -, -, hg, -⟩ := q4442_relations
    fin_cases y <;> simp <;> linarith
  wZ_pos z := by
    obtain ⟨-, hd, -, -, -, -, hg, -⟩ := q4442_relations
    fin_cases z <;> simp <;> linarith
  wU_pos u := by
    obtain ⟨hP, -⟩ := q4442_relations
    fin_cases u <;> simp [q4442Centre] <;> linarith

/-- The exchange of the two long arms in both graphs. -/
def q4442Exchange : q4442Graded.Symmetry where
  σX := (Equiv.swap 3 4).trans (Equiv.swap 6 7)
  σY := (Equiv.swap 2 3).trans (Equiv.swap 5 6)
  σZ := (Equiv.swap 2 3).trans (Equiv.swap 5 6)
  σU := (Equiv.swap 3 4).trans (Equiv.swap 6 7)
  top_eq := show ∀ x y, q4442Top (((Equiv.swap 3 4).trans (Equiv.swap 6 7)) x)
    (((Equiv.swap 2 3).trans (Equiv.swap 5 6)) y) = q4442Top x y by decide +kernel
  left_eq := show ∀ x z, q4442Left (((Equiv.swap 3 4).trans (Equiv.swap 6 7)) x)
    (((Equiv.swap 2 3).trans (Equiv.swap 5 6)) z) = q4442Left x z by decide +kernel
  right_eq := show ∀ y u, q4442Left (((Equiv.swap 3 4).trans (Equiv.swap 6 7)) u)
    (((Equiv.swap 2 3).trans (Equiv.swap 5 6)) y) = q4442Left u y by decide +kernel
  bottom_eq := show ∀ z u, q4442Top (((Equiv.swap 3 4).trans (Equiv.swap 6 7)) u)
    (((Equiv.swap 2 3).trans (Equiv.swap 5 6)) z) = q4442Top u z by decide +kernel
  dX_eq := by decide +kernel
  dY_eq := by decide +kernel
  dZ_eq := by decide +kernel
  dU_eq := by decide +kernel
  wX_eq x := by fin_cases x <;> simp [Equiv.swap_apply_def]
  wY_eq y := by fin_cases y <;> simp [Equiv.swap_apply_def]
  wZ_eq z := by fin_cases z <;> simp [Equiv.swap_apply_def]
  wU_eq u := by fin_cases u <;> simp [Equiv.swap_apply_def]
  x₀_eq := by decide +kernel
  u₀_eq := by decide +kernel

/-- Twenty-seven cells, each with an edge that is on none of the later ones. -/
def q4442Tree : List ((Fin 8 × Fin 8 × Fin 7 × Fin 7) × Edge (Fin 8) (Fin 7) (Fin 7) (Fin 8)) :=
  [((3, 7, 6, 5), .inr (.inl (3, 6))),
    ((6, 7, 6, 5), .inl (.inr (6, 7))),
    ((4, 6, 5, 6), .inr (.inl (4, 5))),
    ((7, 6, 5, 6), .inl (.inr (5, 6))),
    ((5, 5, 4, 4), .inl (.inl (5, 4))),
    ((6, 4, 6, 5), .inl (.inl (6, 5))),
    ((7, 3, 5, 6), .inl (.inl (7, 6))),
    ((2, 5, 4, 4), .inl (.inr (4, 5))),
    ((2, 4, 3, 2), .inr (.inr (2, 4))),
    ((2, 2, 4, 2), .inl (.inl (2, 2))),
    ((2, 2, 3, 4), .inr (.inl (2, 3))),
    ((4, 2, 2, 3), .inl (.inl (4, 3))),
    ((2, 2, 4, 3), .inr (.inr (3, 2))),
    ((2, 2, 2, 4), .inl (.inr (2, 2))),
    ((2, 3, 2, 3), .inl (.inl (2, 3))),
    ((3, 2, 3, 2), .inl (.inl (3, 2))),
    ((1, 2, 1, 1), .inr (.inl (1, 1))),
    ((2, 2, 4, 1), .inr (.inr (1, 2))),
    ((2, 2, 4, 4), .inl (.inr (4, 2))),
    ((2, 2, 1, 4), .inl (.inl (2, 4))),
    ((2, 1, 1, 1), .inl (.inl (2, 1))),
    ((0, 1, 0, 0), .inr (.inr (0, 1))),
    ((1, 0, 0, 0), .inl (.inl (1, 0))),
    ((0, 0, 0, 0), .inl (.inl (0, 0))),
    ((3, 4, 3, 5), .inl (.inl (3, 5))),
    ((4, 3, 2, 6), .inl (.inl (4, 6))),
    ((1, 1, 0, 1), .inl (.inl (1, 1)))]

/-- The normal form of the values, with the two phases `a` and `b` of the corner. -/
def q4442Values (a b : ℂ) : List ((Fin 8 × Fin 8 × Fin 7 × Fin 7) × ℂ) :=
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((1, 0, 0, 0), 1),
    ((1, 1, 0, 0), ((-1 / q4442Side : ℝ) : ℂ)), ((1, 1, 0, 1), (q4442Edge : ℂ)),
    ((1, 1, 1, 0), (q4442Edge : ℂ)), ((1, 1, 1, 1), ((1 / q4442Side : ℝ) : ℂ)),
    ((1, 2, 1, 1), 1), ((2, 1, 1, 1), 1), ((2, 2, 1, 1), ((-1 / q4442Centre : ℝ) : ℂ)),
    ((2, 2, 1, 2), (q4442Arm : ℂ) * a / q4442Centre),
    ((2, 2, 1, 3), (q4442Arm : ℂ) * b / q4442Centre),
    ((2, 2, 1, 4), ((q4442Long / q4442Centre : ℝ) : ℂ)),
    ((2, 2, 2, 1), (q4442Arm : ℂ) * a / q4442Centre),
    ((2, 2, 2, 2), (q4442Arm : ℂ) * b / q4442Centre),
    ((2, 2, 2, 3), ((-1 / q4442Centre : ℝ) : ℂ)),
    ((2, 2, 2, 4), ((q4442Long / q4442Centre : ℝ) : ℂ)),
    ((2, 2, 3, 1), (q4442Arm : ℂ) * b / q4442Centre),
    ((2, 2, 3, 2), ((-1 / q4442Centre : ℝ) : ℂ)),
    ((2, 2, 3, 3), (q4442Arm : ℂ) * a / q4442Centre),
    ((2, 2, 3, 4), ((q4442Long / q4442Centre : ℝ) : ℂ)),
    ((2, 2, 4, 1), ((q4442Long / q4442Centre : ℝ) : ℂ)),
    ((2, 2, 4, 2), ((q4442Long / q4442Centre : ℝ) : ℂ))] ++
  [((2, 2, 4, 3), ((q4442Long / q4442Centre : ℝ) : ℂ)),
    ((2, 2, 4, 4), ((3 / q4442Centre : ℝ) : ℂ)), ((2, 3, 2, 3), 1), ((2, 4, 3, 2), 1),
    ((2, 5, 4, 4), 1), ((3, 2, 3, 2), 1), ((3, 4, 3, 2), ((1 / q4442Side : ℝ) : ℂ)),
    ((3, 4, 3, 5), (q4442Edge : ℂ)), ((3, 4, 6, 2), (q4442Edge : ℂ)),
    ((3, 4, 6, 5), ((-1 / q4442Side : ℝ) : ℂ)), ((3, 7, 6, 5), 1), ((4, 2, 2, 3), 1),
    ((4, 3, 2, 3), ((1 / q4442Side : ℝ) : ℂ)), ((4, 3, 2, 6), (q4442Edge : ℂ)),
    ((4, 3, 5, 3), (q4442Edge : ℂ)), ((4, 3, 5, 6), ((-1 / q4442Side : ℝ) : ℂ)),
    ((4, 6, 5, 6), 1), ((5, 2, 4, 4), -1), ((5, 5, 4, 4), 1), ((6, 4, 6, 5), 1),
    ((6, 7, 6, 5), 1), ((7, 3, 5, 6), 1), ((7, 6, 5, 6), 1)]

variable {W : Cells (Fin 8) (Fin 7) (Fin 7) (Fin 8)}

/-- The absolute values outside the centre that a gauge makes equal to the values. -/
private theorem q4442_tree_values (hW : q4442Graded.toSquare.IsBiunitary W) (hn : ∀ p ∈ q4442Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (W 3 7 6 5 = 1 ∧ W 6 7 6 5 = 1 ∧ W 4 6 5 6 = 1 ∧ W 7 6 5 6 = 1 ∧ W 5 5 4 4 = 1 ∧
      W 6 4 6 5 = 1 ∧ W 7 3 5 6 = 1 ∧ W 2 5 4 4 = 1 ∧ W 2 4 3 2 = 1 ∧ W 4 2 2 3 = 1 ∧
      W 2 3 2 3 = 1 ∧ W 3 2 3 2 = 1 ∧ W 1 2 1 1 = 1 ∧ W 2 1 1 1 = 1 ∧ W 0 1 0 0 = 1 ∧
      W 1 0 0 0 = 1 ∧ W 0 0 0 0 = 1) ∧
    (W 3 4 3 5 = q4442Edge ∧ W 4 3 2 6 = q4442Edge ∧ W 1 1 0 1 = q4442Edge) ∧
    W 2 2 4 1 = (q4442Long / q4442Centre : ℝ) ∧ W 2 2 4 2 = (q4442Long / q4442Centre : ℝ) ∧
    W 2 2 4 3 = (q4442Long / q4442Centre : ℝ) ∧ W 2 2 1 4 = (q4442Long / q4442Centre : ℝ) ∧
    W 2 2 2 4 = (q4442Long / q4442Centre : ℝ) ∧ W 2 2 3 4 = (q4442Long / q4442Centre : ℝ) ∧
    W 2 2 4 4 = (3 / q4442Centre : ℝ) := by
  obtain ⟨hP, hd, hP2, hd2, hdg, hg2, hg, hH2, hH, hs2, hs⟩ := q4442_relations
  have hG : 0 < q4442Centre := by unfold q4442Centre; linarith
  have hP0 : q4442Side ≠ 0 := by linarith
  have n1 : ∀ {x u z y}, q4442Graded.left x z = true → q4442Graded.bottom z u = true →
      (∀ y', q4442Graded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a3765 : ‖W 3 7 6 5‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6765 : ‖W 6 7 6 5‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4656 : ‖W 4 6 5 6‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7656 : ‖W 7 6 5 6‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5544 : ‖W 5 5 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6465 : ‖W 6 4 6 5‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7356 : ‖W 7 3 5 6‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2544 : ‖W 2 5 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2432 : ‖W 2 4 3 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4223 : ‖W 4 2 2 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2323 : ‖W 2 3 2 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3232 : ‖W 3 2 3 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1211 : ‖W 1 2 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2111 : ‖W 2 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0100 : ‖W 0 1 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1000 : ‖W 1 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have edge : ∀ x u z y, (x, u, z, y) ∈
      ([(1, 1, 0, 1), (3, 4, 3, 5), (4, 3, 2, 6)] : List (Fin 8 × Fin 8 × Fin 7 × Fin 7)) →
      ‖W x u z y‖ = q4442Edge := by
    intro x u z y h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals
      refine norm_eq_of_sq_eq hs.le ?_
      rw [hs2]
    · have h := hW.sum_norm_sq_U 0 1 1 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero] at h
      field_simp at h ⊢
      exact mul_left_cancel₀ hP0 (by linear_combination h + hdg)
    · have h := hW.sum_norm_sq_U 3 5 3 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero] at h
      field_simp at h ⊢
      exact mul_left_cancel₀ hP0 (by linear_combination h + hdg)
    · have h := hW.sum_norm_sq_U 2 6 4 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero] at h
      field_simp at h ⊢
      exact mul_left_cancel₀ hP0 (by linear_combination h + hdg)
  have long : ∀ z y : Fin 7, (z = 4 ∧ (y = 1 ∨ y = 2 ∨ y = 3) ∨
      y = 4 ∧ (z = 1 ∨ z = 2 ∨ z = 3)) → ‖W 2 2 z y‖ = q4442Long / q4442Centre := by
    intro z y h
    refine norm_eq_of_sq_eq (by positivity) ?_
    have hu : ∀ u, q4442Graded.IsCell 2 u z y → u = 2 := by
      rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;> decide
    have hl : q4442Graded.left 2 z = true ∧ q4442Graded.top 2 y = true := by
      rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;> decide
    have h' := hW.sum_norm_sq_U z y 2 hl.1 hl.2
    rw [Finset.sum_eq_single 2 (fun u _ hne => by
      rw [hW.eq_zero 2 u z y fun hc => hne (hu u hc)]; simp) (by simp)] at h'
    have hw : q4442Graded.wY y * q4442Graded.wZ z = 3 * (4 * q4442Side) := by
      rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;>
        simp <;> linear_combination 3 * hdg
    rw [hw] at h'
    simp at h'
    rw [div_pow, hH2]
    field_simp at h' ⊢
    linarith
  have short : ‖W 2 2 4 4‖ = 3 / q4442Centre := by
    refine norm_eq_of_sq_eq (by positivity) ?_
    have h := hW.sum_norm_sq_U 4 4 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, a2544] at h
    field_simp at h ⊢
    unfold q4442Centre at *
    nlinarith [h, hd2]
  simp only [q4442Tree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, a3765, a6765, a4656, a7656, a5544, a6465, a7356, a2544, a2432, a4223, a2323, a3232,
    a1211, a2111, a0100, a1000, a0000, short, long 4 1 (by simp), long 4 2 (by simp),
    long 4 3 (by simp), long 1 4 (by simp), long 2 4 (by simp), long 3 4 (by simp),
    edge 3 4 3 5 (by simp), edge 4 3 2 6 (by simp), edge 1 1 0 1 (by simp),
    Complex.ofReal_one] at hn
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, u2, v3, t10, u3, v2, t11, t12, t13, u1, u4, v1, t14,
    t15, t16, t17, e1, e2, e3⟩ := hn
  exact ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17⟩,
    ⟨e1, e2, e3⟩, u1, u2, u3, v1, v2, v3, u4⟩

/-- The absolute values in the inner part of the corner at the centre. -/
private theorem q4442_corner_norms (hW : q4442Graded.toSquare.IsBiunitary W) :
    (∀ z y : Fin 7, (z, y) ∈ ([(1, 1), (2, 3), (3, 2)] : List (Fin 7 × Fin 7)) →
      ‖W 2 2 z y‖ = 1 / q4442Centre) ∧
    ∀ z y : Fin 7, (z, y) ∈
      ([(1, 2), (1, 3), (2, 1), (2, 2), (3, 1), (3, 3)] : List (Fin 7 × Fin 7)) →
      ‖W 2 2 z y‖ = q4442Arm / q4442Centre := by
  obtain ⟨hP, hd, hP2, hd2, hdg, hg2, hg, hH2, hH, hs2, hs⟩ := q4442_relations
  have hG : 0 < q4442Centre := by unfold q4442Centre; linarith
  have n1 : ∀ {x u z y}, q4442Graded.left x z = true → q4442Graded.bottom z u = true →
      (∀ y', q4442Graded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  refine ⟨fun z y h => ?_, fun z y h => ?_⟩
  all_goals
    refine norm_eq_of_sq_eq (by positivity) ?_
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  · have h' := hW.sum_norm_sq_U z y 2 (by rcases h with h | h | h <;> simp [h] <;> decide)
      (by rcases h with h | h | h <;> simp [h] <;> decide)
    have a2111 : ‖W 2 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
    have a2323 : ‖W 2 3 2 3‖ = 1 := n1 (by decide) (by decide) (by decide)
    have a2432 : ‖W 2 4 3 2‖ = 1 := n1 (by decide) (by decide) (by decide)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, a2111, a2323, a2432] at h' <;>
      field_simp at h' ⊢ <;>
      unfold q4442Centre at * <;>
      nlinarith [h', hg2]
  · have h' := hW.sum_norm_sq_U z y 2
      (by rcases h with h | h | h | h | h | h <;> simp [h] <;> decide)
      (by rcases h with h | h | h | h | h | h <;> simp [h] <;> decide)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero] at h' <;>
      field_simp at h' ⊢ <;>
      linarith

/-- **A normal family has the values `q4442Values a b`.** -/
theorem q4442_eq_values (hW : q4442Graded.toSquare.IsBiunitary W) (hn : ∀ p ∈ q4442Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ (q4442Arm : ℂ) * (a + b) = -2 ∧
      ∀ p ∈ q4442Values a b, W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨⟨t3765, t6765, t4656, t7656, t5544, t6465, t7356, t2544, t2432, t4223, t2323, t3232,
    t1211, t2111, t0100, t1000, t0000⟩, ⟨t3435, t4326, t1101⟩, t2241, t2242, t2243, t2214, t2224,
    t2234, t2244⟩ := q4442_tree_values hW hn
  obtain ⟨nE, nA⟩ := q4442_corner_norms hW
  obtain ⟨hP, hd, hP2, hd2, hdg, hg2, hg, hH2, hH, hs2, hs⟩ := q4442_relations
  have hPc : (q4442Side : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hG : 0 < q4442Centre := by unfold q4442Centre; linarith
  have hGc : (q4442Centre : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hG.ne'
  have hgc : (q4442Arm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hHc : (q4442Long : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hH.ne'
  have hsc : (q4442Edge : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have inner : ∀ z y : Fin 7, (z, y) ∈
      ([(1, 2), (1, 3), (2, 1), (2, 2), (3, 1), (3, 3)] : List (Fin 7 × Fin 7)) →
      ∃ p : ℂ, ‖p‖ = 1 ∧ W 2 2 z y = q4442Arm * p / q4442Centre := fun z y h =>
    ⟨q4442Centre * W 2 2 z y / q4442Arm, by
      simp [nA z y h, abs_of_pos hG, abs_of_pos (by linarith : (0 : ℝ) < q4442Arm)]
      field_simp, by field_simp⟩
  have diag : ∀ z y : Fin 7, (z, y) ∈ ([(1, 1), (2, 3), (3, 2)] : List (Fin 7 × Fin 7)) →
      ∃ p : ℂ, ‖p‖ = 1 ∧ W 2 2 z y = p / q4442Centre := fun z y h =>
    ⟨q4442Centre * W 2 2 z y, by simp [nE z y h, abs_of_pos hG]; field_simp, by field_simp⟩
  obtain ⟨e₀, he₀, t2211⟩ := diag 1 1 (by simp)
  obtain ⟨e₁, he₁, t2223⟩ := diag 2 3 (by simp)
  obtain ⟨e₂, he₂, t2232⟩ := diag 3 2 (by simp)
  obtain ⟨a, ha, t2212⟩ := inner 1 2 (by simp)
  obtain ⟨b, hb, t2213⟩ := inner 1 3 (by simp)
  obtain ⟨c, hc, t2221⟩ := inner 2 1 (by simp)
  obtain ⟨h₀, hh, t2222⟩ := inner 2 2 (by simp)
  obtain ⟨k, hk, t2231⟩ := inner 3 1 (by simp)
  obtain ⟨l, hl, t2233⟩ := inner 3 3 (by simp)
  push_cast at t2241 t2242 t2243 t2214 t2224 t2234 t2244
  have r₀ : e₀ + (q4442Arm : ℂ) * (a + b) + 3 = 0 := by
    have h := hW.sum_Y 2 2 1 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_seven, hW.eq_zero, t2211, t2212, t2213, t2214, t2241,
      t2242, t2243, t2244, map_ofNat] at h
    field_simp at h
    exact mul_left_cancel₀ hHc (by linear_combination h)
  have r₁ : e₁ + (q4442Arm : ℂ) * (c + h₀) + 3 = 0 := by
    have h := hW.sum_Y 2 2 2 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_seven, hW.eq_zero, t2221, t2222, t2223, t2224, t2241,
      t2242, t2243, t2244, map_ofNat] at h
    field_simp at h
    exact mul_left_cancel₀ hHc (by linear_combination h)
  have r₂ : e₂ + (q4442Arm : ℂ) * (k + l) + 3 = 0 := by
    have h := hW.sum_Y 2 2 3 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_seven, hW.eq_zero, t2231, t2232, t2233, t2234, t2241,
      t2242, t2243, t2244, map_ofNat] at h
    field_simp at h
    exact mul_left_cancel₀ hHc (by linear_combination h)
  have c₀ : e₀ + (q4442Arm : ℂ) * (c + k) + 3 = 0 := by
    have h := hW.sum_Z 2 2 1 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_seven, hW.eq_zero, t2211, t2221, t2231, t2241, t2214,
      t2224, t2234, t2244, map_ofNat] at h
    field_simp at h
    exact mul_left_cancel₀ hHc (by linear_combination h)
  have c₁ : e₂ + (q4442Arm : ℂ) * (a + h₀) + 3 = 0 := by
    have h := hW.sum_Z 2 2 2 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_seven, hW.eq_zero, t2212, t2222, t2232, t2242, t2214,
      t2224, t2234, t2244, map_ofNat] at h
    field_simp at h
    exact mul_left_cancel₀ hHc (by linear_combination h)
  have c₂ : e₁ + (q4442Arm : ℂ) * (b + l) + 3 = 0 := by
    have h := hW.sum_Z 2 2 3 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_seven, hW.eq_zero, t2213, t2223, t2233, t2243, t2214,
      t2224, t2234, t2244, map_ofNat] at h
    field_simp at h
    exact mul_left_cancel₀ hHc (by linear_combination h)
  have ho : (q4442Arm : ℂ) * (e₀ * conj c + b * conj e₁) +
      (q4442Arm : ℂ) ^ 2 * (a * conj h₀) + ((q4442Long ^ 2 : ℝ) : ℂ) = 0 := by
    have h := hW.sum_Y 2 2 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_seven, hW.eq_zero, t2211, t2212, t2213, t2214, t2221,
      t2222, t2223, t2224] at h
    field_simp at h
    push_cast
    linear_combination h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hsum⟩ :=
    four_four_four_two_corner hg he₀ he₁ he₂ ha hb hc hh hk hl r₀ c₀ r₁ c₁ r₂ c₂ ho
  have t1100 : W 1 1 0 0 = -1 / (q4442Side : ℂ) := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t0000, t1000, t0100] at h
    field_simp at h ⊢
    linear_combination h
  have t1111 : W 1 1 1 1 = 1 / (q4442Side : ℂ) := by
    have h := hW.sum_U 1 1 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t1211, t2111, t2211] at h
    field_simp at h ⊢
    linear_combination h
  have t4323 : W 4 3 2 3 = 1 / (q4442Side : ℂ) := by
    have h := hW.sum_U 2 3 4 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t4223, t2323, t2223] at h
    field_simp at h ⊢
    linear_combination h
  have t3432 : W 3 4 3 2 = 1 / (q4442Side : ℂ) := by
    have h := hW.sum_U 3 2 3 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t3232, t2432, t2232] at h
    field_simp at h ⊢
    linear_combination h
  have t5244 : W 5 2 4 4 = -1 := by
    have h := hW.sum_U 4 4 5 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t5544, t2544, t2244, map_ofNat] at h
    field_simp at h
    linear_combination h / 3
  have t3465 : W 3 4 6 5 = -1 / (q4442Side : ℂ) := by
    have h := hW.sum_U 6 5 3 6 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t6465, t3765, t6765] at h
    field_simp at h ⊢
    linear_combination h
  have t4356 : W 4 3 5 6 = -1 / (q4442Side : ℂ) := by
    have h := hW.sum_U 5 6 4 7 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t7356, t4656, t7656] at h
    field_simp at h ⊢
    linear_combination h
  have t1110 : W 1 1 1 0 = q4442Edge := by
    have h := hW.sum_Y 1 1 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_seven, hW.eq_zero, t1100, t1101, t1111] at h
    field_simp at h
    linear_combination -h
  have t3462 : W 3 4 6 2 = q4442Edge := by
    have h := hW.sum_Y 3 4 6 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_seven, hW.eq_zero, t3432, t3435, t3465] at h
    field_simp at h
    linear_combination h
  have t4353 : W 4 3 5 3 = q4442Edge := by
    have h := hW.sum_Y 4 3 5 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_seven, hW.eq_zero, t4323, t4326, t4356] at h
    field_simp at h
    linear_combination h
  refine ⟨l, h₀, hl, hh, hsum, ?_⟩
  simp [q4442Values, t3765, t6765, t4656, t7656, t5544, t6465, t7356, t2544, t2432, t4223, t2323,
    t3232, t1211, t2111, t0100, t1000, t0000, t3435, t4326, t1101, t2241, t2242, t2243, t2214,
    t2224, t2234, t2244, t2211, t2212, t2213, t2221, t2222, t2223, t2231, t2232, t2233, t1100,
    t1111, t4323, t3432, t5244, t3465, t4356, t1110, t3462, t4353]

/-- **The square is rigid**: two biunitary families differ by a gauge and a symmetry. -/
theorem q4442_gaugeEq {W W' : Cells (Fin 8) (Fin 7) (Fin 7) (Fin 8)}
    (hW : q4442Graded.toSquare.IsBiunitary W) (hW' : q4442Graded.toSquare.IsBiunitary W') :
    ∃ σ : q4442Graded.Symmetry, GaugeEq (σ.comp W) W' := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W q4442Tree (by decide +kernel) (by decide +kernel)
  obtain ⟨g', hg'⟩ := exists_act_eq_norm W' q4442Tree (by decide +kernel) (by decide +kernel)
  obtain ⟨a, b, ha, hb, hs, hv⟩ := q4442_eq_values (hW.act g) fun p hp => by rw [hg p hp]; simp
  obtain ⟨a', b', ha', hb', hs', hv'⟩ :=
    q4442_eq_values (hW'.act g') fun p hp => by rw [hg' p hp]; simp
  have hgA : (q4442Arm : ℂ) ≠ 0 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := q4442_relations
    exact Complex.ofReal_ne_zero.2 (by linarith)
  have hne : a + b ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hs
    norm_num at hs
  have hsum : a + b = a' + b' := mul_left_cancel₀ hgA (hs.trans hs'.symm)
  have hl : ∀ x y, (q4442Values x y).map Prod.fst = (q4442Values 0 0).map Prod.fst := fun _ _ => rfl
  have hcover : ∀ x u z y, q4442Graded.IsCell x u z y →
      (x, u, z, y) ∈ (q4442Values a' b').map Prod.fst := by
    rw [hl]
    decide +kernel
  rcases eq_or_eq_swap_of_add_eq ha hb ha' hb' hsum hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine q4442Graded.exists_symmetry_gaugeEq (GaugeEq.trans ⟨g, ?_⟩ (GaugeEq.symm ⟨g', rfl⟩))
    exact (hW.act g).ext_mem (hW'.act g') _ hcover
      (List.forall_mem_map.2 fun p hp => (hv p hp).trans (hv' p hp).symm)
  · refine ⟨q4442Exchange, q4442Exchange.gaugeEq_comp_of_normal ⟨g, rfl⟩ ⟨g', rfl⟩ ?_⟩
    refine q4442Exchange.comp_eq_of_mem (hW.act g) (hW'.act g') _ hcover
      (List.forall_mem_map.2 fun p hp => ?_)
    rw [hv' p hp]
    simp only [q4442Values, List.cons_append, List.nil_append, List.forall_mem_cons] at hv
    obtain ⟨v00, v01, v02, v03, v04, v05, v06, v07, v08, v09, v10, v11, v12, v13, v14, v15, v16,
      v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34,
      v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, -⟩ := hv
    revert p
    simp [q4442Values, GradedSquare.Symmetry.comp, q4442Exchange, Equiv.swap_apply_def, v00, v01,
      v02, v03, v04, v05, v06, v07, v08, v09, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19,
      v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37,
      v38, v39, v40, v41, v42, v43, v44, v45]

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- **Uniqueness for the pair of graphs `4442`.** Two λ-lattices of one modulus whose graphs are
matched with the square are isomorphic. -/
theorem q4442Graded_isomorphic (hd : L.modulus = L'.modulus)
    {f : q4442Graded.topShape.V ≃ L.PrincipalVertex}
    {g : q4442Graded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : q4442Graded.topShape.V ≃ L'.PrincipalVertex}
    {g' : q4442Graded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L q4442Graded.topShape q4442Graded.bottomShape q4442Graded.sideShape f g)
    (h' : IsShapeMatching L' q4442Graded.topShape q4442Graded.bottomShape q4442Graded.sideShape
      f' g') : L.Isomorphic L' :=
  q4442Graded.isomorphic_of_isShapeMatching hd (by decide) (fun _ _ => q4442_gaugeEq) h h'

end FarTopology.Subfactor

end
