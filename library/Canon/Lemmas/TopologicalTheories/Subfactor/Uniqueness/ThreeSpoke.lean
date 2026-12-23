import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.ForkTurns
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FourFourFourTwo
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.ThreeSpokeCorner

/-!
# The pair of graphs `3333` with all duals fixed carries one λ-lattice at most

Both graphs are four arms of length three with every vertex self-dual, so the four graphs of the
square are the same. The index is `3 + √5`. The biunitary families form curves; the equation of
two turns of a standard lattice leaves on each the point where the corner at the fork is `-1` on
the diagonal and `± P` in a cyclic pattern off it, and the exchange of two arms exchanges the two
signs.

## Main definitions

* `FarTopology.Subfactor.q3333Graded`: the square.

## Main results

* `FarTopology.Subfactor.q3333_gaugeEq`: two biunitary families with the equation of two turns
  differ by a gauge and a symmetry.
* `FarTopology.Subfactor.q3333Graded_isomorphic`: the uniqueness.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

/-- The edges of the spoke `3333`, the centre being the odd vertex `1`. -/
def q3333Adj : Fin 8 → Fin 5 → Bool := fun x y =>
  (![[0], [0, 1], [1, 2], [1, 3], [1, 4], [2], [3], [4]] x : List (Fin 5)).contains y

/-- The square with depths and bases. -/
abbrev q3333Graded : GradedSquare (Fin 8) (Fin 5) (Fin 5) (Fin 8) where
  top := q3333Adj
  left := q3333Adj
  right y u := q3333Adj u y
  bottom z u := q3333Adj u z
  wX := ![1, q4442Side, q4442Side, q4442Side, q4442Side, 1, 1, 1]
  wY := ![q4442Modulus, q4442Arm, q4442Modulus, q4442Modulus, q4442Modulus]
  wZ := ![q4442Modulus, q4442Arm, q4442Modulus, q4442Modulus, q4442Modulus]
  wU := ![1, q4442Side, q4442Side, q4442Side, q4442Side, 1, 1, 1]
  dX := ![0, 2, 4, 4, 4, 6, 6, 6]
  dY := ![1, 3, 5, 5, 5]
  dZ := ![1, 3, 5, 5, 5]
  dU := ![0, 2, 4, 4, 4, 6, 6, 6]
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
    fin_cases x <;> simp <;> linarith
  wY_pos y := by
    obtain ⟨-, hd, -, -, -, -, hg, -⟩ := q4442_relations
    fin_cases y <;> simp <;> linarith
  wZ_pos z := by
    obtain ⟨-, hd, -, -, -, -, hg, -⟩ := q4442_relations
    fin_cases z <;> simp <;> linarith
  wU_pos u := by
    obtain ⟨hP, -⟩ := q4442_relations
    fin_cases u <;> simp <;> linarith

/-- The fork at depth four. -/
def q3333Fork : Fork q3333Graded where
  x₁ := 1
  y₀ := 0
  y₁ := 1
  u₁ := 1
  z₀ := 0
  z₁ := 1
  br := ![2, 3, 4]
  br' := ![2, 3, 4]
  eq_x₀ := by decide
  depth_x₁ := by decide
  depth_y₀ := by decide
  depth_y₁ := by decide
  depth_br := by decide
  br_injective := by decide
  top_x₀ := by decide
  top_y₀ := by decide
  top_x₁ := by decide
  top_br := by decide
  eq_u₀ := by decide
  depth_u₁ := by decide
  depth_z₀ := by decide
  depth_z₁ := by decide
  depth_br' := by decide
  br'_injective := by decide
  bottom_u₀ := by decide
  bottom_z₀ := by decide
  bottom_u₁ := by decide
  bottom_br := by decide
  left_x₁ := by decide
  left_br := by decide
  right_u₁ := by decide
  right_br := by decide

/-- The exchange of the second and the third arm in both graphs. -/
def q3333Exchange : q3333Graded.Symmetry where
  σX := (Equiv.swap 3 4).trans (Equiv.swap 6 7)
  σY := Equiv.swap 3 4
  σZ := Equiv.swap 3 4
  σU := (Equiv.swap 3 4).trans (Equiv.swap 6 7)
  top_eq := show ∀ x y, q3333Adj (((Equiv.swap 3 4).trans (Equiv.swap 6 7)) x)
    ((Equiv.swap 3 4) y) = q3333Adj x y by decide +kernel
  left_eq := show ∀ x z, q3333Adj (((Equiv.swap 3 4).trans (Equiv.swap 6 7)) x)
    ((Equiv.swap 3 4) z) = q3333Adj x z by decide +kernel
  right_eq := show ∀ y u, q3333Adj (((Equiv.swap 3 4).trans (Equiv.swap 6 7)) u)
    ((Equiv.swap 3 4) y) = q3333Adj u y by decide +kernel
  bottom_eq := show ∀ z u, q3333Adj (((Equiv.swap 3 4).trans (Equiv.swap 6 7)) u)
    ((Equiv.swap 3 4) z) = q3333Adj u z by decide +kernel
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

/-- Twenty-three cells, each with an edge that is on none of the later ones. -/
def q3333Tree : List ((Fin 8 × Fin 8 × Fin 5 × Fin 5) × Edge (Fin 8) (Fin 5) (Fin 5) (Fin 8)) :=
  [((2, 5, 2, 2), .inl (.inr (2, 5))),
    ((2, 2, 1, 2), .inl (.inl (2, 2))),
    ((1, 2, 1, 1), .inl (.inr (1, 2))),
    ((2, 1, 1, 1), .inr (.inl (2, 1))),
    ((2, 2, 2, 1), .inl (.inl (2, 1))),
    ((5, 2, 2, 2), .inl (.inl (5, 2))),
    ((3, 6, 3, 3), .inl (.inr (3, 6))),
    ((3, 3, 1, 3), .inl (.inl (3, 3))),
    ((1, 3, 1, 1), .inl (.inr (1, 3))),
    ((3, 1, 1, 1), .inr (.inl (3, 1))),
    ((3, 3, 3, 1), .inl (.inl (3, 1))),
    ((6, 3, 3, 3), .inl (.inl (6, 3))),
    ((4, 7, 4, 4), .inl (.inr (4, 7))),
    ((4, 4, 1, 4), .inl (.inl (4, 4))),
    ((1, 4, 1, 1), .inl (.inr (1, 4))),
    ((1, 1, 0, 1), .inl (.inl (1, 1))),
    ((0, 1, 0, 0), .inl (.inr (0, 1))),
    ((0, 0, 0, 0), .inl (.inl (0, 0))),
    ((1, 0, 0, 0), .inl (.inr (0, 0))),
    ((1, 1, 1, 0), .inl (.inl (1, 0))),
    ((4, 1, 1, 1), .inl (.inr (1, 1))),
    ((4, 4, 4, 1), .inl (.inl (4, 1))),
    ((7, 4, 4, 4), .inl (.inl (7, 4)))]

/-- The normal form of the values, with the sign `t` of the corner. -/
def q3333Values (t : ℂ) : List ((Fin 8 × Fin 8 × Fin 5 × Fin 5) × ℂ) :=
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((1, 0, 0, 0), 1),
    ((1, 1, 0, 0), -1 / (q4442Side : ℂ)), ((1, 1, 0, 1), (q4442Edge : ℂ)),
    ((1, 1, 1, 0), (q4442Edge : ℂ)), ((1, 1, 1, 1), 1 / (q4442Side : ℂ)),
    ((1, 2, 1, 1), 1), ((1, 3, 1, 1), 1), ((1, 4, 1, 1), 1), ((2, 1, 1, 1), 1),
    ((3, 1, 1, 1), 1), ((4, 1, 1, 1), 1),
    ((2, 2, 1, 1), -1 / (q4442Side : ℂ)), ((2, 3, 1, 1), t), ((2, 4, 1, 1), -t),
    ((3, 2, 1, 1), -t), ((3, 3, 1, 1), -1 / (q4442Side : ℂ)), ((3, 4, 1, 1), t),
    ((4, 2, 1, 1), t), ((4, 3, 1, 1), -t), ((4, 4, 1, 1), -1 / (q4442Side : ℂ))] ++
  [((2, 2, 1, 2), (q4442Edge : ℂ)), ((2, 2, 2, 1), (q4442Edge : ℂ)),
    ((2, 2, 2, 2), 1 / (q4442Side : ℂ)), ((2, 5, 2, 2), 1), ((5, 2, 2, 2), 1),
    ((5, 5, 2, 2), -1), ((3, 3, 1, 3), (q4442Edge : ℂ)), ((3, 3, 3, 1), (q4442Edge : ℂ)),
    ((3, 3, 3, 3), 1 / (q4442Side : ℂ)), ((3, 6, 3, 3), 1), ((6, 3, 3, 3), 1),
    ((6, 6, 3, 3), -1), ((4, 4, 1, 4), (q4442Edge : ℂ)), ((4, 4, 4, 1), (q4442Edge : ℂ)),
    ((4, 4, 4, 4), 1 / (q4442Side : ℂ)), ((4, 7, 4, 4), 1), ((7, 4, 4, 4), 1),
    ((7, 7, 4, 4), -1)]

variable {W : Cells (Fin 8) (Fin 5) (Fin 5) (Fin 8)}

/-- The absolute values off the diagonal in the blocks of size two. -/
private theorem q3333_edge_norms (hW : q3333Graded.toSquare.IsBiunitary W) :
    ∀ x : Fin 8, ∀ z y : Fin 5, (x, z, y) ∈ ([(1, 0, 1), (1, 1, 0), (2, 1, 2), (2, 2, 1),
      (3, 1, 3), (3, 3, 1), (4, 1, 4), (4, 4, 1)] : List (Fin 8 × Fin 5 × Fin 5)) →
      ‖W x x z y‖ = q4442Edge := by
  obtain ⟨hP, hd, hP2, hd2, hdg, hg2, hg, -, -, hs2, hs⟩ := q4442_relations
  have hP0 : q4442Side ≠ 0 := by linarith
  intro x z y h
  refine norm_eq_of_sq_eq hs.le ?_
  rw [hs2]
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  have h' := hW.sum_norm_sq_U z y x
    (by rcases h with h | h | h | h | h | h | h | h <;> simp [h] <;> decide)
    (by rcases h with h | h | h | h | h | h | h | h <;> simp [h] <;> decide)
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero] at h' <;>
    field_simp at h' ⊢ <;>
    exact mul_left_cancel₀ hP0 (by linear_combination h' + hdg)

/-- The values on `q3333Tree`. -/
private theorem q3333_tree_values (hW : q3333Graded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ q3333Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (W 0 0 0 0 = 1 ∧ W 0 1 0 0 = 1 ∧ W 1 0 0 0 = 1 ∧ W 1 2 1 1 = 1 ∧ W 1 3 1 1 = 1 ∧
      W 1 4 1 1 = 1 ∧ W 2 1 1 1 = 1 ∧ W 3 1 1 1 = 1 ∧ W 4 1 1 1 = 1 ∧ W 2 5 2 2 = 1 ∧
      W 5 2 2 2 = 1 ∧ W 3 6 3 3 = 1 ∧ W 6 3 3 3 = 1 ∧ W 4 7 4 4 = 1 ∧ W 7 4 4 4 = 1) ∧
    (W 1 1 0 1 = q4442Edge ∧ W 1 1 1 0 = q4442Edge) ∧
    (W 2 2 1 2 = q4442Edge ∧ W 2 2 2 1 = q4442Edge) ∧
    (W 3 3 1 3 = q4442Edge ∧ W 3 3 3 1 = q4442Edge) ∧
    W 4 4 1 4 = q4442Edge ∧ W 4 4 4 1 = q4442Edge := by
  have e := q3333_edge_norms hW
  have n1 : ∀ {x u z y}, q3333Graded.left x z = true → q3333Graded.bottom z u = true →
      (∀ y', q3333Graded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0100 : ‖W 0 1 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1000 : ‖W 1 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1211 : ‖W 1 2 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1311 : ‖W 1 3 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1411 : ‖W 1 4 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2111 : ‖W 2 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3111 : ‖W 3 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4111 : ‖W 4 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2522 : ‖W 2 5 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5222 : ‖W 5 2 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3633 : ‖W 3 6 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6333 : ‖W 6 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4744 : ‖W 4 7 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7444 : ‖W 7 4 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  simp only [q3333Tree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, a0000, a0100, a1000, a1211, a1311, a1411, a2111, a3111, a4111, a2522, a5222, a3633,
    a6333, a4744, a7444, e 1 0 1 (by simp), e 1 1 0 (by simp), e 2 1 2 (by simp),
    e 2 2 1 (by simp), e 3 1 3 (by simp), e 3 3 1 (by simp), e 4 1 4 (by simp),
    e 4 4 1 (by simp), Complex.ofReal_one] at hn
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
    t20, t21, t22, t23⟩ := hn
  exact ⟨⟨t18, t17, t19, t3, t9, t15, t4, t10, t21, t1, t6, t7, t12, t13, t23⟩, ⟨t16, t20⟩,
    ⟨t2, t5⟩, ⟨t8, t11⟩, t14, t22⟩

/-- The corner at the fork, scaled. -/
private def q3333Scaled (W : Cells (Fin 8) (Fin 5) (Fin 5) (Fin 8)) (a b : Fin 3) : ℂ :=
  q4442Side * W (![2, 3, 4] a) (![2, 3, 4] b) 1 1

/-- The values below the fork and the relations of the scaled corner. -/
private theorem q3333_isSpokeCorner (hW : q3333Graded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ q3333Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 1 1 0 0 = -1 / (q4442Side : ℂ) ∧ W 1 1 1 1 = 1 / (q4442Side : ℂ) ∧
      IsSpokeCorner q4442Side (q3333Scaled W) := by
  obtain ⟨⟨t0000, t0100, t1000, t1211, t1311, t1411, t2111, t3111, t4111, -⟩, ⟨t1101, t1110⟩,
    -⟩ := q3333_tree_values hW hn
  have e := q3333_edge_norms hW
  obtain ⟨hP, hd, hP2, hd2, hdg, hg2, hg, -, -, hs2, hs⟩ := q4442_relations
  have hPc : (q4442Side : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hsc : (q4442Edge : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have v1100 : W 1 1 0 0 = -1 / (q4442Side : ℂ) := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t0000, t1000, t0100] at h
    field_simp at h ⊢
    linear_combination h
  have v1111 : W 1 1 1 1 = 1 / (q4442Side : ℂ) := by
    have h := hW.sum_Y 1 1 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t1110, t1101, v1100] at h
    refine mul_right_cancel₀ hsc ?_
    linear_combination h
  have row : ∀ a : Fin 3, q3333Scaled W a 0 + q3333Scaled W a 1 + q3333Scaled W a 2 = -1 := by
    intro a
    fin_cases a
    · have h := hW.sum_U 1 1 2 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t1211, t1311, t1411, t2111,
        v1111] at h
      simp [q3333Scaled]
      field_simp at h
      linear_combination h
    · have h := hW.sum_U 1 1 3 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t1211, t1311, t1411, t3111,
        v1111] at h
      simp [q3333Scaled]
      field_simp at h
      linear_combination h
    · have h := hW.sum_U 1 1 4 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t1211, t1311, t1411, t4111,
        v1111] at h
      simp [q3333Scaled]
      field_simp at h
      linear_combination h
  have col : ∀ b : Fin 3, q3333Scaled W 0 b + q3333Scaled W 1 b + q3333Scaled W 2 b = -1 := by
    intro b
    fin_cases b
    · have h := hW.sum_X 1 1 2 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t1211, t2111, t3111, t4111,
        v1111] at h
      simp [q3333Scaled]
      field_simp at h
      linear_combination h
    · have h := hW.sum_X 1 1 3 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t1311, t2111, t3111, t4111,
        v1111] at h
      simp [q3333Scaled]
      field_simp at h
      linear_combination h
    · have h := hW.sum_X 1 1 4 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t1411, t2111, t3111, t4111,
        v1111] at h
      simp [q3333Scaled]
      field_simp at h
      linear_combination h
  refine ⟨v1100, v1111, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun j => ?_,
    fun i j hij => ?_⟩
  · have hn2 : ∀ a x, q3333Graded.left x 1 = true → q3333Graded.bottom 1 x = true →
        (∀ y, q3333Graded.IsCell x x 1 y → y = 1 ∨ y = a) → a ≠ 1 →
        ‖W x x 1 a‖ = q4442Edge → ‖(q4442Side : ℂ) * W x x 1 1‖ = 1 := by
      intro a x hl hb hy ha he
      have h' := hW.sum_norm_sq_Y x x 1 hl hb
      rw [Finset.sum_eq_add 1 a ha.symm (fun y _ hne => by
        rw [hW.eq_zero x x 1 y fun hc => (hy y hc).elim hne.1 hne.2]; simp) (by simp) (by simp),
        he, hs2] at h'
      refine norm_eq_of_sq_eq zero_le_one ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      field_simp at h'
      nlinarith [h', hP2]
    fin_cases i
    · exact hn2 2 2 (by decide) (by decide) (by decide) (by decide) (e 2 1 2 (by simp))
    · exact hn2 3 3 (by decide) (by decide) (by decide) (by decide) (e 3 1 3 (by simp))
    · exact hn2 4 4 (by decide) (by decide) (by decide) (by decide) (e 4 1 4 (by simp))
  · have h1 : ‖W (![2, 3, 4] i) (![2, 3, 4] j) 1 1‖ = 1 := by
      refine hW.norm_eq_one ?_ ?_ ?_ <;> revert hij <;> revert i j <;> decide
    rw [q3333Scaled, norm_mul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  · rw [Fin.sum_univ_three]; exact row i
  · rw [Fin.sum_univ_three]; exact col j
  · have h : ∀ x x' : Fin 8, x ∈ ([2, 3, 4] : List (Fin 8)) → x' ∈ ([2, 3, 4] : List (Fin 8)) →
        x ≠ x' → W x 2 1 1 * conj (W x' 2 1 1) + W x 3 1 1 * conj (W x' 3 1 1) +
          W x 4 1 1 * conj (W x' 4 1 1) + 1 = 0 := by
      intro x x' hx hx' hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      have h := hW.sum_U 1 1 x x' (by rcases hx with h | h | h <;> simp [h] <;> decide)
        (by rcases hx with h | h | h <;> simp [h] <;> decide)
        (by rcases hx' with h | h | h <;> simp [h] <;> decide)
        (by rcases hx' with h | h | h <;> simp [h] <;> decide)
      rcases hx with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t2111, t3111, t4111] at h
           exact mul_left_cancel₀ hPc (by linear_combination h))
    have h' := h _ _ (by fin_cases i <;> simp) (by fin_cases j <;> simp)
      (fun h' => hij ((by decide : Function.Injective (![2, 3, 4] : Fin 3 → Fin 8)) h'))
    simp only [q3333Scaled, Fin.sum_univ_three, map_mul, Complex.conj_ofReal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (q4442Side : ℂ) ^ 2 * h'

/-- **A normal family with the equation of two turns has the values `q3333Values t`.** -/
theorem q3333_eq_values (hW : q3333Graded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ q3333Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hf : q3333Fork.turns W i j k = 0) :
    ∃ t : ℂ, (t = 1 ∨ t = -1) ∧
      ∀ p ∈ q3333Values t, W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨⟨t0000, t0100, t1000, t1211, t1311, t1411, t2111, t3111, t4111, t2522, t5222, t3633,
    t6333, t4744, t7444⟩, ⟨t1101, t1110⟩, ⟨t2212, t2221⟩, ⟨t3313, t3331⟩, t4414, t4441⟩ :=
    q3333_tree_values hW hn
  obtain ⟨v1100, v1111, hM⟩ := q3333_isSpokeCorner hW hn
  obtain ⟨hP, hd, hP2, hd2, hdg, hg2, hg, -, -, hs2, hs⟩ := q4442_relations
  have hPc : (q4442Side : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hsc : (q4442Edge : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hT : ∑ m, cornerSquare (q3333Scaled W) i m * cornerSquare (q3333Scaled W) m k =
      ∑ m, cornerSquare (q3333Scaled W) j m * cornerSquare (q3333Scaled W) m k := by
    have hc : ∀ a b, q3333Fork.corner W a b = W (![2, 3, 4] a) (![2, 3, 4] b) 1 1 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [Fork.corner, q3333Fork, t1211, t1311, t1411, t2111, t3111, t4111]
    have hw : ∀ a, q3333Fork.weight a = (q4442Side : ℂ) := fun a => by
      fin_cases a <;> simp [Fork.weight, q3333Fork]
    have hw' : ∀ a, q3333Fork.weight' a = (q4442Side : ℂ) := fun a => by
      fin_cases a <;> simp [Fork.weight', q3333Fork]
    simp only [Fork.turns, forkTurn, hc, hw, hw', forkPair, Pi.sub_apply, Pi.single_apply,
      mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Fin.sum_univ_three] at hf
    simp only [cornerSquare, q3333Scaled, Fin.sum_univ_three]
    refine mul_left_cancel₀ hPc ?_
    linear_combination (q4442Side : ℂ) ^ 0 * hf
  obtain ⟨t, ht, hv⟩ := hM.exists_sign (by linarith) hij hik hjk hT
  refine ⟨t, ht, ?_⟩
  obtain ⟨d₀, u₀, l₀⟩ := hv 0
  obtain ⟨d₁, u₁, l₁⟩ := hv 1
  obtain ⟨d₂, u₂, l₂⟩ := hv 2
  simp only [q3333Scaled, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at d₀ u₀ l₀ d₁ u₁ l₁ d₂ u₂ l₂
  have v2211 : W 2 2 1 1 = -1 / (q4442Side : ℂ) := by rw [eq_div_iff hPc, mul_comm]; exact d₀
  have v3311 : W 3 3 1 1 = -1 / (q4442Side : ℂ) := by rw [eq_div_iff hPc, mul_comm]; exact d₁
  have v4411 : W 4 4 1 1 = -1 / (q4442Side : ℂ) := by rw [eq_div_iff hPc, mul_comm]; exact d₂
  have v2311 : W 2 3 1 1 = t := mul_left_cancel₀ hPc u₀
  have v2411 : W 2 4 1 1 = -t := mul_left_cancel₀ hPc (l₀.trans (by ring))
  have v3411 : W 3 4 1 1 = t := mul_left_cancel₀ hPc u₁
  have v3211 : W 3 2 1 1 = -t := mul_left_cancel₀ hPc (l₁.trans (by ring))
  have v4211 : W 4 2 1 1 = t := mul_left_cancel₀ hPc u₂
  have v4311 : W 4 3 1 1 = -t := mul_left_cancel₀ hPc (l₂.trans (by ring))
  have v2222 : W 2 2 2 2 = 1 / (q4442Side : ℂ) := by
    have h := hW.sum_Y 2 2 2 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t2221, t2212, v2211] at h
    refine mul_right_cancel₀ hsc ?_
    linear_combination h
  have v3333 : W 3 3 3 3 = 1 / (q4442Side : ℂ) := by
    have h := hW.sum_Y 3 3 3 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t3331, t3313, v3311] at h
    refine mul_right_cancel₀ hsc ?_
    linear_combination h
  have v4444 : W 4 4 4 4 = 1 / (q4442Side : ℂ) := by
    have h := hW.sum_Y 4 4 4 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t4441, t4414, v4411] at h
    refine mul_right_cancel₀ hsc ?_
    linear_combination h
  have v5522 : W 5 5 2 2 = -1 := by
    have h := hW.sum_U 2 2 5 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t5222, t2522, v2222] at h
    field_simp at h
    linear_combination h
  have v6633 : W 6 6 3 3 = -1 := by
    have h := hW.sum_U 3 3 6 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t6333, t3633, v3333] at h
    field_simp at h
    linear_combination h
  have v7744 : W 7 7 4 4 = -1 := by
    have h := hW.sum_U 4 4 7 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t7444, t4744, v4444] at h
    field_simp at h
    linear_combination h
  simp only [q3333Values, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨t0000, t0100, t1000, v1100, t1101, t1110, v1111, t1211, t1311, t1411, t2111, t3111, t4111,
    v2211, v2311, v2411, v3211, v3311, v3411, v4211, v4311, v4411, t2212, t2221, v2222, t2522,
    t5222, v5522, t3313, t3331, v3333, t3633, t6333, v6633, t4414, t4441, v4444, t4744, t7444,
    v7744⟩

/-- All cells of the square. -/
def q3333Cells : List (Fin 8 × Fin 8 × Fin 5 × Fin 5) :=
  (q3333Values 0).map Prod.fst

/-- **Two biunitary families with the equation of two turns differ by a gauge and a symmetry.** -/
theorem q3333_gaugeEq {W' : Cells (Fin 8) (Fin 5) (Fin 5) (Fin 8)}
    (hW : q3333Graded.toSquare.IsBiunitary W) (hW' : q3333Graded.toSquare.IsBiunitary W')
    (hf : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ q3333Fork.turns W i j k = 0)
    (hf' : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ q3333Fork.turns W' i j k = 0) :
    ∃ σ : q3333Graded.Symmetry, GaugeEq (σ.comp W) W' := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W q3333Tree (by decide +kernel) (by decide +kernel)
  obtain ⟨g', hg'⟩ := exists_act_eq_norm W' q3333Tree (by decide +kernel) (by decide +kernel)
  obtain ⟨i, j, k, hij, hik, hjk, hT⟩ := hf
  obtain ⟨i', j', k', hij', hik', hjk', hT'⟩ := hf'
  obtain ⟨t, ht, hv⟩ := q3333_eq_values (hW.act g) (fun p hp => by rw [hg p hp]; simp) hij hik hjk
    (q3333Fork.turns_corner_act hT g)
  obtain ⟨t', ht', hv'⟩ := q3333_eq_values (hW'.act g') (fun p hp => by rw [hg' p hp]; simp) hij'
    hik' hjk' (q3333Fork.turns_corner_act hT' g')
  simp only [q3333Values, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hv hv'
  obtain ⟨σ, hσ⟩ : ∃ σ : q3333Graded.Symmetry, σ.comp (act g W) = act g' W' := by
    by_cases htt : t' = t
    · refine ⟨GradedSquare.Symmetry.refl q3333Graded, ?_⟩
      refine GradedSquare.Symmetry.comp_eq_of_mem _ (hW.act g) (hW'.act g') q3333Cells
        (by decide +kernel) ?_
      subst htt
      simp [q3333Cells, q3333Values, GradedSquare.Symmetry.comp, GradedSquare.Symmetry.refl, hv,
        hv']
    · obtain rfl : t' = -t := by
        rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> simp at htt ⊢
      refine ⟨q3333Exchange, ?_⟩
      refine GradedSquare.Symmetry.comp_eq_of_mem _ (hW.act g) (hW'.act g') q3333Cells
        (by decide +kernel) ?_
      simp [q3333Cells, q3333Values, GradedSquare.Symmetry.comp, q3333Exchange,
        Equiv.swap_apply_def, hv, hv']
  exact ⟨σ, σ.gaugeEq_comp_of_normal ⟨g, rfl⟩ ⟨g', rfl⟩ hσ⟩

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] [Ring 𝔅]
  [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- **Standard λ-lattices with the graphs `3333` and all duals fixed are isomorphic.** -/
theorem q3333Graded_isomorphic (hd : L.modulus = L'.modulus) (hst : L.IsStandard)
    (hst' : L'.IsStandard)
    {f : q3333Graded.topShape.V ≃ L.PrincipalVertex}
    {g : q3333Graded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : q3333Graded.topShape.V ≃ L'.PrincipalVertex}
    {g' : q3333Graded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L q3333Graded.topShape q3333Graded.bottomShape q3333Graded.sideShape f g)
    (h' : IsShapeMatching L' q3333Graded.topShape q3333Graded.bottomShape q3333Graded.sideShape
      f' g') : L.Isomorphic L' := by
  obtain ⟨F, E, hF, hE, ⟨V⟩⟩ := h.exists_frames
  obtain ⟨F', E', hF', hE', ⟨V'⟩⟩ := h'.exists_frames
  obtain ⟨σ, hσ⟩ := q3333_gaugeEq (q3333Graded.isBiunitary_values V)
    (q3333Graded.isBiunitary_values V') (q3333Fork.exists_turns_eq_zero hst h hF hE V)
    (q3333Fork.exists_turns_eq_zero hst' h' hF' hE' V')
  exact q3333Graded.isomorphic_of_gaugeEq hd (by decide) V V' σ hσ

end FarTopology.Subfactor

end
