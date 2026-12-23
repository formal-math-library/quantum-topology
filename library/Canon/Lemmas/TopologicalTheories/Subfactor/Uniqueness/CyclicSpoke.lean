import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.CyclicSpokeCorner
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FourFourFourTwo
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSwap

/-!
# The pair of the spoke `3333` with one pair of duals and its forked dual graph is rigid

The principal graph has four arms of length three, duality exchanges two of the three far ends.
The dual graph has a chain to depth three and there three branches: a vertex with no successor, one
with two and one with a path of length two. The index is `3 + √5`. A gauge makes twenty-one values
positive, the unitarity relations leave a phase with given real part, and the exchange of the two
exchanged arms exchanges the two choices.

## Main definitions

* `FarTopology.Subfactor.cyclicSpokeGraded`, `FarTopology.Subfactor.cyclicSpokeDual`: the square and
  that of the dual pair.

## Main results

* `FarTopology.Subfactor.cyclicSpoke_gaugeEq`: two biunitary families differ by a gauge and a
  symmetry.
* `FarTopology.Subfactor.cyclicSpokeGraded_isomorphic`,
  `FarTopology.Subfactor.cyclicSpokeDual_isomorphic`: the uniqueness.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

/-- The absolute value off the diagonal in the blocks at the fork. -/
def cyclicSpokeEdge : ℝ := √((q4442Side - 1) / q4442Side)

/-- The square of the absolute value at the fork. -/
theorem cyclicSpokeEdge_sq :
    cyclicSpokeEdge ^ 2 = (q4442Side - 1) / q4442Side ∧ 0 < cyclicSpokeEdge := by
  obtain ⟨hP, -⟩ := q4442_relations
  have h : 0 < (q4442Side - 1) / q4442Side := div_pos (by linarith) (by linarith)
  exact ⟨Real.sq_sqrt h.le, Real.sqrt_pos.2 h⟩

/-- The edges of the spoke `3333`. -/
def cyclicSpokeTop : Fin 8 → Fin 5 → Bool := fun x y =>
  (![[0], [0, 1], [1, 2], [1, 3], [1, 4], [2], [3], [4]] x : List (Fin 5)).contains y

/-- The same edges after duality, which exchanges two far ends. -/
def cyclicSpokeLeft : Fin 8 → Fin 5 → Bool := fun x z =>
  (![[0], [0, 1], [1, 2], [1, 3], [1, 4], [3], [2], [4]] x : List (Fin 5)).contains z

/-- The edges of the forked dual graph. -/
def cyclicSpokeFork : Fin 6 → Fin 5 → Bool := fun u z =>
  (![[0], [0, 1], [1], [1, 2, 3], [1, 4], [4]] u : List (Fin 5)).contains z

/-- The square with depths and bases. -/
abbrev cyclicSpokeGraded : GradedSquare (Fin 8) (Fin 5) (Fin 5) (Fin 6) where
  top := cyclicSpokeTop
  left := cyclicSpokeLeft
  right y u := cyclicSpokeFork u y
  bottom z u := cyclicSpokeFork u z
  wX := ![1, q4442Side, q4442Side, q4442Side, q4442Side, 1, 1, 1]
  wY := ![q4442Modulus, q4442Arm, q4442Modulus, q4442Modulus, q4442Modulus]
  wZ := ![q4442Modulus, q4442Arm, q4442Modulus, q4442Modulus, q4442Modulus]
  wU := ![1, q4442Side, q4442Side - 1, q4442Side + 1, q4442Side, 1]
  dX := ![0, 2, 4, 4, 4, 6, 6, 6]
  dY := ![1, 3, 5, 5, 5]
  dZ := ![1, 3, 5, 5, 5]
  dU := ![0, 2, 4, 4, 4, 6]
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

/-- The square of the dual pair, with the forked graph as principal graph. -/
abbrev cyclicSpokeDual : GradedSquare (Fin 6) (Fin 5) (Fin 5) (Fin 8) :=
  cyclicSpokeGraded.swap (by decide) (by decide)

/-- The exchange of the two exchanged arms. -/
def cyclicSpokeExchange : cyclicSpokeGraded.Symmetry where
  σX := (Equiv.swap 2 3).trans (Equiv.swap 5 6)
  σY := Equiv.swap 2 3
  σZ := Equiv.swap 2 3
  σU := Equiv.refl _
  top_eq := show ∀ x y, cyclicSpokeTop (((Equiv.swap 2 3).trans (Equiv.swap 5 6)) x)
    ((Equiv.swap 2 3) y) = cyclicSpokeTop x y by decide +kernel
  left_eq := show ∀ x z, cyclicSpokeLeft (((Equiv.swap 2 3).trans (Equiv.swap 5 6)) x)
    ((Equiv.swap 2 3) z) = cyclicSpokeLeft x z by decide +kernel
  right_eq := show ∀ y u, cyclicSpokeFork u ((Equiv.swap 2 3) y) = cyclicSpokeFork u y by
    decide +kernel
  bottom_eq := show ∀ z u, cyclicSpokeFork u ((Equiv.swap 2 3) z) = cyclicSpokeFork u z by
    decide +kernel
  dX_eq := by decide +kernel
  dY_eq := by decide +kernel
  dZ_eq := by decide +kernel
  dU_eq := by decide +kernel
  wX_eq x := by fin_cases x <;> simp [Equiv.swap_apply_def]
  wY_eq y := by fin_cases y <;> simp [Equiv.swap_apply_def]
  wZ_eq z := by fin_cases z <;> simp [Equiv.swap_apply_def]
  wU_eq _ := rfl
  x₀_eq := by decide +kernel
  u₀_eq := rfl

/-- Twenty-one cells, each with an edge that is on none of the later ones. -/
def cyclicSpokeTree :
    List ((Fin 8 × Fin 6 × Fin 5 × Fin 5) × Edge (Fin 8) (Fin 5) (Fin 5) (Fin 6)) :=
  [((1, 2, 1, 1), .inl (.inr (1, 2))),
    ((2, 3, 1, 2), .inl (.inl (2, 2))),
    ((2, 1, 1, 1), .inr (.inl (2, 1))),
    ((2, 3, 2, 1), .inl (.inl (2, 1))),
    ((3, 3, 1, 3), .inl (.inl (3, 3))),
    ((1, 3, 1, 1), .inl (.inr (1, 3))),
    ((3, 1, 1, 1), .inr (.inl (3, 1))),
    ((3, 3, 3, 1), .inl (.inl (3, 1))),
    ((4, 5, 4, 4), .inl (.inr (4, 5))),
    ((4, 4, 1, 4), .inl (.inl (4, 4))),
    ((1, 4, 1, 1), .inl (.inr (1, 4))),
    ((1, 1, 0, 1), .inl (.inl (1, 1))),
    ((0, 1, 0, 0), .inl (.inr (0, 1))),
    ((0, 0, 0, 0), .inl (.inl (0, 0))),
    ((1, 0, 0, 0), .inl (.inr (0, 0))),
    ((1, 1, 1, 0), .inl (.inl (1, 0))),
    ((4, 1, 1, 1), .inl (.inr (1, 1))),
    ((4, 4, 4, 1), .inl (.inl (4, 1))),
    ((7, 4, 4, 4), .inl (.inl (7, 4))),
    ((5, 3, 3, 2), .inl (.inl (5, 2))),
    ((6, 3, 2, 3), .inl (.inl (6, 3)))]

/-- The entry of the forked branch in the corner, in the phase `a`. -/
def cyclicSpokeMiddle (a : ℂ) : ℂ := ((q4442Side : ℂ) - 1 + 2 * a) / (q4442Side + 1)

/-- The entry of the long branch in the corner, in the phase `a`. -/
def cyclicSpokeFar (a : ℂ) : ℂ := -1 - ((q4442Side : ℂ) + 1) / q4442Side * a

/-- The normal form of the values, with the phase `a` of the corner. -/
def cyclicSpokeValues (a : ℂ) : List ((Fin 8 × Fin 6 × Fin 5 × Fin 5) × ℂ) :=
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((1, 0, 0, 0), 1),
    ((1, 1, 0, 0), -1 / (q4442Side : ℂ)), ((1, 1, 0, 1), (q4442Edge : ℂ)),
    ((1, 1, 1, 0), (q4442Edge : ℂ)), ((1, 1, 1, 1), 1 / (q4442Side : ℂ)),
    ((1, 2, 1, 1), 1), ((1, 3, 1, 1), 1), ((1, 4, 1, 1), 1), ((2, 1, 1, 1), 1),
    ((3, 1, 1, 1), 1), ((4, 1, 1, 1), 1), ((2, 2, 1, 1), a),
    ((2, 3, 1, 1), cyclicSpokeMiddle a), ((2, 4, 1, 1), cyclicSpokeFar a),
    ((3, 2, 1, 1), conj a), ((3, 3, 1, 1), cyclicSpokeMiddle (conj a)),
    ((3, 4, 1, 1), cyclicSpokeFar (conj a))] ++
  [((4, 2, 1, 1), 1), ((4, 3, 1, 1), -1), ((4, 4, 1, 1), 1 / (q4442Side : ℂ)),
    ((2, 3, 1, 2), (cyclicSpokeEdge : ℂ)), ((2, 3, 2, 1), (cyclicSpokeEdge : ℂ)),
    ((2, 3, 2, 2), -cyclicSpokeMiddle (conj a)), ((3, 3, 1, 3), (cyclicSpokeEdge : ℂ)),
    ((3, 3, 3, 1), (cyclicSpokeEdge : ℂ)), ((3, 3, 3, 3), -cyclicSpokeMiddle a),
    ((4, 4, 1, 4), (q4442Edge : ℂ)), ((4, 4, 4, 1), (q4442Edge : ℂ)),
    ((4, 4, 4, 4), -1 / (q4442Side : ℂ)), ((4, 5, 4, 4), 1), ((7, 4, 4, 4), 1),
    ((7, 5, 4, 4), 1), ((5, 3, 3, 2), 1), ((6, 3, 2, 3), 1)]

variable {W : Cells (Fin 8) (Fin 5) (Fin 5) (Fin 6)}

/-- The absolute values in the blocks of size two. -/
private theorem cyclicSpoke_norms (hW : cyclicSpokeGraded.toSquare.IsBiunitary W) :
    ‖W 1 1 0 1‖ = q4442Edge ∧ ‖W 1 1 1 0‖ = q4442Edge ∧ ‖W 4 4 1 4‖ = q4442Edge ∧
      ‖W 4 4 4 1‖ = q4442Edge ∧ ‖W 2 3 1 2‖ = cyclicSpokeEdge ∧
      ‖W 2 3 2 1‖ = cyclicSpokeEdge ∧ ‖W 3 3 1 3‖ = cyclicSpokeEdge ∧
      ‖W 3 3 3 1‖ = cyclicSpokeEdge := by
  obtain ⟨hP, hd, hP2, hd2, hdg, hg2, hg, -, -, hs2, hs⟩ := q4442_relations
  obtain ⟨he2, he⟩ := cyclicSpokeEdge_sq
  have hgd : q4442Arm = q4442Modulus * (q4442Side - 1) := rfl
  have hP0 : q4442Side ≠ 0 := by linarith
  have hP1 : q4442Side + 1 ≠ 0 := by linarith
  have mid : ∀ x z y, (x, z, y) ∈ ([(2, 1, 2), (2, 2, 1), (3, 1, 3), (3, 3, 1)] :
      List (Fin 8 × Fin 5 × Fin 5)) → ‖W x 3 z y‖ = cyclicSpokeEdge := by
    intro x z y h
    refine norm_eq_of_sq_eq he.le ?_
    rw [he2]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    have h' := hW.sum_norm_sq_X z y 3
      (by rcases h with h | h | h | h <;> simp [h] <;> decide)
      (by rcases h with h | h | h | h <;> simp [h] <;> decide)
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero] at h' <;>
      rw [hgd] at h' <;>
      field_simp at h' ⊢ <;>
      exact mul_left_cancel₀ hP1 (by linear_combination h' + (q4442Side - 1) * hd2)
  have diag : ∀ x : Fin 8, ∀ u : Fin 6, ∀ z y : Fin 5, (x, u, z, y) ∈ ([(1, 1, 0, 1), (1, 1, 1, 0),
      (4, 4, 1, 4), (4, 4, 4, 1)] : List (Fin 8 × Fin 6 × Fin 5 × Fin 5)) →
      ‖W x u z y‖ = q4442Edge := by
    intro x u z y h
    refine norm_eq_of_sq_eq hs.le ?_
    rw [hs2]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    have h' := hW.sum_norm_sq_X z y u
      (by rcases h with h | h | h | h <;> simp [h] <;> decide)
      (by rcases h with h | h | h | h <;> simp [h] <;> decide)
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero] at h' <;>
      field_simp at h' ⊢ <;>
      exact mul_left_cancel₀ hP0 (by linear_combination h' + hdg)
  exact ⟨diag 1 1 0 1 (by simp), diag 1 1 1 0 (by simp), diag 4 4 1 4 (by simp),
    diag 4 4 4 1 (by simp), mid 2 1 2 (by simp), mid 2 2 1 (by simp), mid 3 1 3 (by simp),
    mid 3 3 1 (by simp)⟩

/-- The values on `cyclicSpokeTree`. -/
private theorem cyclicSpoke_tree_values (hW : cyclicSpokeGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ cyclicSpokeTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (W 0 0 0 0 = 1 ∧ W 0 1 0 0 = 1 ∧ W 1 0 0 0 = 1 ∧ W 1 2 1 1 = 1 ∧ W 1 3 1 1 = 1 ∧
      W 1 4 1 1 = 1 ∧ W 2 1 1 1 = 1 ∧ W 3 1 1 1 = 1 ∧ W 4 1 1 1 = 1 ∧ W 4 5 4 4 = 1 ∧
      W 7 4 4 4 = 1 ∧ W 5 3 3 2 = 1 ∧ W 6 3 2 3 = 1) ∧
    (W 1 1 0 1 = q4442Edge ∧ W 1 1 1 0 = q4442Edge ∧ W 4 4 1 4 = q4442Edge ∧
      W 4 4 4 1 = q4442Edge) ∧
    W 2 3 1 2 = cyclicSpokeEdge ∧ W 2 3 2 1 = cyclicSpokeEdge ∧ W 3 3 1 3 = cyclicSpokeEdge ∧
      W 3 3 3 1 = cyclicSpokeEdge := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := cyclicSpoke_norms hW
  have n1 : ∀ {x u z y}, cyclicSpokeGraded.left x z = true → cyclicSpokeGraded.bottom z u = true →
      (∀ y', cyclicSpokeGraded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0100 : ‖W 0 1 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1000 : ‖W 1 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1211 : ‖W 1 2 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1311 : ‖W 1 3 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1411 : ‖W 1 4 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2111 : ‖W 2 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3111 : ‖W 3 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4111 : ‖W 4 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4544 : ‖W 4 5 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7444 : ‖W 7 4 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5332 : ‖W 5 3 3 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6323 : ‖W 6 3 2 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  simp only [cyclicSpokeTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, a0000, a0100, a1000, a1211, a1311, a1411, a2111, a3111, a4111, a4544,
    a7444, a5332, a6323, e1, e2, e3, e4, e5, e6, e7, e8, Complex.ofReal_one] at hn
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
    t20, t21⟩ := hn
  exact ⟨⟨t14, t13, t15, t1, t6, t11, t3, t7, t17, t9, t19, t20, t21⟩, ⟨t12, t16, t10, t18⟩, t2,
    t4, t5, t8⟩

/-- The values below the fork, the corner and its free phase. -/
private theorem cyclicSpoke_corner_values (hW : cyclicSpokeGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ cyclicSpokeTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (‖W 2 2 1 1‖ = 1 ∧ (q4442Side : ℂ) * (W 2 2 1 1 + conj (W 2 2 1 1)) = -(q4442Side + 1)) ∧
    W 1 1 0 0 = -1 / (q4442Side : ℂ) ∧ W 1 1 1 1 = 1 / (q4442Side : ℂ) ∧
    W 2 3 1 1 = cyclicSpokeMiddle (W 2 2 1 1) ∧ W 2 4 1 1 = cyclicSpokeFar (W 2 2 1 1) ∧
    W 3 2 1 1 = conj (W 2 2 1 1) ∧ W 3 3 1 1 = cyclicSpokeMiddle (conj (W 2 2 1 1)) ∧
    W 3 4 1 1 = cyclicSpokeFar (conj (W 2 2 1 1)) ∧ W 4 2 1 1 = 1 ∧ W 4 3 1 1 = -1 ∧
    W 4 4 1 1 = 1 / (q4442Side : ℂ) := by
  obtain ⟨⟨t0000, t0100, t1000, t1211, t1311, t1411, t2111, t3111, t4111, -⟩,
    ⟨t1101, t1110, t4414, -⟩, -⟩ := cyclicSpoke_tree_values hW hn
  obtain ⟨-, -, e3, -⟩ := cyclicSpoke_norms hW
  obtain ⟨hP, hd, hP2, hd2, hdg, hg2, hg, -, -, hs2, hs⟩ := q4442_relations
  have hPc : (q4442Side : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hsc : (q4442Edge : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have v1100 : W 1 1 0 0 = -1 / (q4442Side : ℂ) := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t0000, t1000, t0100] at h
    field_simp at h ⊢
    linear_combination h
  have v1111 : W 1 1 1 1 = 1 / (q4442Side : ℂ) := by
    have h := hW.sum_Y 1 1 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t1110, t1101, v1100] at h
    refine mul_right_cancel₀ hsc ?_
    linear_combination h
  have n1 : ∀ {x u z y}, cyclicSpokeGraded.left x z = true → cyclicSpokeGraded.bottom z u = true →
      (∀ y', cyclicSpokeGraded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have n4411 : ‖(q4442Side : ℂ) * W 4 4 1 1‖ = 1 := by
    have h := hW.sum_norm_sq_Y 4 4 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, e3, hs2] at h
    refine norm_eq_of_sq_eq zero_le_one ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp at h
    nlinarith [h, hP2]
  obtain ⟨ha, rfl', rfl'', hf, hh, hk, hl, he, hp⟩ := cyclic_spoke_corner (a := W 2 2 1 1)
    (e := W 2 3 1 1) (p := W 2 4 1 1) (c := W 3 2 1 1) (f := W 3 3 1 1) (q := W 3 4 1 1)
    (h := W 4 2 1 1) (k := W 4 3 1 1) (l := W 4 4 1 1) hP hP2
    (n1 (by decide) (by decide) (by decide)) (n1 (by decide) (by decide) (by decide))
    (n1 (by decide) (by decide) (by decide)) (n1 (by decide) (by decide) (by decide))
    (n1 (by decide) (by decide) (by decide)) (n1 (by decide) (by decide) (by decide)) n4411
    (by
      have h := hW.sum_U 1 1 2 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t1211, t1311, t1411, t2111, v1111] at h
      field_simp at h
      linear_combination h)
    (by
      have h := hW.sum_U 1 1 3 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t1211, t1311, t1411, t3111, v1111] at h
      field_simp at h
      linear_combination h)
    (by
      have h := hW.sum_U 1 1 4 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t1211, t1311, t1411, t4111, v1111] at h
      field_simp at h
      linear_combination h)
    (by
      have h := hW.sum_X 1 1 2 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t1211, t2111, t3111, t4111,
        v1111] at h
      field_simp at h ⊢
      linear_combination h)
    (by
      have h := hW.sum_X 1 1 4 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t1411, t2111, t3111, t4111,
        v1111] at h
      field_simp at h ⊢
      linear_combination h)
    (by
      have h := hW.sum_X 1 1 2 4 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t1211, t1411] at h
      exact mul_left_cancel₀ hPc (by linear_combination h))
  refine ⟨⟨n1 (by decide) (by decide) (by decide), ha⟩, v1100, v1111, he, hp, rfl', ?_, ?_, hh, hk,
    hl⟩
  · rw [hf, he, cyclicSpokeMiddle]
    simp [Complex.conj_ofReal, map_ofNat]
  · rw [rfl'', hp, cyclicSpokeFar]
    simp [Complex.conj_ofReal]

/-- **A normal family has the values `cyclicSpokeValues a`.** -/
theorem cyclicSpoke_eq_values (hW : cyclicSpokeGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ cyclicSpokeTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (q4442Side : ℂ) * (a + conj a) = -(q4442Side + 1) ∧
      ∀ p ∈ cyclicSpokeValues a, W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨⟨t0000, t0100, t1000, t1211, t1311, t1411, t2111, t3111, t4111, t4544, t7444, t5332,
    t6323⟩, ⟨t1101, t1110, t4414, t4441⟩, t2312, t2321, t3313, t3331⟩ :=
    cyclicSpoke_tree_values hW hn
  obtain ⟨⟨na, ha⟩, v1100, v1111, v2311, v2411, v3211, v3311, v3411, v4211, v4311, v4411⟩ :=
    cyclicSpoke_corner_values hW hn
  obtain ⟨hP, -, -, -, -, -, -, -, -, -, hs⟩ := q4442_relations
  have hPc : (q4442Side : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hsc : (q4442Edge : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hec : (cyclicSpokeEdge : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 cyclicSpokeEdge_sq.2.ne'
  refine ⟨W 2 2 1 1, na, ha, ?_⟩
  have hmid : ∀ b, conj (cyclicSpokeMiddle b) = cyclicSpokeMiddle (conj b) := fun b => by
    simp [cyclicSpokeMiddle, Complex.conj_ofReal, map_ofNat]
  have v2322 : W 2 3 2 2 = -cyclicSpokeMiddle (conj (W 2 2 1 1)) := by
    have h := hW.sum_Y 2 3 2 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t2321, t2312, v2311, hmid] at h
    refine mul_right_cancel₀ hec ?_
    linear_combination h
  have v3333 : W 3 3 3 3 = -cyclicSpokeMiddle (W 2 2 1 1) := by
    have h := hW.sum_Y 3 3 3 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t3331, t3313, v3311, hmid] at h
    refine mul_right_cancel₀ hec ?_
    linear_combination h
  have v4444 : W 4 4 4 4 = -1 / (q4442Side : ℂ) := by
    have h := hW.sum_Y 4 4 4 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t4441, t4414, v4411] at h
    refine mul_right_cancel₀ hsc ?_
    linear_combination h
  have v7544 : W 7 5 4 4 = 1 := by
    have h := hW.sum_U 4 4 7 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t7444, t4544, v4444] at h
    field_simp at h
    linear_combination h
  simp only [cyclicSpokeValues, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨t0000, t0100, t1000, v1100, t1101, t1110, v1111, t1211, t1311, t1411, t2111, t3111, t4111,
    trivial, v2311, v2411, v3211, v3311, v3411, v4211, v4311, v4411, t2312, t2321, v2322, t3313,
    t3331, v3333, t4414, t4441, v4444, t4544, t7444, v7544, t5332, t6323⟩

/-- All cells of the square. -/
def cyclicSpokeCells : List (Fin 8 × Fin 6 × Fin 5 × Fin 5) :=
  (cyclicSpokeValues 0).map Prod.fst

/-- **Two biunitary families differ by a gauge and a symmetry.** -/
theorem cyclicSpoke_gaugeEq {W' : Cells (Fin 8) (Fin 5) (Fin 5) (Fin 6)}
    (hW : cyclicSpokeGraded.toSquare.IsBiunitary W)
    (hW' : cyclicSpokeGraded.toSquare.IsBiunitary W') :
    ∃ σ : cyclicSpokeGraded.Symmetry, GaugeEq (σ.comp W) W' := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W cyclicSpokeTree (by decide +kernel) (by decide +kernel)
  obtain ⟨g', hg'⟩ := exists_act_eq_norm W' cyclicSpokeTree (by decide +kernel) (by decide +kernel)
  obtain ⟨a, na, ha, hv⟩ := cyclicSpoke_eq_values (hW.act g) fun p hp => by rw [hg p hp]; simp
  obtain ⟨a', na', ha', hv'⟩ :=
    cyclicSpoke_eq_values (hW'.act g') fun p hp => by rw [hg' p hp]; simp
  obtain ⟨hP, -⟩ := q4442_relations
  have hPc : (q4442Side : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hne : a + conj a ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at ha
    have := congrArg Complex.re ha
    simp at this
    linarith
  simp only [cyclicSpokeValues, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hv hv'
  obtain ⟨σ, hσ⟩ : ∃ σ : cyclicSpokeGraded.Symmetry, σ.comp (act g W) = act g' W' := by
    rcases eq_or_eq_swap_of_add_eq na ((RCLike.norm_conj a).trans na) na'
        ((RCLike.norm_conj a').trans na') (mul_left_cancel₀ hPc (ha.trans ha'.symm)) hne with
      ⟨h, -⟩ | ⟨h, -⟩
    · refine ⟨GradedSquare.Symmetry.refl cyclicSpokeGraded, ?_⟩
      refine GradedSquare.Symmetry.comp_eq_of_mem _ (hW.act g) (hW'.act g') cyclicSpokeCells
        (by decide +kernel) ?_
      subst h
      simp [cyclicSpokeCells, cyclicSpokeValues, GradedSquare.Symmetry.comp,
        GradedSquare.Symmetry.refl, hv, hv']
    · obtain rfl : a' = conj a := by rw [h, Complex.conj_conj]
      refine ⟨cyclicSpokeExchange, ?_⟩
      refine GradedSquare.Symmetry.comp_eq_of_mem _ (hW.act g) (hW'.act g') cyclicSpokeCells
        (by decide +kernel) ?_
      simp [cyclicSpokeCells, cyclicSpokeValues, GradedSquare.Symmetry.comp, cyclicSpokeExchange,
        Equiv.swap_apply_def, hv, hv']
  exact ⟨σ, σ.gaugeEq_comp_of_normal ⟨g, rfl⟩ ⟨g', rfl⟩ hσ⟩

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] [Ring 𝔅]
  [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- **Uniqueness for the spoke with one pair of duals.** Two λ-lattices of one modulus whose graphs
are matched with the square are isomorphic. -/
theorem cyclicSpokeGraded_isomorphic (hd : L.modulus = L'.modulus)
    {f : cyclicSpokeGraded.topShape.V ≃ L.PrincipalVertex}
    {g : cyclicSpokeGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : cyclicSpokeGraded.topShape.V ≃ L'.PrincipalVertex}
    {g' : cyclicSpokeGraded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L cyclicSpokeGraded.topShape cyclicSpokeGraded.bottomShape
      cyclicSpokeGraded.sideShape f g)
    (h' : IsShapeMatching L' cyclicSpokeGraded.topShape cyclicSpokeGraded.bottomShape
      cyclicSpokeGraded.sideShape f' g') : L.Isomorphic L' :=
  cyclicSpokeGraded.isomorphic_of_isShapeMatching hd (by decide)
    (fun _ _ => cyclicSpoke_gaugeEq) h h'

/-- **Uniqueness for the dual pair.** Two λ-lattices of one modulus whose graphs are matched with
the exchanged square are isomorphic. -/
theorem cyclicSpokeDual_isomorphic (hd : L.modulus = L'.modulus)
    {f : cyclicSpokeDual.topShape.V ≃ L.PrincipalVertex}
    {g : cyclicSpokeDual.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : cyclicSpokeDual.topShape.V ≃ L'.PrincipalVertex}
    {g' : cyclicSpokeDual.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L cyclicSpokeDual.topShape cyclicSpokeDual.bottomShape
      cyclicSpokeDual.sideShape f g)
    (h' : IsShapeMatching L' cyclicSpokeDual.topShape cyclicSpokeDual.bottomShape
      cyclicSpokeDual.sideShape f' g') : L.Isomorphic L' :=
  cyclicSpokeDual.isomorphic_of_isShapeMatching hd (by decide)
    (fun _ _ => cyclicSpokeGraded.rigid_swap fun _ _ => cyclicSpoke_gaugeEq) h h'

end FarTopology.Subfactor

end
