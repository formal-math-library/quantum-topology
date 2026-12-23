import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TwoDTwoSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AffineSquare

/-!
# The square of the quotient of the free composition of `A₃` and `A₄` with `k = 2`

The principal graph is a vertex with two univalent neighbours and one more neighbour of depth two,
which goes on to one univalent vertex and one vertex of depth three; above the latter are two
vertices of depth four with a common successor. The dual graph has two vertices of depth two, four
of depth four and one of depth six; duality exchanges two of those of depth four. The index is
`3 + √5`. A gauge makes twenty-two values positive and the unitarity relations give the others
but one, a phase free of the gauge, whose sign is exchanged by the symmetry of the two vertices of
depth four. So two families with a real phase differ by a gauge and a symmetry.

## Main definitions

* `FarTopology.Subfactor.flipQuotientGraded`: the square.
* `FarTopology.Subfactor.flipQuotientPhase`: the phase.
* `FarTopology.Subfactor.flipQuotientValues`: the normal form of the values with this phase.

## Main results

* `FarTopology.Subfactor.exists_flipQuotient_normal`: the normal form.
* `FarTopology.Subfactor.flipQuotient_gaugeEq`: two families with phases of square one differ by a
  gauge and a symmetry.
* `FarTopology.Subfactor.flipQuotientGraded_isomorphic`: the uniqueness given the phases.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

/-- The edges of the principal graph. -/
def flipQuotientTop : Fin 5 → Fin 4 → Bool := fun x y =>
  (![[0], [0], [0, 1, 2], [2, 3], [2, 3]] x : List (Fin 4)).contains y

/-- The edges of the dual graph. -/
def flipQuotientBottom : Fin 8 → Fin 4 → Bool := fun u z =>
  (![[0], [0, 1], [0, 2], [1, 3], [2], [2, 3], [2], [3]] u : List (Fin 4)).contains z

/-- The square with depths and bases. -/
abbrev flipQuotientGraded : GradedSquare (Fin 5) (Fin 4) (Fin 4) (Fin 8) where
  top := flipQuotientTop
  left := flipQuotientTop
  right y u := flipQuotientBottom (Equiv.swap 3 6 u) y
  bottom z u := flipQuotientBottom u z
  wX := ![1, 1, 2 * (1 + twoDTwoInv), 2 + twoDTwoInv, 2 + twoDTwoInv]
  wY := ![q4442Modulus, q4442Modulus * twoDTwoInv, q4442Modulus * (1 + twoDTwoInv), q4442Modulus]
  wZ := ![q4442Modulus, q4442Modulus * twoDTwoInv, q4442Modulus * (1 + twoDTwoInv), q4442Modulus]
  wU := ![1, 1 + twoDTwoInv, 2 + twoDTwoInv, 1 + twoDTwoInv, 1 + twoDTwoInv, 2 + twoDTwoInv,
    1 + twoDTwoInv, 1]
  dX := ![0, 2, 2, 4, 4]
  dY := ![1, 3, 3, 5]
  dZ := ![1, 3, 3, 5]
  dU := ![0, 2, 2, 4, 4, 4, 4, 6]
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
    fin_cases x <;> simp <;> linarith
  wY_pos y := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    obtain ⟨-, hd, -⟩ := q4442_relations
    have := mul_pos hd hi
    have := mul_pos hd (show 0 < 1 + twoDTwoInv by linarith)
    fin_cases y <;> simp <;> linarith
  wZ_pos z := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    obtain ⟨-, hd, -⟩ := q4442_relations
    have := mul_pos hd hi
    have := mul_pos hd (show 0 < 1 + twoDTwoInv by linarith)
    fin_cases z <;> simp <;> linarith
  wU_pos u := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    fin_cases u <;> simp <;> linarith

/-- The symmetry exchanging the two vertices of depth four of the principal graph. -/
def flipQuotientSwap : flipQuotientGraded.Symmetry where
  σX := Equiv.swap 3 4
  σY := Equiv.refl _
  σZ := Equiv.refl _
  σU := Equiv.refl _
  top_eq := by decide
  left_eq := by decide
  right_eq := by decide
  bottom_eq := by decide
  dX_eq := by decide
  dY_eq _ := rfl
  dZ_eq _ := rfl
  dU_eq _ := rfl
  wX_eq x := by fin_cases x <;> simp [Equiv.swap_apply_def]
  wY_eq _ := rfl
  wZ_eq _ := rfl
  wU_eq _ := rfl
  x₀_eq := by decide
  u₀_eq := rfl

/-- The phase of the cell between the two middle vertices against the border, free of the
gauge. -/
def flipQuotientPhase (W : Cells (Fin 5) (Fin 4) (Fin 4) (Fin 8)) : ℂ :=
  W 0 0 0 0 * conj (W 0 2 0 0) * conj (W 2 0 0 0) * W 2 2 0 2 * W 2 2 2 0 * conj (W 2 4 2 2) *
    conj (W 3 2 2 2) * W 3 4 2 2

/-- Twenty-two cells, each with an edge that is on none of the later ones. -/
def flipQuotientTree :
    List ((Fin 5 × Fin 8 × Fin 4 × Fin 4) × Edge (Fin 5) (Fin 4) (Fin 4) (Fin 8)) :=
  [((0, 2, 0, 0), .inr (.inr (0, 2))),
    ((1, 0, 0, 0), .inl (.inl (1, 0))),
    ((2, 1, 0, 1), .inr (.inr (1, 1))),
    ((0, 1, 0, 0), .inl (.inr (0, 1))),
    ((0, 0, 0, 0), .inl (.inl (0, 0))),
    ((2, 0, 0, 0), .inl (.inr (0, 0))),
    ((2, 1, 1, 0), .inl (.inl (2, 0))),
    ((2, 2, 0, 2), .inl (.inr (0, 2))),
    ((2, 3, 1, 2), .inl (.inr (1, 3))),
    ((2, 6, 2, 1), .inl (.inl (2, 1))),
    ((3, 5, 3, 2), .inl (.inr (3, 5))),
    ((2, 5, 2, 2), .inr (.inr (2, 5))),
    ((2, 4, 2, 2), .inl (.inl (2, 2))),
    ((3, 4, 2, 2), .inl (.inr (2, 4))),
    ((3, 6, 2, 3), .inl (.inr (2, 6))),
    ((3, 7, 3, 3), .inl (.inr (3, 7))),
    ((3, 3, 3, 2), .inr (.inl (3, 3))),
    ((3, 2, 2, 2), .inl (.inl (3, 2))),
    ((3, 5, 2, 3), .inl (.inl (3, 3))),
    ((4, 2, 2, 2), .inl (.inr (2, 2))),
    ((4, 3, 3, 2), .inl (.inl (4, 2))),
    ((4, 5, 2, 3), .inl (.inl (4, 3)))]

/-- The normal form of the values with the phase `q`. -/
def flipQuotientValues (q : ℂ) : List ((Fin 5 × Fin 8 × Fin 4 × Fin 4) × ℂ) :=
  let i : ℂ := twoDTwoInv
  let r : ℂ := twoDTwoRoot
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((0, 2, 0, 0), 1), ((1, 0, 0, 0), 1), ((1, 1, 0, 0), 1),
    ((1, 2, 0, 0), -1), ((2, 0, 0, 0), 1), ((2, 1, 0, 0), -i), ((2, 1, 0, 1), r),
    ((2, 1, 1, 0), r), ((2, 1, 1, 1), i), ((2, 2, 0, 0), 0), ((2, 2, 0, 2), 1),
    ((2, 2, 2, 0), q), ((2, 2, 2, 2), 0), ((2, 3, 1, 2), 1), ((2, 4, 2, 2), 1),
    ((2, 5, 2, 2), 1), ((2, 6, 2, 1), 1)] ++
  [((3, 2, 2, 2), 1), ((3, 3, 3, 2), 1), ((3, 4, 2, 2), 1), ((3, 5, 2, 2), -i),
    ((3, 5, 2, 3), r), ((3, 5, 3, 2), r), ((3, 5, 3, 3), i), ((3, 6, 2, 3), 1),
    ((3, 7, 3, 3), 1), ((4, 2, 2, 2), 1), ((4, 3, 3, 2), 1), ((4, 4, 2, 2), -1),
    ((4, 5, 2, 2), i), ((4, 5, 2, 3), r), ((4, 5, 3, 2), -r), ((4, 5, 3, 3), i),
    ((4, 6, 2, 3), -1), ((4, 7, 3, 3), -1)]

variable {W W' : Cells (Fin 5) (Fin 4) (Fin 4) (Fin 8)}

/-- The phase is free of the gauge. -/
theorem flipQuotientPhase_eq_of_gaugeEq (h : GaugeEq W W') :
    flipQuotientPhase W' = flipQuotientPhase W := by
  obtain ⟨g, rfl⟩ := h
  simp only [flipQuotientPhase, act, phase, Circle.coe_mul, map_mul, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv]
  field_simp

/-- The absolute values on the tree. -/
private theorem flipQuotient_norms (hW : flipQuotientGraded.toSquare.IsBiunitary W) :
    (∀ x u z y, (x, u, z, y) ∈ ([(0, 0, 0, 0), (0, 1, 0, 0), (0, 2, 0, 0), (1, 0, 0, 0),
      (1, 1, 0, 0), (1, 2, 0, 0), (2, 0, 0, 0), (2, 3, 1, 2), (2, 4, 2, 2), (2, 5, 2, 2),
      (2, 6, 2, 1), (3, 2, 2, 2), (3, 3, 3, 2), (3, 4, 2, 2), (3, 6, 2, 3), (3, 7, 3, 3),
      (4, 2, 2, 2), (4, 3, 3, 2), (4, 4, 2, 2), (4, 6, 2, 3), (4, 7, 3, 3)] :
        List (Fin 5 × Fin 8 × Fin 4 × Fin 4)) → ‖W x u z y‖ = 1) ∧
    (‖W 2 1 0 1‖ = twoDTwoRoot ∧ ‖W 2 1 1 0‖ = twoDTwoRoot) ∧
    (‖W 2 2 0 2‖ = 1 ∧ W 2 2 0 0 = 0 ∧ ‖W 2 2 2 0‖ = 1 ∧ W 2 2 2 2 = 0) := by
  obtain ⟨hi, hi2, hP, hd2, hr2, hr, -, -⟩ := twoDTwo_relations
  have h10 : (1 : ℝ) + twoDTwoInv ≠ 0 := by linarith
  have h20 : (2 : ℝ) + twoDTwoInv ≠ 0 := by linarith
  have a : ‖W 2 1 0 1‖ ^ 2 = twoDTwoInv := by
    have h := hW.sum_norm_sq_X 0 1 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
    field_simp at h
    grind
  have b : ‖W 2 1 1 0‖ ^ 2 = twoDTwoInv := by
    have h := hW.sum_norm_sq_X 1 0 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
    field_simp at h
    grind
  have c : ‖W 2 2 0 2‖ ^ 2 = 1 := by
    have h := hW.sum_norm_sq_X 0 2 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
    field_simp at h
    grind
  have z : W 2 2 0 0 = 0 := by
    have h := hW.sum_norm_sq_Y 2 2 0 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, c] at h
    exact h
  have e : ‖W 2 2 2 0‖ ^ 2 = 1 := by
    have h := hW.sum_norm_sq_Z 2 2 0 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, z] at h
    simp [h]
  have z' : W 2 2 2 2 = 0 := by
    have h := hW.sum_norm_sq_Y 2 2 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, e] at h
    exact h
  refine ⟨fun x u z y h => ?_, ⟨norm_eq_of_sq_eq hr.le (by rw [a, hr2]),
    norm_eq_of_sq_eq hr.le (by rw [b, hr2])⟩,
    norm_eq_of_sq_eq zero_le_one (by rw [c, one_pow]), z,
    norm_eq_of_sq_eq zero_le_one (by rw [e, one_pow]), z'⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
    exact hW.norm_eq_one (by decide) (by decide) (by decide)

/-- A family that is positive on the tree has the values `flipQuotientValues` at its cell between
the two middle vertices, which is a phase. -/
private theorem flipQuotient_eq_values (hW : flipQuotientGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ flipQuotientTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    flipQuotientPhase W = W 2 2 2 0 ∧ W 2 2 2 0 * conj (W 2 2 2 0) = 1 ∧
      ∀ p ∈ flipQuotientValues (W 2 2 2 0), W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨one, ⟨a0, b0⟩, c0, z, e0, z'⟩ := flipQuotient_norms hW
  obtain ⟨hi, hi2, hP, hd2, hr2, hr, -, -⟩ := twoDTwo_relations
  have hic : (twoDTwoInv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hi.ne'
  have hrc : (twoDTwoRoot : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h1c : (1 : ℂ) + twoDTwoInv ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    linarith
  have h2c : (2 : ℂ) + twoDTwoInv ≠ 0 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    linarith
  have hi2c : (twoDTwoInv : ℂ) ^ 2 + twoDTwoInv = 1 := by exact_mod_cast hi2
  have hr2c : (twoDTwoRoot : ℂ) ^ 2 = twoDTwoInv := by exact_mod_cast hr2
  have r3 : ‖W 3 5 2 3‖ = twoDTwoRoot ∧ ‖W 4 5 2 3‖ = twoDTwoRoot ∧
      ‖W 3 5 3 2‖ = twoDTwoRoot := by
    have n : ∀ x, x = 3 ∨ x = 4 → ‖W x 6 2 3‖ = 1 := fun x hx =>
      hW.norm_eq_one (by rcases hx with rfl | rfl <;> decide) (by decide)
        (by rcases hx with rfl | rfl <;> decide)
    have h := hW.sum_norm_sq_U 2 3 3 (by decide) (by decide)
    have h' := hW.sum_norm_sq_U 2 3 4 (by decide) (by decide)
    have h'' := hW.sum_norm_sq_U 3 2 3 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, n,
      one 3 3 3 2 (by simp)] at h h' h''
    field_simp at h h' h''
    refine ⟨?_, ?_, ?_⟩ <;> refine norm_eq_of_sq_eq hr.le ?_ <;> rw [hr2] <;> grind
  simp only [flipQuotientTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, a0, b0, c0, r3.1, r3.2.1, r3.2.2, one 0 2 0 0 (by simp),
    one 1 0 0 0 (by simp), one 0 1 0 0 (by simp), one 0 0 0 0 (by simp), one 2 0 0 0 (by simp),
    one 2 3 1 2 (by simp), one 2 6 2 1 (by simp), one 2 5 2 2 (by simp), one 2 4 2 2 (by simp),
    one 3 4 2 2 (by simp), one 3 6 2 3 (by simp), one 3 7 3 3 (by simp), one 3 3 3 2 (by simp),
    one 3 2 2 2 (by simp), one 4 2 2 2 (by simp), one 4 3 3 2 (by simp), Complex.ofReal_one] at hn
  obtain ⟨t0200, t1000, t2101, t0100, t0000, t2000, t2110, t2202, t2312, t2621, t3532, t2522,
    t2422, t3422, t3623, t3733, t3332, t3222, t3523, t4222, t4332, t4523⟩ := hn
  have v1200 : W 1 2 0 0 = -1 := by
    have h := hW.sum_X 0 0 0 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t0000, t0200, t1000, t2000, z] at h
    refine RingHom.injective (starRingEnd ℂ) ?_
    rw [map_neg, map_one]
    linear_combination h
  have v1100 : W 1 1 0 0 = 1 := by
    have h := hW.sum_U 0 0 0 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_eight, hW.eq_zero, t0000, t0100, t0200, t1000,
      v1200] at h
    refine (RingHom.injective (starRingEnd ℂ)) ?_
    rw [map_one]
    exact mul_left_cancel₀ h1c (by linear_combination h)
  have v2100 : W 2 1 0 0 = -(twoDTwoInv : ℂ) := by
    have h := hW.sum_X 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t0000, t0100, t1000, v1100, t2000] at h
    exact mul_left_cancel₀ h1c (by linear_combination h / 2 + hi2c)
  have v2111 : W 2 1 1 1 = (twoDTwoInv : ℂ) := by
    have h := hW.sum_Y 2 1 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, v2100, t2101, t2110] at h
    exact mul_left_cancel₀ hrc (by linear_combination h)
  have v4422 : W 4 4 2 2 = -1 := by
    have h := hW.sum_X 2 2 4 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t3222, t4222, t3422, z'] at h
    exact mul_left_cancel₀ h2c (by linear_combination h)
  have s22 : W 3 5 2 2 + W 4 5 2 2 = 0 := by
    have h := hW.sum_X 2 2 5 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t3222, t4222, z'] at h
    exact mul_left_cancel₀ h2c (by linear_combination h)
  have d22 : W 3 5 2 2 - W 4 5 2 2 = -2 * (twoDTwoInv : ℂ) := by
    have h := hW.sum_X 2 2 5 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t2522, t2422, t3422, v4422] at h
    exact mul_left_cancel₀ h2c (by linear_combination h + 2 * hi2c)
  have v3522 : W 3 5 2 2 = -(twoDTwoInv : ℂ) := by linear_combination (s22 + d22) / 2
  have v4522 : W 4 5 2 2 = (twoDTwoInv : ℂ) := by linear_combination (s22 - d22) / 2
  have v4623 : W 4 6 2 3 = -1 := by
    have h := hW.sum_X 2 3 6 5 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t3523, t4523, t3623] at h
    exact mul_left_cancel₀ (mul_ne_zero h2c hrc) (by linear_combination h)
  have v4532 : W 4 5 3 2 = -(twoDTwoRoot : ℂ) := by
    have h := hW.sum_X 3 2 5 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t3532, t3332, t4332] at h
    exact mul_left_cancel₀ h2c (by linear_combination h)
  have v3533 : W 3 5 3 3 = (twoDTwoInv : ℂ) := by
    have h := hW.sum_Y 3 5 3 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, v3522, t3523, t3532] at h
    exact mul_left_cancel₀ hrc (by linear_combination h)
  have v4533 : W 4 5 3 3 = (twoDTwoInv : ℂ) := by
    have h := hW.sum_Y 4 5 3 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, v4522, t4523, v4532] at h
    exact mul_left_cancel₀ hrc (by linear_combination h)
  have v4733 : W 4 7 3 3 = -1 := by
    have h := hW.sum_X 3 3 7 5 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, v3533, v4533, t3733] at h
    exact mul_left_cancel₀ (mul_ne_zero h2c hic) (by linear_combination h)
  refine ⟨?_, by rw [Complex.mul_conj', e0]; simp, ?_⟩
  · simp [flipQuotientPhase, t0000, t0200, t2000, t2202, t2422, t3222, t3422]
  · simp only [flipQuotientValues, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨t0000, t0100, t0200, t1000, v1100, v1200, t2000, v2100, t2101, t2110, v2111, z, t2202,
      trivial, z', t2312, t2422, t2522, t2621, t3222, t3332, t3422, v3522, t3523, t3532, v3533,
      t3623,
      t3733, t4222, t4332, v4422, v4522, t4523, v4532, v4533, v4623, v4733⟩

/-- **The normal form.** A biunitary family is a gauge away from one with the values
`flipQuotientValues` at its phase, and the phase has absolute value one. -/
theorem exists_flipQuotient_normal (hW : flipQuotientGraded.toSquare.IsBiunitary W) :
    ∃ N, GaugeEq W N ∧ flipQuotientGraded.toSquare.IsBiunitary N ∧
      flipQuotientPhase W * conj (flipQuotientPhase W) = 1 ∧
      ∀ p ∈ flipQuotientValues (flipQuotientPhase W),
        N p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W flipQuotientTree (by decide +kernel) (by decide +kernel)
  obtain ⟨h₁, h₂, h₃⟩ := flipQuotient_eq_values (hW.act g) fun p hp => by rw [hg p hp]; simp
  have h := (flipQuotientPhase_eq_of_gaugeEq (⟨g, rfl⟩ : GaugeEq W (act g W))).symm.trans h₁
  exact ⟨act g W, ⟨g, rfl⟩, hW.act g, h ▸ h₂, h ▸ h₃⟩

/-- Two families with one phase differ by a gauge. -/
theorem flipQuotient_gaugeEq_of_phase_eq (hW : flipQuotientGraded.toSquare.IsBiunitary W)
    (hW' : flipQuotientGraded.toSquare.IsBiunitary W')
    (h : flipQuotientPhase W = flipQuotientPhase W') : GaugeEq W W' := by
  obtain ⟨N, hg, hN, -, hv⟩ := exists_flipQuotient_normal hW
  obtain ⟨N', hg', hN', -, hv'⟩ := exists_flipQuotient_normal hW'
  rw [← h] at hv'
  obtain rfl : N = N' := hN.ext_mem hN'
    ((flipQuotientValues (flipQuotientPhase W)).map Prod.fst)
    (by
      rw [show (flipQuotientValues (flipQuotientPhase W)).map Prod.fst =
        [(0, 0, 0, 0), (0, 1, 0, 0), (0, 2, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (1, 2, 0, 0),
          (2, 0, 0, 0), (2, 1, 0, 0), (2, 1, 0, 1), (2, 1, 1, 0), (2, 1, 1, 1), (2, 2, 0, 0),
          (2, 2, 0, 2), (2, 2, 2, 0), (2, 2, 2, 2), (2, 3, 1, 2), (2, 4, 2, 2), (2, 5, 2, 2),
          (2, 6, 2, 1), (3, 2, 2, 2), (3, 3, 3, 2), (3, 4, 2, 2), (3, 5, 2, 2), (3, 5, 2, 3),
          (3, 5, 3, 2), (3, 5, 3, 3), (3, 6, 2, 3), (3, 7, 3, 3), (4, 2, 2, 2), (4, 3, 3, 2),
          (4, 4, 2, 2), (4, 5, 2, 2), (4, 5, 2, 3), (4, 5, 3, 2), (4, 5, 3, 3), (4, 6, 2, 3),
          (4, 7, 3, 3)] from rfl]
      decide +kernel)
    (List.forall_mem_map.2 fun p hp => (hv p hp).trans (hv' p hp).symm)
  exact hg.trans hg'.symm

/-- The symmetry changes the sign of the phase. -/
theorem flipQuotientPhase_comp (hW : flipQuotientGraded.toSquare.IsBiunitary W) :
    flipQuotientPhase (flipQuotientSwap.comp W) = -flipQuotientPhase W := by
  obtain ⟨N, hg, -, -, hv⟩ := exists_flipQuotient_normal hW
  rw [← flipQuotientPhase_eq_of_gaugeEq (flipQuotientSwap.gaugeEq_comp hg)]
  simp only [flipQuotientValues, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hv
  simp [flipQuotientPhase, flipQuotientSwap, GradedSquare.Symmetry.comp, Equiv.swap_apply_def, hv]

/-- **Two families with phases of square one differ by a gauge and a symmetry.** -/
theorem flipQuotient_gaugeEq (hW : flipQuotientGraded.toSquare.IsBiunitary W)
    (hW' : flipQuotientGraded.toSquare.IsBiunitary W') (h : flipQuotientPhase W ^ 2 = 1)
    (h' : flipQuotientPhase W' ^ 2 = 1) :
    ∃ σ : flipQuotientGraded.Symmetry, GaugeEq (σ.comp W) W' := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans h'.symm) with e | e
  · exact flipQuotientGraded.exists_symmetry_gaugeEq (flipQuotient_gaugeEq_of_phase_eq hW hW' e)
  · exact ⟨flipQuotientSwap, flipQuotient_gaugeEq_of_phase_eq
      (flipQuotientSwap.isBiunitary_comp hW) hW' (by rw [flipQuotientPhase_comp hW, e, neg_neg])⟩

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] [Ring 𝔅]
  [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
  {F : RowFrame L 0 flipQuotientGraded.topShape} {E : RowFrame L 1 flipQuotientGraded.bottomShape}
  {F' : RowFrame L' 0 flipQuotientGraded.topShape}
  {E' : RowFrame L' 1 flipQuotientGraded.bottomShape}

/-- **Uniqueness given the phases.** λ-lattices of one modulus with frames along the square whose
phases have square one are isomorphic. -/
theorem flipQuotientGraded_isomorphic (hd : L.modulus = L'.modulus)
    (V : VertFrame F E flipQuotientGraded.sideShape)
    (V' : VertFrame F' E' flipQuotientGraded.sideShape)
    (h : flipQuotientPhase (flipQuotientGraded.values V) ^ 2 = 1)
    (h' : flipQuotientPhase (flipQuotientGraded.values V') ^ 2 = 1) : L.Isomorphic L' := by
  obtain ⟨σ, hσ⟩ := flipQuotient_gaugeEq (flipQuotientGraded.isBiunitary_values V)
    (flipQuotientGraded.isBiunitary_values V') h h'
  exact flipQuotientGraded.isomorphic_of_gaugeEq hd (by decide) V V' σ hσ

end FarTopology.Subfactor

end
