import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TwoDTwoSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AffineSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSymmetry

/-!
# The square of the third quotient of the free composition of `A₃` and `A₄`

One graph has even vertices of depths `0, 2, 2, 4, 6, 6`, the other twelve up to depth `8`. After a
gauge the biunitary values are determined by one phase, a product of twelve cells free of the
gauge, and the exchange of the two vertices of depth six changes its sign. So two families whose
phases square to one differ by a gauge and a symmetry.

## Main definitions

* `FarTopology.Subfactor.thirdQuotientGraded`: the square.
* `FarTopology.Subfactor.thirdQuotientPhase`: the phase.

## Main results

* `FarTopology.Subfactor.exists_act_eq_thirdQuotientValues`: the normal form in the phase.
* `FarTopology.Subfactor.thirdQuotient_gaugeEq`: the uniqueness of the values of real phase.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

/-- The edges of the graph with six even vertices. -/
def thirdQuotientTop : Fin 6 → Fin 6 → Bool := fun x y =>
  (![[0], [0], [0, 1, 2], [2, 3, 4], [4, 5], [4, 5]] x : List (Fin 6)).contains y

/-- The edges of the graph with twelve even vertices. -/
def thirdQuotientBottom : Fin 12 → Fin 6 → Bool := fun u z =>
  (![[0], [0, 2], [0, 1], [2, 4], [2], [1, 3], [4], [4, 5], [4], [3, 5], [3], [5]] u :
    List (Fin 6)).contains z

/-- The same edges after duality, which exchanges two pairs of even vertices. -/
def thirdQuotientRight : Fin 12 → Fin 6 → Bool := fun u y =>
  (![[0], [0, 2], [0, 1], [2, 4], [1, 3], [2], [4], [4, 5], [3, 5], [4], [3], [5]] u :
    List (Fin 6)).contains y

/-- The square with depths and bases. -/
abbrev thirdQuotientGraded : GradedSquare (Fin 6) (Fin 6) (Fin 6) (Fin 12) where
  top := thirdQuotientTop
  left := thirdQuotientTop
  right y u := thirdQuotientRight u y
  bottom z u := thirdQuotientBottom u z
  wX := ![1, 1, 2 + 2 * twoDTwoInv, 4 + 2 * twoDTwoInv, 3 + 2 * twoDTwoInv, 3 + 2 * twoDTwoInv]
  wY := ![q4442Modulus, q4442Modulus * twoDTwoInv, q4442Modulus * (1 + twoDTwoInv), q4442Modulus,
    q4442Modulus * (2 + twoDTwoInv), q4442Modulus * (1 + twoDTwoInv)]
  wZ := ![q4442Modulus, q4442Modulus * twoDTwoInv, q4442Modulus * (1 + twoDTwoInv), q4442Modulus,
    q4442Modulus * (2 + twoDTwoInv), q4442Modulus * (1 + twoDTwoInv)]
  wU := ![1, 2 + twoDTwoInv, 1 + twoDTwoInv, 3 + 2 * twoDTwoInv, 1 + twoDTwoInv, 1 + twoDTwoInv,
    2 + twoDTwoInv, 3 + 2 * twoDTwoInv, 2 + twoDTwoInv, 2 + twoDTwoInv, 1, 1 + twoDTwoInv]
  dX := ![0, 2, 2, 4, 6, 6]
  dY := ![1, 3, 3, 5, 5, 7]
  dZ := ![1, 3, 3, 5, 5, 7]
  dU := ![0, 2, 2, 4, 4, 4, 6, 6, 6, 6, 6, 8]
  x₀ := 0
  u₀ := 0
  dX_base := rfl
  dU_base := rfl
  even_dX := by decide
  odd_dY := by decide
  odd_dZ := by decide
  even_dU := by decide
  dist_top := by decide +kernel
  dist_bottom := by decide +kernel
  dist_left := by decide +kernel
  dist_right := by decide +kernel
  wX_pos x := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    fin_cases x <;> simp <;> linarith
  wY_pos y := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    obtain ⟨-, hd, -⟩ := q4442_relations
    fin_cases y <;> simp <;> nlinarith
  wZ_pos z := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    obtain ⟨-, hd, -⟩ := q4442_relations
    fin_cases z <;> simp <;> nlinarith
  wU_pos u := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    fin_cases u <;> simp <;> linarith

/-- The exchange of the two vertices of depth six of the smaller graph. -/
def thirdQuotientExchange : thirdQuotientGraded.Symmetry where
  σX := Equiv.swap 4 5
  σY := Equiv.refl _
  σZ := Equiv.refl _
  σU := Equiv.refl _
  top_eq := show ∀ x y, thirdQuotientTop ((Equiv.swap 4 5) x) y = thirdQuotientTop x y by
    decide +kernel
  left_eq := show ∀ x y, thirdQuotientTop ((Equiv.swap 4 5) x) y = thirdQuotientTop x y by
    decide +kernel
  right_eq _ _ := rfl
  bottom_eq _ _ := rfl
  dX_eq := by decide +kernel
  dY_eq _ := rfl
  dZ_eq _ := rfl
  dU_eq _ := rfl
  wX_eq x := by fin_cases x <;> simp [Equiv.swap_apply_def]
  wY_eq _ := rfl
  wZ_eq _ := rfl
  wU_eq _ := rfl
  x₀_eq := by decide
  u₀_eq := rfl

/-- A product of twelve values free of the gauge. -/
def thirdQuotientPhase (W : Cells (Fin 6) (Fin 6) (Fin 6) (Fin 12)) : ℂ :=
  W 0 0 0 0 * W 2 1 0 2 * W 2 1 2 0 * W 3 3 2 4 * W 3 3 4 2 * W 4 6 4 4 *
    conj (W 0 1 0 0 * W 2 0 0 0 * W 2 3 2 2 * W 3 1 2 2 * W 3 6 4 4 * W 4 3 4 4)

variable {W W' : Cells (Fin 6) (Fin 6) (Fin 6) (Fin 12)}

/-- The phase is free of the gauge. -/
theorem thirdQuotientPhase_eq_of_gaugeEq (h : GaugeEq W W') :
    thirdQuotientPhase W' = thirdQuotientPhase W := by
  obtain ⟨g, rfl⟩ := h
  have h : phase g 0 0 0 0 * phase g 2 1 0 2 * phase g 2 1 2 0 * phase g 3 3 2 4 *
      phase g 3 3 4 2 * phase g 4 6 4 4 = phase g 0 1 0 0 * phase g 2 0 0 0 * phase g 2 3 2 2 *
      phase g 3 1 2 2 * phase g 3 6 4 4 * phase g 4 3 4 4 := by
    simp only [phase]
    ac_rfl
  have hc := congrArg (fun c : Circle => (c : ℂ) * conj ((phase g 0 1 0 0 * phase g 2 0 0 0 *
    phase g 2 3 2 2 * phase g 3 1 2 2 * phase g 3 6 4 4 * phase g 4 3 4 4 : Circle) : ℂ)) h
  simp only [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one] at hc
  simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul] at hc
  simp only [thirdQuotientPhase, act, map_mul]
  linear_combination (W 0 0 0 0 * W 2 1 0 2 * W 2 1 2 0 * W 3 3 2 4 * W 3 3 4 2 * W 4 6 4 4 *
    (conj (W 0 1 0 0) * conj (W 2 0 0 0) * conj (W 2 3 2 2) * conj (W 3 1 2 2) *
      conj (W 3 6 4 4) * conj (W 4 3 4 4))) * hc

/-- Thirty-one cells, each with an edge that is on none of the later ones. -/
def thirdQuotientTree :
    List ((Fin 6 × Fin 12 × Fin 6 × Fin 6) × Edge (Fin 6) (Fin 6) (Fin 6) (Fin 12)) :=
  [((1, 0, 0, 0), .inl (.inl (1, 0))), ((5, 7, 4, 5), .inl (.inl (5, 5))),
    ((5, 3, 4, 4), .inr (.inl (5, 4))), ((4, 3, 4, 4), .inl (.inr (4, 3))),
    ((4, 7, 4, 5), .inr (.inr (5, 7))), ((3, 7, 4, 4), .inl (.inr (4, 7))),
    ((5, 7, 5, 4), .inl (.inl (5, 4))), ((4, 7, 5, 4), .inl (.inr (5, 7))),
    ((4, 8, 4, 5), .inr (.inr (5, 8))), ((4, 6, 4, 4), .inr (.inl (4, 4))),
    ((3, 6, 4, 4), .inl (.inr (4, 6))), ((4, 9, 5, 4), .inl (.inl (4, 4))),
    ((4, 11, 5, 5), .inl (.inl (4, 5))), ((2, 2, 0, 1), .inr (.inr (1, 2))),
    ((0, 2, 0, 0), .inl (.inr (0, 2))), ((2, 2, 1, 0), .inl (.inr (1, 2))),
    ((2, 3, 2, 2), .inr (.inr (2, 3))), ((2, 4, 2, 1), .inl (.inl (2, 1))),
    ((2, 1, 2, 0), .inr (.inl (2, 2))), ((0, 1, 0, 0), .inr (.inr (0, 1))),
    ((0, 0, 0, 0), .inl (.inl (0, 0))), ((2, 0, 0, 0), .inl (.inl (2, 0))),
    ((2, 1, 0, 2), .inr (.inl (2, 0))), ((2, 5, 1, 2), .inl (.inl (2, 2))),
    ((3, 1, 2, 2), .inl (.inr (2, 1))), ((3, 3, 2, 4), .inl (.inr (2, 3))),
    ((3, 4, 2, 3), .inr (.inl (3, 2))), ((3, 5, 3, 2), .inl (.inl (3, 2))),
    ((3, 8, 4, 3), .inr (.inl (3, 4))), ((3, 9, 3, 4), .inl (.inl (3, 4))),
    ((3, 10, 3, 3), .inl (.inl (3, 3)))]

/-- The normal form of the values with the phase `q`. -/
def thirdQuotientValues (q : ℂ) : List ((Fin 6 × Fin 12 × Fin 6 × Fin 6) × ℂ) :=
  let i : ℂ := twoDTwoInv
  let r : ℂ := twoDTwoRoot
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((0, 2, 0, 0), 1), ((1, 0, 0, 0), 1),
    ((1, 1, 0, 0), -1), ((1, 2, 0, 0), 1), ((2, 0, 0, 0), 1), ((2, 1, 0, 0), 0),
    ((2, 1, 0, 2), 1), ((2, 1, 2, 0), 1), ((2, 1, 2, 2), 0), ((2, 2, 0, 0), -i),
    ((2, 2, 0, 1), r), ((2, 2, 1, 0), r), ((2, 2, 1, 1), i), ((2, 3, 2, 2), 1),
    ((2, 4, 2, 1), 1), ((2, 5, 1, 2), 1), ((3, 1, 2, 2), 1), ((3, 3, 2, 2), 0),
    ((3, 3, 2, 4), 1), ((3, 3, 4, 2), q), ((3, 3, 4, 4), 0), ((3, 4, 2, 3), 1)] ++
  [((3, 5, 3, 2), 1), ((3, 6, 4, 4), 1), ((3, 7, 4, 4), 1), ((3, 8, 4, 3), 1),
    ((3, 9, 3, 4), 1), ((3, 10, 3, 3), 1), ((4, 3, 4, 4), 1), ((4, 6, 4, 4), 1),
    ((4, 7, 4, 4), -i), ((4, 7, 4, 5), r), ((4, 7, 5, 4), r), ((4, 7, 5, 5), i),
    ((4, 8, 4, 5), 1), ((4, 9, 5, 4), 1), ((4, 11, 5, 5), 1), ((5, 3, 4, 4), 1),
    ((5, 6, 4, 4), -1), ((5, 7, 4, 4), i), ((5, 7, 4, 5), r), ((5, 7, 5, 4), r),
    ((5, 7, 5, 5), -i), ((5, 8, 4, 5), -1), ((5, 9, 5, 4), -1), ((5, 11, 5, 5), 1)]

/-- The cells of the square. -/
def thirdQuotientCells : List (Fin 6 × Fin 12 × Fin 6 × Fin 6) :=
  [(0, 0, 0, 0), (0, 1, 0, 0), (0, 2, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (1, 2, 0, 0),
    (2, 0, 0, 0), (2, 1, 0, 0), (2, 1, 0, 2), (2, 1, 2, 0), (2, 1, 2, 2), (2, 2, 0, 0),
    (2, 2, 0, 1), (2, 2, 1, 0), (2, 2, 1, 1), (2, 3, 2, 2), (2, 4, 2, 1), (2, 5, 1, 2),
    (3, 1, 2, 2), (3, 3, 2, 2), (3, 3, 2, 4), (3, 3, 4, 2), (3, 3, 4, 4), (3, 4, 2, 3),
    (3, 5, 3, 2), (3, 6, 4, 4), (3, 7, 4, 4), (3, 8, 4, 3), (3, 9, 3, 4), (3, 10, 3, 3),
    (4, 3, 4, 4), (4, 6, 4, 4), (4, 7, 4, 4), (4, 7, 4, 5), (4, 7, 5, 4), (4, 7, 5, 5),
    (4, 8, 4, 5), (4, 9, 5, 4), (4, 11, 5, 5), (5, 3, 4, 4), (5, 6, 4, 4), (5, 7, 4, 4),
    (5, 7, 4, 5), (5, 7, 5, 4), (5, 7, 5, 5), (5, 8, 4, 5), (5, 9, 5, 4), (5, 11, 5, 5)]

/-- The list holds every cell of the square. -/
theorem mem_thirdQuotientCells {x : Fin 6} {u : Fin 12} {z y : Fin 6}
    (h : thirdQuotientGraded.IsCell x u z y) : (x, u, z, y) ∈ thirdQuotientCells := by
  have key : ∀ x y, thirdQuotientTop x y = true → ∀ z, thirdQuotientTop x z = true → ∀ u,
      thirdQuotientBottom u z = true → thirdQuotientRight u y = true →
      (x, u, z, y) ∈ thirdQuotientCells := by
    decide +kernel
  simp only [Square.IsCell, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl, hb⟩, ht⟩, hr⟩ := h
  exact key x y ht z hl u hb hr

/-- The numbers of the square as complex numbers. -/
private theorem relations : (twoDTwoInv : ℂ) ^ 2 + twoDTwoInv = 1 ∧
    (q4442Modulus : ℂ) ^ 2 = 4 + 2 * (twoDTwoInv : ℂ) ∧ (twoDTwoInv : ℂ) ≠ 0 ∧
    (twoDTwoRoot : ℂ) ≠ 0 ∧ (twoDTwoRoot : ℂ) ^ 2 = twoDTwoInv ∧
    (1 + (twoDTwoInv : ℂ)) ≠ 0 ∧ (3 + 2 * (twoDTwoInv : ℂ)) ≠ 0 := by
  obtain ⟨hi, hi2, -, hd2, hr2, hr, -⟩ := twoDTwo_relations
  have hd : q4442Modulus ^ 2 = 4 + 2 * twoDTwoInv := by linear_combination hd2 + 2 * hi2
  refine ⟨by exact_mod_cast hi2, by exact_mod_cast hd, Complex.ofReal_ne_zero.2 hi.ne',
    Complex.ofReal_ne_zero.2 hr.ne', by exact_mod_cast hr2, ?_, ?_⟩
  · rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    linarith
  · rw [show (3 : ℂ) + 2 * twoDTwoInv = ((3 + 2 * twoDTwoInv : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_ne_zero]
    linarith

/-- The four cells between the antidiagonal blocks and the corners vanish, and the four others of
these blocks are phases. -/
private theorem antidiagonal (hW : thirdQuotientGraded.toSquare.IsBiunitary W) :
    (W 2 1 0 0 = 0 ∧ W 2 1 2 2 = 0 ∧ W 3 3 2 2 = 0 ∧ W 3 3 4 4 = 0) ∧
      ‖W 2 1 0 2‖ = 1 ∧ ‖W 2 1 2 0‖ = 1 ∧ ‖W 3 3 2 4‖ = 1 ∧ ‖W 3 3 4 2‖ = 1 := by
  obtain ⟨hi, hi2, -⟩ := twoDTwo_relations
  obtain ⟨-, hd, -⟩ := q4442_relations
  obtain ⟨-, -, -, hd2, -⟩ := twoDTwo_relations
  have one : ∀ x u z y, (x, u, z, y) ∈ ([(2, 1, 0, 2), (2, 1, 2, 0), (3, 3, 2, 4), (3, 3, 4, 2)] :
      List (Fin 6 × Fin 12 × Fin 6 × Fin 6)) → ‖W x u z y‖ = 1 := by
    intro x u z y h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    refine norm_eq_of_sq_eq zero_le_one ?_
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
    · have h := hW.sum_norm_sq_X 0 2 1 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero] at h
      field_simp at h
      grind
    · have h := hW.sum_norm_sq_X 2 0 1 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero] at h
      field_simp at h
      grind
    · have h := hW.sum_norm_sq_X 2 4 3 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero] at h
      field_simp at h
      grind
    · have h := hW.sum_norm_sq_X 4 2 3 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero] at h
      field_simp at h
      grind
  have a := one 2 1 0 2 (by simp)
  have b := one 2 1 2 0 (by simp)
  have c := one 3 3 2 4 (by simp)
  have e := one 3 3 4 2 (by simp)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, a, b, c, e⟩
  · have h := hW.sum_norm_sq_Y 2 1 0 (by decide) (by decide)
    simpa (disch := decide) [Fin.sum_univ_six, hW.eq_zero, a] using h
  · have h := hW.sum_norm_sq_Y 2 1 2 (by decide) (by decide)
    simpa (disch := decide) [Fin.sum_univ_six, hW.eq_zero, b] using h
  · have h := hW.sum_norm_sq_Y 3 3 2 (by decide) (by decide)
    simpa (disch := decide) [Fin.sum_univ_six, hW.eq_zero, c] using h
  · have h := hW.sum_norm_sq_Y 3 3 4 (by decide) (by decide)
    simpa (disch := decide) [Fin.sum_univ_six, hW.eq_zero, e] using h

/-- A family positive on the tree has the values of its phase. -/
private theorem eq_values (hW : thirdQuotientGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ thirdQuotientTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    ∀ p ∈ thirdQuotientValues (thirdQuotientPhase W),
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨hi2, hd2, hi0, hr0, hr2, h10, h30⟩ := relations
  obtain ⟨hi, hi2r, -, -, hr2r, hr, -⟩ := twoDTwo_relations
  obtain ⟨⟨z2100, z2122, z3322, z3344⟩, m2102, m2120, m3324, m3342⟩ := antidiagonal hW
  have one : ∀ x u z y, thirdQuotientGraded.IsCell x u z y →
      (∀ y', thirdQuotientGraded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 :=
      fun x u z y hc h => by
    simp only [Square.IsCell, Bool.and_eq_true] at hc
    exact hW.norm_eq_one hc.1.1.1 hc.1.1.2 h
  simp only [thirdQuotientTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hn
  obtain ⟨t1000, t5745, t5344, t4344, t4745, t3744, t5754, t4754, t4845, t4644, t3644, t4954,
    t41155, t2201, t0200, t2210, t2322, t2421, t2120, t0100, t0000, t2000, t2102, t2512, t3122,
    t3324, t3423, t3532, t3843, t3934, t31033⟩ := hn
  rw [m2120, Complex.ofReal_one] at t2120
  rw [m2102, Complex.ofReal_one] at t2102
  rw [m3324, Complex.ofReal_one] at t3324
  have unit : ∀ {x u z y}, W x u z y = (‖W x u z y‖ : ℂ) → thirdQuotientGraded.IsCell x u z y →
      (∀ y', thirdQuotientGraded.IsCell x u z y' → y' = y) → W x u z y = 1 := fun e hc h => by
    rw [e, one _ _ _ _ hc h, Complex.ofReal_one]
  replace t1000 := unit t1000 (by decide) (by decide)
  replace t5344 := unit t5344 (by decide) (by decide)
  replace t4344 := unit t4344 (by decide) (by decide)
  replace t3744 := unit t3744 (by decide) (by decide)
  replace t4845 := unit t4845 (by decide) (by decide)
  replace t4644 := unit t4644 (by decide) (by decide)
  replace t3644 := unit t3644 (by decide) (by decide)
  replace t4954 := unit t4954 (by decide) (by decide)
  replace t41155 := unit t41155 (by decide) (by decide)
  replace t0200 := unit t0200 (by decide) (by decide)
  replace t2322 := unit t2322 (by decide) (by decide)
  replace t2421 := unit t2421 (by decide) (by decide)
  replace t0100 := unit t0100 (by decide) (by decide)
  replace t0000 := unit t0000 (by decide) (by decide)
  replace t2000 := unit t2000 (by decide) (by decide)
  replace t2512 := unit t2512 (by decide) (by decide)
  replace t3122 := unit t3122 (by decide) (by decide)
  replace t3423 := unit t3423 (by decide) (by decide)
  replace t3532 := unit t3532 (by decide) (by decide)
  replace t3843 := unit t3843 (by decide) (by decide)
  replace t3934 := unit t3934 (by decide) (by decide)
  replace t31033 := unit t31033 (by decide) (by decide)
  have v2200 : W 2 2 0 0 = -(twoDTwoInv : ℂ) := by
    have h := hW.sum_U 0 0 2 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t2000, t0000, t0200, z2100] at h
    exact mul_left_cancel₀ h10 (by linear_combination h + hi2)
  have v1200 : W 1 2 0 0 = 1 := by
    have h := hW.sum_U 0 0 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t1000, t2000, z2100, v2200] at h
    exact mul_left_cancel₀ (mul_ne_zero h10 hi0) (by linear_combination -h - hi2)
  have v1100 : W 1 1 0 0 = -1 := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t1000, t0000, t0100, t0200, v1200] at h
    refine mul_left_cancel₀ (show (2 : ℂ) + twoDTwoInv ≠ 0 from ?_) (by linear_combination h)
    rw [show (2 : ℂ) + twoDTwoInv = ((2 + twoDTwoInv : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_ne_zero]
    linarith
  have v5644 : W 5 6 4 4 = -1 := by
    have h := hW.sum_X 4 4 6 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t4344, t5344, t4644, z3344] at h
    exact mul_left_cancel₀ h30 (by linear_combination h)
  have p5744 : W 5 7 4 4 = -W 4 7 4 4 := by
    have h := hW.sum_X 4 4 7 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t4344, t5344, z3344] at h
    exact mul_left_cancel₀ h30 (by linear_combination h)
  have v4744 : W 4 7 4 4 = -(twoDTwoInv : ℂ) := by
    have h := hW.sum_X 4 4 7 6 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t3744, t3644, t4644, v5644, p5744] at h
    exact mul_left_cancel₀ h30 (by linear_combination h / 2 + 2 * hi2)
  rw [v4744, neg_neg] at p5744
  have root : ∀ x u z y, (x, u, z, y) ∈ ([(2, 2, 0, 1), (2, 2, 1, 0), (4, 7, 4, 5), (4, 7, 5, 4),
      (5, 7, 4, 5), (5, 7, 5, 4)] : List (Fin 6 × Fin 12 × Fin 6 × Fin 6)) →
      ‖W x u z y‖ = twoDTwoRoot := by
    intro x u z y h
    refine norm_eq_of_sq_eq hr.le ?_
    rw [hr2r]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have h := hW.sum_norm_sq_Y 2 2 0 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, v2200, abs_of_pos hi] at h
      linarith
    · have h := hW.sum_norm_sq_Z 2 2 0 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, v2200, abs_of_pos hi] at h
      linarith
    · have h := hW.sum_norm_sq_Y 4 7 4 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, v4744, abs_of_pos hi] at h
      linarith
    · have h := hW.sum_norm_sq_Z 4 7 4 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, v4744, abs_of_pos hi] at h
      linarith
    · have h := hW.sum_norm_sq_Y 5 7 4 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, p5744, abs_of_pos hi] at h
      linarith
    · have h := hW.sum_norm_sq_Z 5 7 4 (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, p5744, abs_of_pos hi] at h
      linarith
  rw [root _ _ _ _ (by simp)] at t5745 t4745 t5754 t4754 t2201 t2210
  have v2211 : W 2 2 1 1 = (twoDTwoInv : ℂ) := by
    have h := hW.sum_Y 2 2 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t2201, t2210, v2200] at h
    exact mul_left_cancel₀ hr0 (by linear_combination h)
  have v4755 : W 4 7 5 5 = (twoDTwoInv : ℂ) := by
    have h := hW.sum_Y 4 7 5 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t4745, t4754, v4744] at h
    exact mul_left_cancel₀ hr0 (by linear_combination h)
  have v5755 : W 5 7 5 5 = -(twoDTwoInv : ℂ) := by
    have h := hW.sum_Y 5 7 5 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t5745, t5754, p5744] at h
    exact mul_left_cancel₀ hr0 (by linear_combination h)
  have v5845 : W 5 8 4 5 = -1 := by
    have h := hW.sum_X 4 5 8 7 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t4745, t5745, t4845] at h
    exact mul_left_cancel₀ (mul_ne_zero h30 hr0) (by linear_combination h)
  have v5954 : W 5 9 5 4 = -1 := by
    have h := hW.sum_X 5 4 9 7 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, t4754, t5754, t4954] at h
    exact mul_left_cancel₀ (mul_ne_zero h30 hr0) (by linear_combination h)
  have v51155 : W 5 11 5 5 = 1 := by
    have h := hW.sum_X 5 5 11 7 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_succ, hW.eq_zero, v4755, v5755, t41155] at h
    exact mul_left_cancel₀ (mul_ne_zero h30 hi0) (by linear_combination -h)
  have hq : thirdQuotientPhase W = W 3 3 4 2 := by
    simp [thirdQuotientPhase, t0000, t2102, t2120, t3324, t4644, t0100, t2000, t2322, t3122, t3644,
      t4344]
  simp only [thirdQuotientValues, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨t0000, t0100, t0200, t1000, v1100, v1200, t2000, z2100, t2102, t2120, z2122, v2200,
    t2201, t2210, v2211, t2322, t2421, t2512, t3122, z3322, t3324, hq.symm, z3344, t3423, t3532,
    t3644, t3744, t3843, t3934, t31033, t4344, t4644, v4744, t4745, t4754, v4755, t4845, t4954,
    t41155, t5344, v5644, p5744, t5745, t5754, v5755, v5845, v5954, v51155⟩

/-- **A gauge carries a biunitary family to the values of its phase.** -/
theorem exists_act_eq_thirdQuotientValues
    (hW : thirdQuotientGraded.toSquare.IsBiunitary W) :
    ∃ g, ∀ p ∈ thirdQuotientValues (thirdQuotientPhase W),
      act g W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W thirdQuotientTree (by decide +kernel) (by decide +kernel)
  have h := eq_values (hW.act g) fun p hp => by rw [hg p hp]; simp
  rw [thirdQuotientPhase_eq_of_gaugeEq (⟨g, rfl⟩ : GaugeEq W (act g W))] at h
  exact ⟨g, h⟩

/-- Families of one phase differ by a gauge. -/
theorem gaugeEq_of_thirdQuotientPhase_eq (hW : thirdQuotientGraded.toSquare.IsBiunitary W)
    (hW' : thirdQuotientGraded.toSquare.IsBiunitary W')
    (h : thirdQuotientPhase W = thirdQuotientPhase W') : GaugeEq W W' := by
  obtain ⟨g, hg⟩ := exists_act_eq_thirdQuotientValues hW
  obtain ⟨g', hg'⟩ := exists_act_eq_thirdQuotientValues hW'
  rw [h] at hg
  refine GaugeEq.trans ⟨g, ?_⟩ (GaugeEq.symm ⟨g', rfl⟩)
  refine (hW.act g).ext_mem (hW'.act g')
    ((thirdQuotientValues (thirdQuotientPhase W')).map Prod.fst) ?_
    (List.forall_mem_map.2 fun p hp => (hg p hp).trans (hg' p hp).symm)
  exact fun x u z y => mem_thirdQuotientCells

/-- The exchange changes the sign of the phase. -/
theorem thirdQuotientPhase_exchange (hW : thirdQuotientGraded.toSquare.IsBiunitary W) :
    thirdQuotientPhase (thirdQuotientExchange.comp W) = -thirdQuotientPhase W := by
  obtain ⟨g, hg⟩ := exists_act_eq_thirdQuotientValues hW
  rw [← thirdQuotientPhase_eq_of_gaugeEq
    (thirdQuotientExchange.gaugeEq_comp (⟨g, rfl⟩ : GaugeEq W (act g W)))]
  simp only [thirdQuotientValues, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hg
  simp [thirdQuotientPhase, thirdQuotientExchange, GradedSquare.Symmetry.comp,
    Equiv.swap_apply_def, hg]

/-- **Two families whose phases square to one differ by a gauge and a symmetry.** -/
theorem thirdQuotient_gaugeEq (hW : thirdQuotientGraded.toSquare.IsBiunitary W)
    (hW' : thirdQuotientGraded.toSquare.IsBiunitary W') (h : thirdQuotientPhase W ^ 2 = 1)
    (h' : thirdQuotientPhase W' ^ 2 = 1) :
    ∃ σ : thirdQuotientGraded.Symmetry, GaugeEq (σ.comp W) W' := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (h.trans h'.symm) with he | he
  · exact thirdQuotientGraded.exists_symmetry_gaugeEq (gaugeEq_of_thirdQuotientPhase_eq hW hW' he)
  · refine ⟨thirdQuotientExchange, gaugeEq_of_thirdQuotientPhase_eq
      (thirdQuotientExchange.isBiunitary_comp hW) hW' ?_⟩
    rw [thirdQuotientPhase_exchange hW, he, neg_neg]

end FarTopology.Subfactor

end
