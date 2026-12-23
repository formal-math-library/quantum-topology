import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Rigidity
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSwap
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSymmetry

/-!
# The pair of graphs of the extended Haagerup subfactor determines the lattice

The square of the two graphs has the translate of the Haagerup pair by four as its shape and its
weights are polynomials in the index `D`, a root of `X³ - 8 X² + 17 X - 5` above four.  A gauge
makes twenty-three values positive; along the chain the others are real, and at the triple points
they are functions of the value `α` of one cell, which is fixed up to complex conjugation.  The
symmetry of the square exchanges the two possible values, so the square is rigid.

## Main definitions

* `SmallIndexSubfactors.ehGraded`: the square.

## Main results

* `SmallIndexSubfactors.ehGraded_rigid`.
* `SmallIndexSubfactors.ehGraded_isomorphic`, `SmallIndexSubfactors.ehDual_isomorphic`.
-/

open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

/-- The edges of the graph of the row `0`. -/
def ehTop : Fin 8 → Fin 6 → Bool := fun x y =>
  (![[0], [0, 1], [1, 2], [2, 3], [3, 4], [3, 5], [4], [5]] x : List (Fin 6)).contains y

/-- The twisted edges from the even vertices of the row `0`. -/
def ehLeft : Fin 8 → Fin 6 → Bool := fun x z =>
  (![[0], [0, 1], [1, 2], [2, 3], [3, 4], [3, 5], [5], [4]] x : List (Fin 6)).contains z

/-- The edges of the graph of the row `1`. -/
def ehRes : Fin 6 → Fin 6 → Bool := fun y u =>
  (![[0], [0, 1], [1, 2], [2, 3], [3, 4, 5], [3]] u : List (Fin 6)).contains y

/-- The weight of an end of the graph of the row `0` at the index `D`. -/
def ehEnd (D : ℝ) : ℝ := D ^ 2 - 4 * D + 2

/-- The weight at the depth `6` at the index `D`. -/
def ehBranch (D : ℝ) : ℝ := D ^ 3 - 5 * D ^ 2 + 6 * D - 1

/-- The square of four graphs of the extended Haagerup pair at the index `D`. -/
def ehSquare (D : ℝ) : Square (Fin 8) (Fin 6) (Fin 6) (Fin 6) where
  top := ehTop
  left := ehLeft
  right := ehRes
  bottom := ehRes
  wX := ![1, D - 1, D ^ 2 - 3 * D + 1, ehBranch D, (D - 1) * ehEnd D, (D - 1) * ehEnd D, ehEnd D,
    ehEnd D]
  wY := fun y => √D * ![1, D - 2, D ^ 2 - 4 * D + 3, (D - 2) * ehEnd D, ehEnd D, ehEnd D] y
  wZ := fun z => √D * ![1, D - 2, D ^ 2 - 4 * D + 3, (D - 2) * ehEnd D, ehEnd D, ehEnd D] z
  wU := ![1, D - 1, D ^ 2 - 3 * D + 1, ehBranch D, D * ehEnd D, (D - 2) * ehEnd D]

/-- The conditions on the index: above four and a root of `X³ - 8 X² + 17 X - 5`. -/
structure IsExtendedHaagerupIndex (D : ℝ) : Prop where
  four_lt : 4 < D
  root : D ^ 3 - 8 * D ^ 2 + 17 * D - 5 = 0

variable {D : ℝ}

/-- The weights are positive. -/
theorem IsExtendedHaagerupIndex.pos (h : IsExtendedHaagerupIndex D) :
    0 < D ^ 2 - 3 * D + 1 ∧ 0 < D ^ 2 - 4 * D + 3 ∧ 0 < ehEnd D ∧ 0 < ehBranch D := by
  have := h.four_lt
  refine ⟨by nlinarith, by nlinarith, by unfold ehEnd; nlinarith, ?_⟩
  unfold ehBranch
  nlinarith [h.root]

/-- There is at most one such index. -/
theorem IsExtendedHaagerupIndex.eq {E : ℝ} (h : IsExtendedHaagerupIndex D)
    (h' : IsExtendedHaagerupIndex E) : D = E := by
  have := h.four_lt
  have := h'.four_lt
  have e : (D - E) * (D ^ 2 + D * E + E ^ 2 - 8 * (D + E) + 17) = 0 := by
    linear_combination h.root - h'.root
  rcases mul_eq_zero.1 e with e | e
  · linarith
  · nlinarith

/-- The square of the extended Haagerup pair with depths and bases. -/
abbrev ehGraded (D : ℝ) (h : IsExtendedHaagerupIndex D) :
    GradedSquare (Fin 8) (Fin 6) (Fin 6) (Fin 6) where
  toSquare := ehSquare D
  dX := ![0, 2, 4, 6, 8, 8, 10, 10]
  dY := ![1, 3, 5, 7, 9, 9]
  dZ := ![1, 3, 5, 7, 9, 9]
  dU := ![0, 2, 4, 6, 8, 8]
  x₀ := 0
  u₀ := 0
  dX_base := rfl
  dU_base := rfl
  even_dX := by decide
  odd_dY := by decide
  odd_dZ := by decide
  even_dU := by decide
  dist_top := show ∀ x y, ehTop x y = true → _ by decide
  dist_bottom := show ∀ z u, ehRes z u = true → _ by decide
  dist_left := show ∀ x z, ehLeft x z = true → _ by decide
  dist_right := show ∀ y u, ehRes y u = true → _ by decide
  wX_pos x := by
    obtain ⟨h₂, -, h₄, h₅⟩ := h.pos
    have := h.four_lt
    fin_cases x <;> simp [ehSquare] <;> first | linarith | exact mul_pos (by linarith) h₄
  wY_pos y := by
    obtain ⟨-, h₃, h₄, -⟩ := h.pos
    have := h.four_lt
    refine mul_pos (Real.sqrt_pos.2 (by linarith)) ?_
    fin_cases y <;> simp <;> first | linarith | exact mul_pos (by linarith) h₄
  wZ_pos z := by
    obtain ⟨-, h₃, h₄, -⟩ := h.pos
    have := h.four_lt
    refine mul_pos (Real.sqrt_pos.2 (by linarith)) ?_
    fin_cases z <;> simp <;> first | linarith | exact mul_pos (by linarith) h₄
  wU_pos u := by
    obtain ⟨h₂, -, h₄, h₅⟩ := h.pos
    have := h.four_lt
    fin_cases u <;> simp [ehSquare] <;> first | linarith | exact mul_pos (by linarith) h₄

/-- The exchange of the two long branches as a symmetry of the square. -/
def ehExchange (h : IsExtendedHaagerupIndex D) : (ehGraded D h).Symmetry where
  σX := Equiv.swap 4 5 * Equiv.swap 6 7
  σY := Equiv.swap 4 5
  σZ := Equiv.swap 4 5
  σU := Equiv.refl _
  top_eq := show ∀ x y, ehTop ((Equiv.swap (4 : Fin 8) 5 * Equiv.swap 6 7 : Equiv.Perm (Fin 8)) x)
    (Equiv.swap 4 5 y) = ehTop x y by decide
  left_eq := show ∀ x z, ehLeft ((Equiv.swap (4 : Fin 8) 5 * Equiv.swap 6 7 : Equiv.Perm (Fin 8)) x)
    (Equiv.swap 4 5 z) = ehLeft x z by decide
  right_eq := show ∀ y u, ehRes (Equiv.swap 4 5 y) u = ehRes y u by decide
  bottom_eq := show ∀ z u, ehRes (Equiv.swap 4 5 z) u = ehRes z u by decide
  dX_eq := show ∀ x, ![0, 2, 4, 6, 8, 8, 10, 10] ((Equiv.swap 4 5 * Equiv.swap 6 7 :
    Equiv.Perm (Fin 8)) x) = ![0, 2, 4, 6, 8, 8, 10, 10] x by decide
  dY_eq := show ∀ y, ![1, 3, 5, 7, 9, 9] (Equiv.swap (4 : Fin 6) 5 y) =
    ![1, 3, 5, 7, 9, 9] y by decide
  dZ_eq := show ∀ z, ![1, 3, 5, 7, 9, 9] (Equiv.swap (4 : Fin 6) 5 z) =
    ![1, 3, 5, 7, 9, 9] z by decide
  dU_eq _ := rfl
  wX_eq x := by fin_cases x <;> simp [ehSquare, Equiv.swap_apply_def]
  wY_eq y := by fin_cases y <;> simp [ehSquare, Equiv.swap_apply_def]
  wZ_eq z := by fin_cases z <;> simp [ehSquare, Equiv.swap_apply_def]
  wU_eq _ := rfl
  x₀_eq := rfl
  u₀_eq := rfl

/-- Twenty-three cells, each with an edge that is on none of the later ones. -/
def ehTree : List ((Fin 8 × Fin 6 × Fin 6 × Fin 6) × Edge (Fin 8) (Fin 6) (Fin 6) (Fin 6)) :=
  [((3, 3, 2, 3), .inr (.inr (3, 3))), ((2, 3, 2, 2), .inl (.inr (2, 3))),
    ((2, 2, 1, 2), .inl (.inl (2, 2))), ((1, 2, 1, 1), .inl (.inr (1, 2))),
    ((1, 1, 0, 1), .inl (.inl (1, 1))), ((0, 1, 0, 0), .inl (.inr (0, 1))),
    ((0, 0, 0, 0), .inl (.inl (0, 0))), ((1, 0, 0, 0), .inl (.inr (0, 0))),
    ((1, 1, 1, 0), .inl (.inl (1, 0))), ((2, 1, 1, 1), .inl (.inr (1, 1))),
    ((2, 2, 2, 1), .inl (.inl (2, 1))), ((3, 2, 2, 2), .inl (.inr (2, 2))),
    ((3, 3, 3, 2), .inl (.inl (3, 2))), ((6, 4, 5, 4), .inl (.inl (6, 4))),
    ((7, 4, 4, 5), .inl (.inl (7, 5))), ((4, 4, 3, 4), .inl (.inl (4, 4))),
    ((4, 5, 3, 3), .inr (.inl (4, 3))), ((4, 4, 4, 3), .inl (.inl (4, 3))),
    ((5, 4, 3, 5), .inl (.inl (5, 5))), ((3, 4, 3, 3), .inl (.inr (3, 4))),
    ((3, 5, 3, 3), .inl (.inl (3, 3))), ((5, 5, 3, 3), .inl (.inr (3, 5))),
    ((5, 4, 5, 3), .inl (.inl (5, 3)))]
/-- The absolute value off the diagonal in the block at the depth `2`. -/
def ehOff₁ (D : ℝ) : ℝ := √(D * (D - 2)) / (D - 1)

/-- The absolute value off the diagonal in the block at the depth `4`. -/
def ehOff₂ (D : ℝ) : ℝ := √(D * ((D - 2) * (D ^ 2 - 4 * D + 3))) / (D ^ 2 - 3 * D + 1)

/-- The absolute value off the diagonal in the block at the depth `6`. -/
def ehOff₃ (D : ℝ) : ℝ := √(D * ((D ^ 2 - 4 * D + 3) * ((D - 2) * ehEnd D))) / ehBranch D

/-- The absolute value off the diagonal in the blocks at the depth `8`. -/
def ehFork (D : ℝ) : ℝ := √((D - 2) / (D - 1))

/-- The values on the cells when the values on `ehTree` are positive and the cell `(4, 4, 3, 3)`
has the value `α`. -/
def ehValues (D : ℝ) (α : ℂ) : List ((Fin 8 × Fin 6 × Fin 6 × Fin 6) × ℂ) :=
  let c₁ : ℂ := 1 / ((D - 1 : ℝ) : ℂ)
  let c₂ : ℂ := 1 / ((D ^ 2 - 3 * D + 1 : ℝ) : ℂ)
  let c₃ : ℂ := 1 / (ehBranch D : ℂ)
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((1, 0, 0, 0), 1), ((1, 2, 1, 1), 1), ((2, 1, 1, 1), 1),
    ((2, 3, 2, 2), 1), ((3, 2, 2, 2), 1), ((3, 4, 3, 3), 1), ((3, 5, 3, 3), 1),
    ((4, 5, 3, 3), 1), ((5, 5, 3, 3), 1), ((6, 4, 5, 4), 1), ((7, 4, 4, 5), 1),
    ((1, 1, 0, 0), -c₁), ((1, 1, 0, 1), (ehOff₁ D : ℂ)), ((1, 1, 1, 0), (ehOff₁ D : ℂ)),
    ((1, 1, 1, 1), c₁), ((2, 2, 1, 1), -c₂), ((2, 2, 1, 2), (ehOff₂ D : ℂ)),
    ((2, 2, 2, 1), (ehOff₂ D : ℂ)), ((2, 2, 2, 2), c₂), ((3, 3, 2, 2), -c₃),
    ((3, 3, 2, 3), (ehOff₃ D : ℂ)), ((3, 3, 3, 2), (ehOff₃ D : ℂ)), ((3, 3, 3, 3), c₃),
    ((4, 3, 3, 3), -(ehEnd D : ℂ) * ((D : ℂ) * α + ((D : ℂ) - 2))), ((4, 4, 3, 3), α),
    ((4, 4, 3, 4), (ehFork D : ℂ)), ((4, 4, 4, 3), (ehFork D : ℂ)), ((4, 4, 4, 4), -conj α),
    ((5, 3, 3, 3), -(ehEnd D : ℂ) * ((D : ℂ) * conj α + ((D : ℂ) - 2))),
    ((5, 4, 3, 3), conj α), ((5, 4, 3, 5), (ehFork D : ℂ)), ((5, 4, 5, 3), (ehFork D : ℂ)),
    ((5, 4, 5, 5), -α)]

variable {W : Cells (Fin 8) (Fin 6) (Fin 6) (Fin 6)}

/-- The absolute values off the diagonal of the blocks of size two, and of `(4, 4, 3, 3)` and
`(5, 4, 3, 3)`. -/
private theorem eh_norms (hD : IsExtendedHaagerupIndex D) (hW : (ehSquare D).IsBiunitary W) :
    ‖W 1 1 0 1‖ = ehOff₁ D ∧ ‖W 1 1 1 0‖ = ehOff₁ D ∧ ‖W 2 2 1 2‖ = ehOff₂ D ∧
    ‖W 2 2 2 1‖ = ehOff₂ D ∧ ‖W 3 3 2 3‖ = ehOff₃ D ∧ ‖W 3 3 3 2‖ = ehOff₃ D ∧
    ‖W 4 4 3 4‖ = ehFork D ∧ ‖W 4 4 4 3‖ = ehFork D ∧ ‖W 5 4 3 5‖ = ehFork D ∧
    ‖W 5 4 5 3‖ = ehFork D ∧ ‖W 4 4 3 3‖ ^ 2 = 1 / (D - 1) ∧ ‖W 5 4 3 3‖ ^ 2 = 1 / (D - 1) := by
  have h4 := hD.four_lt
  obtain ⟨h₂, h₃, he, hb⟩ := hD.pos
  have hs : √D * √D = D := Real.mul_self_sqrt (by linarith)
  have hd0 : D ≠ 0 := by linarith
  have h1 : D - 1 ≠ 0 := by linarith
  have sX : ∀ z y u, ehRes z u = true → ehRes y u = true →
      ∑ x, (ehSquare D).wX x * ‖W x u z y‖ ^ 2 =
        (ehSquare D).wY y * (ehSquare D).wZ z / (ehSquare D).wU u := hW.sum_norm_sq_X
  have sY : ∀ x u z, ehLeft x z = true → ehRes z u = true → ∑ y, ‖W x u z y‖ ^ 2 = 1 :=
    hW.sum_norm_sq_Y
  have eq0 : ∀ x u z y, ¬ (ehLeft x z && ehRes z u && ehTop x y && ehRes y u) = true →
      W x u z y = 0 := hW.eq_zero
  have hD₂ : 0 ≤ D - 2 := by linarith
  obtain ⟨a1101, a1110⟩ : ‖W 1 1 0 1‖ = ehOff₁ D ∧ ‖W 1 1 1 0‖ = ehOff₁ D := by
    constructor
    on_goal 1 => have h := sX 0 1 1 (by decide) (by decide)
    on_goal 2 => have h := sX 1 0 1 (by decide) (by decide)
    all_goals
      simp (disch := decide) [ehSquare, Fin.sum_univ_eight, eq0] at h
      rw [ehOff₁]
      refine norm_eq_of_sq_eq (div_nonneg (Real.sqrt_nonneg _) (by linarith)) ?_
      rw [div_pow, Real.sq_sqrt (by positivity), eq_div_iff (pow_ne_zero 2 h1)]
      field_simp at h
      linear_combination h + (D - 2) * hs
  obtain ⟨a2212, a2221⟩ : ‖W 2 2 1 2‖ = ehOff₂ D ∧ ‖W 2 2 2 1‖ = ehOff₂ D := by
    constructor
    on_goal 1 => have h := sX 1 2 2 (by decide) (by decide)
    on_goal 2 => have h := sX 2 1 2 (by decide) (by decide)
    all_goals
      simp (disch := decide) [ehSquare, Fin.sum_univ_eight, eq0] at h
      rw [ehOff₂]
      refine norm_eq_of_sq_eq (div_nonneg (Real.sqrt_nonneg _) (by linarith)) ?_
      rw [div_pow, Real.sq_sqrt (by positivity), eq_div_iff (pow_ne_zero 2 h₂.ne')]
      rw [eq_div_iff (by nlinarith)] at h
      linear_combination h + (D - 2) * (D ^ 2 - 4 * D + 3) * hs
  obtain ⟨a3323, a3332⟩ : ‖W 3 3 2 3‖ = ehOff₃ D ∧ ‖W 3 3 3 2‖ = ehOff₃ D := by
    constructor
    on_goal 1 => have h := sX 2 3 3 (by decide) (by decide)
    on_goal 2 => have h := sX 3 2 3 (by decide) (by decide)
    all_goals
      simp (disch := decide) [ehSquare, Fin.sum_univ_eight, eq0] at h
      rw [ehOff₃]
      refine norm_eq_of_sq_eq (div_nonneg (Real.sqrt_nonneg _) (by linarith)) ?_
      rw [div_pow, Real.sq_sqrt (by positivity), eq_div_iff (pow_ne_zero 2 hb.ne')]
      rw [eq_div_iff (by nlinarith)] at h
      linear_combination h + (D ^ 2 - 4 * D + 3) * ((D - 2) * ehEnd D) * hs
  obtain ⟨a4434, a4443, a5435, a5453⟩ : ‖W 4 4 3 4‖ = ehFork D ∧ ‖W 4 4 4 3‖ = ehFork D ∧
      ‖W 5 4 3 5‖ = ehFork D ∧ ‖W 5 4 5 3‖ = ehFork D := by
    refine ⟨?_, ?_, ?_, ?_⟩
    on_goal 1 => have h := sX 3 4 4 (by decide) (by decide)
    on_goal 2 => have h := sX 4 3 4 (by decide) (by decide)
    on_goal 3 => have h := sX 3 5 4 (by decide) (by decide)
    on_goal 4 => have h := sX 5 3 4 (by decide) (by decide)
    all_goals
      simp (disch := decide) [ehSquare, Fin.sum_univ_eight, eq0] at h
      rw [ehFork]
      refine norm_eq_of_sq_eq (Real.sqrt_nonneg _) ?_
      rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
      field_simp at h ⊢
      refine mul_left_cancel₀ hd0 ?_
      linear_combination h + (D - 2) * hs
  have a4433 : ‖W 4 4 3 3‖ ^ 2 = 1 / (D - 1) := by
    have h := sY 4 4 3 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, eq0, a4434] at h
    rw [ehFork, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))] at h
    field_simp at h ⊢
    linear_combination h
  have a5433 : ‖W 5 4 3 3‖ ^ 2 = 1 / (D - 1) := by
    have h := sY 5 4 3 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, eq0, a5435] at h
    rw [ehFork, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))] at h
    field_simp at h ⊢
    linear_combination h
  exact ⟨a1101, a1110, a2212, a2221, a3323, a3332,
    a4434, a4443, a5435, a5453, a4433, a5433⟩

/-- The values on `ehTree`. -/
private theorem eh_tree_values (hD : IsExtendedHaagerupIndex D) (hW : (ehSquare D).IsBiunitary W)
    (hn : ∀ p ∈ ehTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 3 3 2 3 = (ehOff₃ D : ℂ) ∧ W 2 3 2 2 = 1 ∧ W 2 2 1 2 = (ehOff₂ D : ℂ) ∧ W 1 2 1 1 = 1 ∧
    W 1 1 0 1 = (ehOff₁ D : ℂ) ∧ W 0 1 0 0 = 1 ∧ W 0 0 0 0 = 1 ∧ W 1 0 0 0 = 1 ∧
    W 1 1 1 0 = (ehOff₁ D : ℂ) ∧ W 2 1 1 1 = 1 ∧ W 2 2 2 1 = (ehOff₂ D : ℂ) ∧ W 3 2 2 2 = 1 ∧
    W 3 3 3 2 = (ehOff₃ D : ℂ) ∧ W 6 4 5 4 = 1 ∧ W 7 4 4 5 = 1 ∧ W 4 4 3 4 = (ehFork D : ℂ) ∧
    W 4 5 3 3 = 1 ∧ W 4 4 4 3 = (ehFork D : ℂ) ∧ W 5 4 3 5 = (ehFork D : ℂ) ∧ W 3 4 3 3 = 1 ∧
    W 3 5 3 3 = 1 ∧ W 5 5 3 3 = 1 ∧ W 5 4 5 3 = (ehFork D : ℂ) := by
  obtain ⟨a1101, a1110, a2212, a2221, a3323, a3332, a4434, a4443, a5435, a5453, -, -⟩ :=
    eh_norms hD hW
  have n1 : ∀ {x u z y}, ehLeft x z = true → ehRes z u = true →
      (∀ y', (ehLeft x z && ehRes z u && ehTop x y' && ehRes y' u) = true → y' = y) →
      ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a2322 : ‖W 2 3 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1211 : ‖W 1 2 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0100 : ‖W 0 1 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1000 : ‖W 1 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2111 : ‖W 2 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3222 : ‖W 3 2 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6454 : ‖W 6 4 5 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7445 : ‖W 7 4 4 5‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4533 : ‖W 4 5 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3433 : ‖W 3 4 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3533 : ‖W 3 5 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5533 : ‖W 5 5 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  simp only [ehTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, a3323, a2322, a2212, a1211, a1101, a0100, a0000, a1000, a1110, a2111, a2221,
    a3222, a3332, a6454, a7445, a4434, a4533, a4443, a5435, a3433, a3533, a5533,
    a5453,
    Complex.ofReal_one] at hn
  exact hn

/-- The real values along the chain. -/
private theorem eh_chain_values (hD : IsExtendedHaagerupIndex D) (hW : (ehSquare D).IsBiunitary W)
    (hn : ∀ p ∈ ehTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 1 1 0 0 = -(1 / ((D - 1 : ℝ) : ℂ)) ∧ W 1 1 1 1 = 1 / ((D - 1 : ℝ) : ℂ) ∧
    W 2 2 1 1 = -(1 / ((D ^ 2 - 3 * D + 1 : ℝ) : ℂ)) ∧
    W 2 2 2 2 = 1 / ((D ^ 2 - 3 * D + 1 : ℝ) : ℂ) ∧ W 3 3 2 2 = -(1 / (ehBranch D : ℂ)) ∧
    W 3 3 3 3 = 1 / (ehBranch D : ℂ) := by
  obtain ⟨t3323, t2322, t2212, t1211, t1101, t0100, t0000, t1000, t1110, t2111, t2221, t3222,
    t3332, -, -, -, -, -, -, -, -, -, -⟩ := eh_tree_values hD hW hn
  have eq0 : ∀ x u z y, ¬ (ehLeft x z && ehRes z u && ehTop x y && ehRes y u) = true →
      W x u z y = 0 := hW.eq_zero
  have sY : ∀ x u z z', ehLeft x z = true → ehRes z u = true → ehLeft x z' = true →
      ehRes z' u = true → ∑ y, W x u z y * conj (W x u z' y) = if z = z' then 1 else 0 := hW.sum_Y
  have sU : ∀ z y x x', ehLeft x z = true → ehTop x y = true → ehLeft x' z = true →
      ehTop x' y = true → ∑ u, ((ehSquare D).wU u : ℂ) * (W x u z y * conj (W x' u z y)) =
        if x = x' then (((ehSquare D).wY y * (ehSquare D).wZ z / (ehSquare D).wX x : ℝ) : ℂ)
        else 0 := hW.sum_U
  have h4 := hD.four_lt
  obtain ⟨h₂, h₃, he, hb⟩ := hD.pos
  have n₁ : ((D - 1 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    linarith
  have n₂ : ((D ^ 2 - 3 * D + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₂.ne'
  have n₂' : (D : ℂ) * ((D : ℂ) - 3) + 1 ≠ 0 := by
    convert n₂ using 1
    push_cast
    ring
  have n₃ : (ehBranch D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have o₁ : (ehOff₁ D : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ehOff₁]
    exact div_ne_zero (Real.sqrt_pos.2 (by nlinarith)).ne' (by linarith)
  have o₂ : (ehOff₂ D : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ehOff₂]
    refine div_ne_zero (Real.sqrt_pos.2 ?_).ne' h₂.ne'
    exact mul_pos (by linarith) (mul_pos (by linarith) h₃)
  have o₃ : (ehOff₃ D : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ehOff₃]
    refine div_ne_zero (Real.sqrt_pos.2 ?_).ne' hb.ne'
    exact mul_pos (by linarith) (mul_pos h₃ (mul_pos (by linarith) he))
  have t1100 : W 1 1 0 0 = -(1 / ((D - 1 : ℝ) : ℂ)) := by
    have h := sU 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [ehSquare, Fin.sum_univ_six, eq0, t0000, t1000, t0100] at h
    push_cast at h n₁ n₂ n₃ ⊢
    field_simp at h
    rw [eq_neg_iff_add_eq_zero]
    field_simp
    linear_combination h
  have t1111 : W 1 1 1 1 = 1 / ((D - 1 : ℝ) : ℂ) := by
    have h := sY 1 1 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, eq0, t1110, t1101, t1100] at h
    refine mul_right_cancel₀ o₁ ?_
    push_cast
    linear_combination h
  have t2211 : W 2 2 1 1 = -(1 / ((D ^ 2 - 3 * D + 1 : ℝ) : ℂ)) := by
    have h := sU 1 1 2 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [ehSquare, Fin.sum_univ_six, eq0, t1111, t2111, t1211] at h
    push_cast at h n₁ n₂ n₃ ⊢
    field_simp at h
    rw [eq_neg_iff_add_eq_zero]
    field_simp
    linear_combination h
  have t2222 : W 2 2 2 2 = 1 / ((D ^ 2 - 3 * D + 1 : ℝ) : ℂ) := by
    have h := sY 2 2 2 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, eq0, map_ofNat, t2221, t2212, t2211] at h
    refine mul_right_cancel₀ o₂ ?_
    push_cast
    linear_combination h
  have t3322 : W 3 3 2 2 = -(1 / (ehBranch D : ℂ)) := by
    have h := sU 2 2 3 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [ehSquare, Fin.sum_univ_six, eq0, map_ofNat, t2222, t3222, t2322] at h
    push_cast at h n₁ n₂ n₃ ⊢
    field_simp at h
    rw [eq_neg_iff_add_eq_zero]
    field_simp
    linear_combination h
  have t3333 : W 3 3 3 3 = 1 / (ehBranch D : ℂ) := by
    have h := sY 3 3 3 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, eq0, t3332, t3323, t3322] at h
    refine mul_right_cancel₀ o₃ ?_
    linear_combination h
  exact ⟨t1100, t1111, t2211, t2222, t3322, t3333⟩

/-- The cells at the triple points in terms of the cells next to them. -/
private theorem eh_branch_values (hD : IsExtendedHaagerupIndex D) (hW : (ehSquare D).IsBiunitary W)
    (hn : ∀ p ∈ ehTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 4 3 3 3 = -(ehEnd D : ℂ) * ((D : ℂ) * W 4 4 3 3 + ((D : ℂ) - 2)) ∧
    W 5 3 3 3 = -(ehEnd D : ℂ) * ((D : ℂ) * W 5 4 3 3 + ((D : ℂ) - 2)) ∧
    W 4 4 4 4 = -conj (W 4 4 3 3) ∧ W 5 4 5 5 = -conj (W 5 4 3 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, t4434, t4533, t4443, t5435, t3433, t3533, t5533, t5453⟩ := eh_tree_values hD hW hn
  obtain ⟨-, -, -, -, -, t3333⟩ := eh_chain_values hD hW hn
  have eq0 : ∀ x u z y, ¬ (ehLeft x z && ehRes z u && ehTop x y && ehRes y u) = true →
      W x u z y = 0 := hW.eq_zero
  have sY : ∀ x u z z', ehLeft x z = true → ehRes z u = true → ehLeft x z' = true →
      ehRes z' u = true → ∑ y, W x u z y * conj (W x u z' y) = if z = z' then 1 else 0 := hW.sum_Y
  have sU : ∀ z y x x', ehLeft x z = true → ehTop x y = true → ehLeft x' z = true →
      ehTop x' y = true → ∑ u, ((ehSquare D).wU u : ℂ) * (W x u z y * conj (W x' u z y)) =
        if x = x' then (((ehSquare D).wY y * (ehSquare D).wZ z / (ehSquare D).wX x : ℝ) : ℂ)
        else 0 := hW.sum_U
  have h4 := hD.four_lt
  obtain ⟨-, -, -, hb⟩ := hD.pos
  have n₃ : (ehBranch D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hN : (ehFork D : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ehFork]
    exact (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))).ne'
  have t4333 : W 4 3 3 3 = -(ehEnd D : ℂ) * ((D : ℂ) * W 4 4 3 3 + ((D : ℂ) - 2)) := by
    have h := sU 3 3 4 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [ehSquare, Fin.sum_univ_six, eq0, t3333, t3433, t3533, t4533] at h
    field_simp at h
    linear_combination h
  have t5333 : W 5 3 3 3 = -(ehEnd D : ℂ) * ((D : ℂ) * W 5 4 3 3 + ((D : ℂ) - 2)) := by
    have h := sU 3 3 5 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [ehSquare, Fin.sum_univ_six, eq0, t3333, t3433, t3533, t5533] at h
    field_simp at h
    linear_combination h
  have t4444 : W 4 4 4 4 = -conj (W 4 4 3 3) := by
    have h := sY 4 4 4 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, eq0, t4443, t4434] at h
    refine mul_right_cancel₀ hN ?_
    linear_combination h
  have t5455 : W 5 4 5 5 = -conj (W 5 4 3 3) := by
    have h := sY 5 4 5 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, eq0, t5453, t5435] at h
    refine mul_right_cancel₀ hN ?_
    linear_combination h
  exact ⟨t4333, t5333, t4444, t5455⟩

/-- Two numbers with the absolute values forced on the cells `(4, 4, 3, 3)` and `(5, 4, 3, 3)`
are equal or conjugate. -/
private theorem eh_re_im (hD : IsExtendedHaagerupIndex D) {a b : ℂ} (ha : ‖a‖ ^ 2 = 1 / (D - 1))
    (hb : ‖b‖ ^ 2 = 1 / (D - 1))
    (ha' : ‖(ehEnd D : ℂ) * ((D : ℂ) * a + ((D : ℂ) - 2))‖ = 1)
    (hb' : ‖(ehEnd D : ℂ) * ((D : ℂ) * b + ((D : ℂ) - 2))‖ = 1) : b = a ∨ b = conj a := by
  have h4 := hD.four_lt
  have he := hD.pos.2.2.1
  have hsq : ∀ c : ℂ, ‖(ehEnd D : ℂ) * ((D : ℂ) * c + ((D : ℂ) - 2))‖ = 1 →
      (D * c.re + (D - 2)) ^ 2 + (D * c.im) ^ 2 = 1 / ehEnd D ^ 2 := by
    intro c hc
    have h : ‖(ehEnd D : ℂ) * ((D : ℂ) * c + ((D : ℂ) - 2))‖ ^ 2 = 1 := by rw [hc, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simp at h
    field_simp
    linear_combination h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at ha hb
  have hre : b.re = a.re := by
    have : 2 * D * (D - 2) * (b.re - a.re) = 0 := by
      linear_combination hsq b hb' - hsq a ha' - D ^ 2 * (hb - ha)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (mul_ne_zero (by linarith) (by linarith))
    · linarith
  have him : (b.im - a.im) * (b.im + a.im) = 0 := by
    rw [hre] at hb
    linear_combination hb - ha
  rcases mul_eq_zero.1 him with h | h
  · exact .inl (Complex.ext hre (by linarith))
  · exact .inr (Complex.ext (by simpa using hre) (by simp; linarith))

/-- A biunitary family whose values on `ehTree` are non-negative has the values `ehValues D α`,
`α` its value at `(4, 4, 3, 3)`. -/
theorem eh_eq_values (hD : IsExtendedHaagerupIndex D) (hW : (ehSquare D).IsBiunitary W)
    (hn : ∀ p ∈ ehTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (∀ p ∈ ehValues D (W 4 4 3 3), W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2) ∧
      ‖W 4 4 3 3‖ ^ 2 = 1 / (D - 1) ∧
      ‖(ehEnd D : ℂ) * ((D : ℂ) * W 4 4 3 3 + ((D : ℂ) - 2))‖ = 1 := by
  obtain ⟨t3323, t2322, t2212, t1211, t1101, t0100, t0000, t1000, t1110, t2111, t2221,
    t3222, t3332, t6454, t7445, t4434, t4533, t4443, t5435, t3433, t3533, t5533,
    t5453⟩ :=
    eh_tree_values hD hW hn
  obtain ⟨t1100, t1111, t2211, t2222, t3322, t3333⟩ := eh_chain_values hD hW hn
  obtain ⟨t4333, t5333, t4444, t5455⟩ := eh_branch_values hD hW hn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a4433, a5433⟩ := eh_norms hD hW
  have n1 : ∀ {x u z y}, ehLeft x z = true → ehRes z u = true →
      (∀ y', (ehLeft x z && ehRes z u && ehTop x y' && ehRes y' u) = true → y' = y) →
      ‖W x u z y‖ = 1 := hW.norm_eq_one
  have eq0 : ∀ x u z y, ¬ (ehLeft x z && ehRes z u && ehTop x y && ehRes y u) = true →
      W x u z y = 0 := hW.eq_zero
  have sU : ∀ z y x x', ehLeft x z = true → ehTop x y = true → ehLeft x' z = true →
      ehTop x' y = true → ∑ u, ((ehSquare D).wU u : ℂ) * (W x u z y * conj (W x' u z y)) =
        if x = x' then (((ehSquare D).wY y * (ehSquare D).wZ z / (ehSquare D).wX x : ℝ) : ℂ)
        else 0 := hW.sum_U
  have h4 := hD.four_lt
  obtain ⟨-, -, he, hb⟩ := hD.pos
  have a4333 : ‖W 4 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5333 : ‖W 5 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have hα : ‖(ehEnd D : ℂ) * ((D : ℂ) * W 4 4 3 3 + ((D : ℂ) - 2))‖ = 1 := by
    rw [← norm_neg, ← neg_mul, ← t4333, a4333]
  have hβ : ‖(ehEnd D : ℂ) * ((D : ℂ) * W 5 4 3 3 + ((D : ℂ) - 2))‖ = 1 := by
    rw [← norm_neg, ← neg_mul, ← t5333, a5333]
  have t5433 : W 5 4 3 3 = conj (W 4 4 3 3) := by
    refine (eh_re_im hD a4433 a5433 hα hβ).resolve_left fun heq => ?_
    have h := sU 3 3 4 5 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [ehSquare, Fin.sum_univ_six, eq0, t4533, t5533, heq,
      show W 5 3 3 3 = W 4 3 3 3 by rw [t5333, t4333, heq], Complex.mul_conj', a4333] at h
    have hr := congrArg Complex.re h
    simp [← Complex.ofReal_pow] at hr
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ D by linarith) he.le)
      (sq_nonneg ‖W 4 4 3 3‖), mul_pos (show (0 : ℝ) < D - 2 by linarith) he]
  refine ⟨?_, a4433, hα⟩
  simp [ehValues, t3323, t2322, t2212, t1211, t1101, t0100, t0000, t1000, t1110, t2111, t2221,
    t3222, t3332, t6454, t7445, t4434, t4533, t4443, t5435, t3433, t3533, t5533,
    t5453, t1100, t1111, t2211, t2222, t3322, t3333, t4333, t5333, t4444, t5455,
    t5433]

/-- The cells of the square. -/
def ehCells : List (Fin 8 × Fin 6 × Fin 6 × Fin 6) :=
  ehTree.map Prod.fst ++ [(1, 1, 0, 0), (1, 1, 1, 1), (2, 2, 1, 1), (2, 2, 2, 2), (3, 3, 2, 2),
    (3, 3, 3, 3), (4, 3, 3, 3), (4, 4, 3, 3), (4, 4, 4, 4), (5, 3, 3, 3), (5, 4, 3, 3),
    (5, 4, 5, 5)]

/-- A gauge brings biunitary values to the normal form. -/
theorem eh_exists_normal (hD : IsExtendedHaagerupIndex D) (hW : (ehSquare D).IsBiunitary W) :
    ∃ N, GaugeEq W N ∧ (ehSquare D).IsBiunitary N ∧
      (∀ p ∈ ehValues D (N 4 4 3 3), N p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2) ∧
      ‖N 4 4 3 3‖ ^ 2 = 1 / (D - 1) ∧
      ‖(ehEnd D : ℂ) * ((D : ℂ) * N 4 4 3 3 + ((D : ℂ) - 2))‖ = 1 := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W ehTree (by decide +kernel) (by decide +kernel)
  refine ⟨act g W, ⟨g, rfl⟩, hW.act g, eh_eq_values hD (hW.act g) fun p hp => ?_⟩
  rw [hg p hp]
  simp

/-- The list `ehCells` holds every cell. -/
theorem mem_ehCells (x : Fin 8) (u z y : Fin 6)
    (h : (ehSquare D).IsCell x u z y) : (x, u, z, y) ∈ ehCells :=
  (show ∀ x u z y, (ehLeft x z && ehRes z u && ehTop x y && ehRes y u) = true →
    (x, u, z, y) ∈ ehCells by decide +kernel) x u z y h

/-- **The square of the extended Haagerup pair is rigid.** -/
theorem ehGraded_rigid (hD : IsExtendedHaagerupIndex D)
    (W W' : Cells (Fin 8) (Fin 6) (Fin 6) (Fin 6))
    (hW : (ehGraded D hD).toSquare.IsBiunitary W)
    (hW' : (ehGraded D hD).toSquare.IsBiunitary W') :
    ∃ σ : (ehGraded D hD).Symmetry, GaugeEq (σ.comp W) W' := by
  obtain ⟨N, hWN, hN, hNv, hN1, hN2⟩ := eh_exists_normal hD hW
  obtain ⟨N', hWN', hN', hN'v, hN'1, hN'2⟩ := eh_exists_normal hD hW'
  simp only [ehValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hNv hN'v
  rcases eh_re_im hD hN1 hN'1 hN2 hN'2 with h | h
  · refine (ehGraded D hD).exists_symmetry_gaugeEq (hWN.trans ?_)
    rw [hN.ext_mem hN' ehCells mem_ehCells (by simp [ehCells, ehTree, hNv, hN'v, h])]
    exact hWN'.symm
  · refine ⟨ehExchange hD, (ehExchange hD).gaugeEq_comp_of_normal hWN hWN' ?_⟩
    refine (ehExchange hD).comp_eq_of_mem hN hN' ehCells mem_ehCells ?_
    simp [ehCells, ehTree, GradedSquare.Symmetry.comp, ehExchange, Equiv.swap_apply_def, hNv,
      hN'v, h]

/-- The square of the dual of the extended Haagerup pair. -/
abbrev ehDual (D : ℝ) (h : IsExtendedHaagerupIndex D) :
    GradedSquare (Fin 6) (Fin 6) (Fin 6) (Fin 8) :=
  (ehGraded D h).swap
    (show ∀ x z, ehLeft x z = true → ![1, 3, 5, 7, 9, 9] z ≤
      ![0, 2, 4, 6, 8, 8, 10, 10] x + 1 by decide)
    (show ∀ y u, ehRes y u = true → ![0, 2, 4, 6, 8, 8] u ≤ ![1, 3, 5, 7, 9, 9] y + 1 by decide)

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- λ-lattices with the graphs of the extended Haagerup pair are isomorphic. -/
theorem ehGraded_isomorphic (hD : IsExtendedHaagerupIndex D) (hd : L.modulus = L'.modulus)
    {f : (ehGraded D hD).topShape.V ≃ L.PrincipalVertex}
    {g : (ehGraded D hD).bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : (ehGraded D hD).topShape.V ≃ L'.PrincipalVertex}
    {g' : (ehGraded D hD).bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L (ehGraded D hD).topShape (ehGraded D hD).bottomShape
      (ehGraded D hD).sideShape f g)
    (h' : IsShapeMatching L' (ehGraded D hD).topShape (ehGraded D hD).bottomShape
      (ehGraded D hD).sideShape f' g') :
    L.Isomorphic L' :=
  (ehGraded D hD).isomorphic_of_isShapeMatching hd
    (show ∀ y y', ehRes y 0 = true → ehRes y' 0 = true → y = y' by decide)
    (ehGraded_rigid hD) h h'

/-- λ-lattices with the graphs of the dual of the extended Haagerup pair are isomorphic. -/
theorem ehDual_isomorphic (hD : IsExtendedHaagerupIndex D) (hd : L.modulus = L'.modulus)
    {f : (ehDual D hD).topShape.V ≃ L.PrincipalVertex}
    {g : (ehDual D hD).bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : (ehDual D hD).topShape.V ≃ L'.PrincipalVertex}
    {g' : (ehDual D hD).bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L (ehDual D hD).topShape (ehDual D hD).bottomShape
      (ehDual D hD).sideShape f g)
    (h' : IsShapeMatching L' (ehDual D hD).topShape (ehDual D hD).bottomShape
      (ehDual D hD).sideShape f' g') :
    L.Isomorphic L' :=
  (ehDual D hD).isomorphic_of_isShapeMatching hd
    (show ∀ z z', ehLeft 0 z = true → ehLeft 0 z' = true → z = z' by decide)
    (fun _ _ => (ehGraded D hD).rigid_swap (ehGraded_rigid hD)) h h'

end SmallIndexSubfactors

end
