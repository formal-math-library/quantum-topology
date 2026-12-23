import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Rigidity

/-!
# The biunitary cells of `S₄ < S₅` are unique up to gauge

The square of the pair of graphs of `S₄ < S₅` has the odd vertices of both graphs labelled by the
irreducible representations `1, ε, 2, 3, 3'` of `S₄`, the vertices of `U` by those of `S₅` and
those of `X` by five small bimodules and three more, of weights `4, 4, 8`.  A gauge makes twenty
four values positive, and then the unitarity relations, all of them degenerate, give the others.

## Main results

* `SmallIndexSubfactors.s5Square`.
* `SmallIndexSubfactors.s5_gaugeEq`: two biunitary families on the square differ by a gauge.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

/-- The edges between the even vertices of the dual graph of `S₄ < S₅` and the odd vertices. -/
def s5Adj : Fin 8 → Fin 5 → Bool := fun x y =>
  (![[0], [1], [2], [3], [4], [0, 3], [1, 4], [2, 3, 4]] x : List (Fin 5)).contains y

/-- The edges of the principal graph of `S₄ < S₅`: restriction of representations. -/
def s5Res : Fin 5 → Fin 7 → Bool := fun y u =>
  (![[0], [1], [0, 3], [1, 4], [2, 3], [2, 4], [3, 4]] u : List (Fin 5)).contains y

/-- The square of four graphs of `S₄ < S₅`. -/
noncomputable def s5Square : Square (Fin 8) (Fin 5) (Fin 5) (Fin 7) where
  top := s5Adj
  left := s5Adj
  right := s5Res
  bottom := s5Res
  wX := ![1, 1, 2, 3, 3, 4, 4, 8]
  wY := fun y => √5 * ![1, 1, 2, 3, 3] y
  wZ := fun y => √5 * ![1, 1, 2, 3, 3] y
  wU := ![1, 1, 4, 4, 5, 5, 6]

/-- Twenty four cells, each with an edge that is on none of the later ones. -/
def s5Tree : List ((Fin 8 × Fin 7 × Fin 5 × Fin 5) × Edge (Fin 8) (Fin 5) (Fin 5) (Fin 7)) :=
  [((0, 2, 0, 0), .inl (.inl (0, 0))), ((5, 0, 0, 0), .inl (.inr (0, 0))),
    ((7, 4, 3, 2), .inr (.inr (2, 4))), ((2, 5, 2, 2), .inl (.inl (2, 2))),
    ((1, 1, 1, 1), .inl (.inl (1, 1))), ((7, 4, 2, 3), .inl (.inr (2, 4))),
    ((6, 3, 4, 1), .inr (.inr (1, 3))), ((5, 2, 3, 0), .inl (.inl (5, 0))),
    ((7, 6, 4, 4), .inl (.inr (4, 6))), ((7, 6, 3, 4), .inr (.inr (4, 6))),
    ((6, 3, 1, 4), .inl (.inr (1, 3))), ((7, 5, 2, 2), .inl (.inl (7, 2))),
    ((7, 5, 2, 4), .inl (.inr (2, 5))), ((6, 1, 1, 1), .inl (.inl (6, 1))),
    ((4, 3, 4, 4), .inl (.inl (4, 4))), ((5, 2, 0, 3), .inl (.inr (0, 2))),
    ((7, 6, 3, 3), .inl (.inr (3, 6))), ((6, 3, 4, 4), .inl (.inl (6, 4))),
    ((7, 3, 4, 4), .inl (.inr (4, 3))), ((3, 2, 3, 3), .inl (.inl (3, 3))),
    ((5, 2, 3, 3), .inl (.inl (5, 3))), ((7, 4, 3, 3), .inl (.inr (3, 4))),
    ((7, 5, 4, 4), .inl (.inl (7, 4))), ((7, 2, 3, 3), .inl (.inl (7, 3)))]
/-- The values that the cells of `s5Tree` force on the other cells. -/
noncomputable def s5Values : List ((Fin 8 × Fin 7 × Fin 5 × Fin 5) × ℝ) :=
  [((0, 0, 0, 0), 1), ((0, 2, 0, 0), 1), ((1, 1, 1, 1), 1), ((1, 3, 1, 1), 1), ((2, 4, 2, 2), 1),
    ((2, 5, 2, 2), 1), ((3, 2, 3, 3), 1), ((3, 4, 3, 3), -1), ((3, 6, 3, 3), -1),
    ((4, 3, 4, 4), 1), ((4, 5, 4, 4), -1), ((4, 6, 4, 4), -1), ((5, 0, 0, 0), 1),
    ((5, 2, 0, 0), -1 / 4), ((5, 2, 0, 3), √15 / 4), ((5, 2, 3, 0), √15 / 4),
    ((5, 2, 3, 3), 1 / 4), ((5, 4, 3, 3), -1), ((5, 6, 3, 3), 1), ((6, 1, 1, 1), 1),
    ((6, 3, 1, 1), -1 / 4), ((6, 3, 1, 4), √15 / 4), ((6, 3, 4, 1), √15 / 4),
    ((6, 3, 4, 4), 1 / 4), ((6, 5, 4, 4), -1), ((6, 6, 4, 4), 1), ((7, 2, 3, 3), 1),
    ((7, 3, 4, 4), 1), ((7, 4, 2, 2), -1 / 2), ((7, 4, 2, 3), √3 / 2), ((7, 4, 3, 2), √3 / 2),
    ((7, 4, 3, 3), 1 / 2), ((7, 5, 2, 2), 1 / 2), ((7, 5, 2, 4), √3 / 2),
    ((7, 5, 4, 2), -(√3 / 2)), ((7, 5, 4, 4), 1 / 2), ((7, 6, 3, 3), 1 / 4),
    ((7, 6, 3, 4), √15 / 4), ((7, 6, 4, 3), -(√15 / 4)), ((7, 6, 4, 4), 1 / 4)]

variable {W : Cells (Fin 8) (Fin 5) (Fin 5) (Fin 7)}

/-- The absolute values of the diagonal cells of the five blocks of size two. -/
private theorem s5_norm_diag (hW : s5Square.IsBiunitary W) :
    ‖W 5 2 0 0‖ = 1 / 4 ∧ ‖W 5 2 3 3‖ = 1 / 4 ∧ ‖W 6 3 1 1‖ = 1 / 4 ∧ ‖W 6 3 4 4‖ = 1 / 4 ∧
    ‖W 7 4 2 2‖ = 1 / 2 ∧ ‖W 7 4 3 3‖ = 1 / 2 ∧ ‖W 7 5 2 2‖ = 1 / 2 ∧ ‖W 7 5 4 4‖ = 1 / 2 ∧
    ‖W 7 6 3 3‖ = 1 / 4 ∧ ‖W 7 6 4 4‖ = 1 / 4 := by
  have n1 : ∀ {x u z y}, s5Square.left x z = true → s5Square.bottom z u = true →
      (∀ y', s5Square.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a0200 : ‖W 0 2 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3233 : ‖W 3 2 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7233 : ‖W 7 2 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1311 : ‖W 1 3 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4344 : ‖W 4 3 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7344 : ‖W 7 3 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2422 : ‖W 2 4 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2522 : ‖W 2 5 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3433 : ‖W 3 4 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5433 : ‖W 5 4 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3633 : ‖W 3 6 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5633 : ‖W 5 6 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4544 : ‖W 4 5 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6544 : ‖W 6 5 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4644 : ‖W 4 6 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6644 : ‖W 6 6 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have s55 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have a5200 : ‖W 5 2 0 0‖ = 1 / 4 := by
    have h := hW.sum_norm_sq_X 0 0 2 (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_eight, hW.eq_zero, a0200] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a5233 : ‖W 5 2 3 3‖ = 1 / 4 := by
    have h := hW.sum_norm_sq_X 3 3 2 (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_eight, hW.eq_zero, a3233, a7233] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a6311 : ‖W 6 3 1 1‖ = 1 / 4 := by
    have h := hW.sum_norm_sq_X 1 1 3 (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_eight, hW.eq_zero, a1311] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a6344 : ‖W 6 3 4 4‖ = 1 / 4 := by
    have h := hW.sum_norm_sq_X 4 4 3 (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_eight, hW.eq_zero, a4344, a7344] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a7422 : ‖W 7 4 2 2‖ = 1 / 2 := by
    have h := hW.sum_norm_sq_X 2 2 4 (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_eight, hW.eq_zero, a2422] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a7433 : ‖W 7 4 3 3‖ = 1 / 2 := by
    have h := hW.sum_norm_sq_X 3 3 4 (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_eight, hW.eq_zero, a3433, a5433] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a7522 : ‖W 7 5 2 2‖ = 1 / 2 := by
    have h := hW.sum_norm_sq_X 2 2 5 (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_eight, hW.eq_zero, a2522] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a7544 : ‖W 7 5 4 4‖ = 1 / 2 := by
    have h := hW.sum_norm_sq_X 4 4 5 (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_eight, hW.eq_zero, a4544, a6544] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a7633 : ‖W 7 6 3 3‖ = 1 / 4 := by
    have h := hW.sum_norm_sq_X 3 3 6 (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_eight, hW.eq_zero, a3633, a5633] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a7644 : ‖W 7 6 4 4‖ = 1 / 4 := by
    have h := hW.sum_norm_sq_X 4 4 6 (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_eight, hW.eq_zero, a4644, a6644] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  exact ⟨a5200, a5233, a6311, a6344, a7422, a7433, a7522, a7544, a7633, a7644⟩

/-- The absolute values of the other cells of the blocks of size two. -/
private theorem s5_norm_off (hW : s5Square.IsBiunitary W) :
    ‖W 5 2 0 3‖ = √15 / 4 ∧ ‖W 5 2 3 0‖ = √15 / 4 ∧ ‖W 6 3 1 4‖ = √15 / 4 ∧
    ‖W 6 3 4 1‖ = √15 / 4 ∧ ‖W 7 4 2 3‖ = √3 / 2 ∧ ‖W 7 4 3 2‖ = √3 / 2 ∧ ‖W 7 5 2 4‖ = √3 / 2 ∧
    ‖W 7 6 3 4‖ = √15 / 4 := by
  obtain ⟨a5200, -, a6311, -, a7422, -, a7522, -, a7633, -⟩ := s5_norm_diag hW
  have s15 : √15 ^ 2 = (15 : ℝ) := Real.sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have a5203 : ‖W 5 2 0 3‖ = √15 / 4 := by
    have h := hW.sum_norm_sq_Y 5 2 0 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, a5200] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √15 4 2]
  have a5230 : ‖W 5 2 3 0‖ = √15 / 4 := by
    have h := hW.sum_norm_sq_Z 5 2 0 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, a5200] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √15 4 2]
  have a6314 : ‖W 6 3 1 4‖ = √15 / 4 := by
    have h := hW.sum_norm_sq_Y 6 3 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, a6311] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √15 4 2]
  have a6341 : ‖W 6 3 4 1‖ = √15 / 4 := by
    have h := hW.sum_norm_sq_Z 6 3 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, a6311] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √15 4 2]
  have a7423 : ‖W 7 4 2 3‖ = √3 / 2 := by
    have h := hW.sum_norm_sq_Y 7 4 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, a7422] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √3 2 2]
  have a7432 : ‖W 7 4 3 2‖ = √3 / 2 := by
    have h := hW.sum_norm_sq_Z 7 4 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, a7422] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √3 2 2]
  have a7524 : ‖W 7 5 2 4‖ = √3 / 2 := by
    have h := hW.sum_norm_sq_Y 7 5 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, a7522] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √3 2 2]
  have a7634 : ‖W 7 6 3 4‖ = √15 / 4 := by
    have h := hW.sum_norm_sq_Y 7 6 3 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, a7633] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √15 4 2]
  exact ⟨a5203, a5230, a6314, a6341, a7423, a7432, a7524, a7634⟩

/-- The values on `s5Tree`. -/
private theorem s5_tree_values (hW : s5Square.IsBiunitary W)
    (hn : ∀ p ∈ s5Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 0 2 0 0 = 1 ∧ W 5 0 0 0 = 1 ∧ W 7 4 3 2 = (√3 : ℂ) / 2 ∧ W 2 5 2 2 = 1 ∧ W 1 1 1 1 = 1 ∧
    W 7 4 2 3 = (√3 : ℂ) / 2 ∧ W 6 3 4 1 = (√15 : ℂ) / 4 ∧ W 5 2 3 0 = (√15 : ℂ) / 4 ∧
    W 7 6 4 4 = 1 / 4 ∧ W 7 6 3 4 = (√15 : ℂ) / 4 ∧ W 6 3 1 4 = (√15 : ℂ) / 4 ∧
    W 7 5 2 2 = 1 / 2 ∧ W 7 5 2 4 = (√3 : ℂ) / 2 ∧ W 6 1 1 1 = 1 ∧ W 4 3 4 4 = 1 ∧
    W 5 2 0 3 = (√15 : ℂ) / 4 ∧ W 7 6 3 3 = 1 / 4 ∧ W 6 3 4 4 = 1 / 4 ∧ W 7 3 4 4 = 1 ∧
    W 3 2 3 3 = 1 ∧ W 5 2 3 3 = 1 / 4 ∧ W 7 4 3 3 = 1 / 2 ∧ W 7 5 4 4 = 1 / 2 ∧ W 7 2 3 3 = 1 := by
  obtain ⟨a5200, a5233, a6311, a6344, a7422, a7433, a7522, a7544, a7633, a7644⟩ := s5_norm_diag hW
  obtain ⟨a5203, a5230, a6314, a6341, a7423, a7432, a7524, a7634⟩ := s5_norm_off hW
  have n1 : ∀ {x u z y}, s5Square.left x z = true → s5Square.bottom z u = true →
      (∀ y', s5Square.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a0200 : ‖W 0 2 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5000 : ‖W 5 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2522 : ‖W 2 5 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1111 : ‖W 1 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6111 : ‖W 6 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4344 : ‖W 4 3 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7344 : ‖W 7 3 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3233 : ‖W 3 2 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7233 : ‖W 7 2 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  simp only [s5Tree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, a0200, a5000, a7432, a2522, a1111, a7423, a6341, a5230, a7644, a7634, a6314, a7522,
    a7524, a6111, a4344, a5203, a7633, a6344, a7344, a3233, a5233, a7433, a7544, a7233] at hn
  push_cast at hn
  exact hn

/-- The values derived in the blocks of size two. -/
private theorem s5_block_values (hW : s5Square.IsBiunitary W)
    (hn : ∀ p ∈ s5Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 5 2 0 0 = -1 / 4 ∧ W 6 3 1 1 = -1 / 4 ∧ W 7 4 2 2 = -1 / 2 ∧ W 7 5 4 2 = -((√3 : ℂ) / 2) ∧
    W 7 6 4 3 = -((√15 : ℂ) / 4) ∧ W 0 0 0 0 = 1 ∧ W 1 3 1 1 = 1 ∧ W 2 4 2 2 = 1 := by
  obtain ⟨t0200, t5000, t7432, t2522, t1111, t7423, t6341, t5230, t7644, t7634, t6314, t7522,
    t7524, t6111, t4344, t5203, t7633, t6344, t7344, t3233, t5233, t7433, t7544, t7233⟩ :=
    s5_tree_values hW hn
  have c15 : (√15 : ℂ) ≠ 0 := by simp
  have c3 : (√3 : ℂ) ≠ 0 := by simp
  have h2 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h4 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have t5200 : W 5 2 0 0 = (-1 / 4 : ℂ) := by
    have h := hW.sum_Y 5 2 0 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, map_ofNat, t5230, t5203, t5233] at h
    apply mul_right_cancel₀ c15
    linear_combination 4 * h
  have t6311 : W 6 3 1 1 = (-1 / 4 : ℂ) := by
    have h := hW.sum_Y 6 3 1 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, map_ofNat, t6341, t6314, t6344] at h
    apply mul_right_cancel₀ c15
    linear_combination 4 * h
  have t7422 : W 7 4 2 2 = (-1 / 2 : ℂ) := by
    have h := hW.sum_Y 7 4 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, map_ofNat, t7432, t7423, t7433] at h
    apply mul_right_cancel₀ c3
    linear_combination 2 * h
  have t7542 : W 7 5 4 2 = -((√3 : ℂ) / 2) := by
    have h := hW.sum_Y 7 5 4 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, map_ofNat, t7522, t7544, t7524] at h
    apply mul_right_cancel₀ h2
    linear_combination h
  have t7643 : W 7 6 4 3 = -((√15 : ℂ) / 4) := by
    have h := hW.sum_Y 7 6 4 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, map_ofNat, t7633, t7644, t7634] at h
    apply mul_right_cancel₀ h4
    linear_combination h
  have t0000 : W 0 0 0 0 = 1 := by
    have h := hW.sum_U 0 0 0 5 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t5000, t0200,
      t5200] at h
    linear_combination h
  have t1311 : W 1 3 1 1 = 1 := by
    have h := hW.sum_U 1 1 1 6 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t1111, t6111,
      t6311] at h
    linear_combination -h
  have t2422 : W 2 4 2 2 = 1 := by
    have h := hW.sum_U 2 2 2 7 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t2522, t7522,
      t7422] at h
    linear_combination (-2 / 5 : ℂ) * h
  exact ⟨t5200, t6311, t7422, t7542, t7643, t0000, t1311, t2422⟩

/-- The values derived in the blocks of size three. -/
private theorem s5_corner_values (hW : s5Square.IsBiunitary W)
    (hn : ∀ p ∈ s5Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 3 4 3 3 = -1 ∧ W 3 6 3 3 = -1 ∧ W 5 4 3 3 = -1 ∧ W 5 6 3 3 = 1 ∧ W 4 5 4 4 = -1 ∧
    W 4 6 4 4 = -1 ∧ W 6 5 4 4 = -1 ∧ W 6 6 4 4 = 1 := by
  obtain ⟨t0200, t5000, t7432, t2522, t1111, t7423, t6341, t5230, t7644, t7634, t6314, t7522,
    t7524, t6111, t4344, t5203, t7633, t6344, t7344, t3233, t5233, t7433, t7544, t7233⟩ :=
    s5_tree_values hW hn
  have n1 : ∀ {x u z y}, s5Square.left x z = true → s5Square.bottom z u = true →
      (∀ y', s5Square.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a3433 : ‖W 3 4 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3633 : ‖W 3 6 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5433 : ‖W 5 4 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5633 : ‖W 5 6 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4544 : ‖W 4 5 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4644 : ‖W 4 6 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6544 : ‖W 6 5 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6644 : ‖W 6 6 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  obtain ⟨t3433, hp3633⟩ : W 3 4 3 3 = ((-1 : ℝ) : ℂ) ∧
      ((3 / 2 : ℝ) : ℂ) * W 3 6 3 3 = -((4 + 5 / 2 * (-1) : ℝ) : ℂ) := by
    refine eq_of_degenerate (s := 1) (r := 1) ?_ a3633 a3433 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h := hW.sum_U 3 3 3 7 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t3233, t7233,
      t7433, t7633] at h
    push_cast
    linear_combination h
  have t3633 : W 3 6 3 3 = -1 := by
    push_cast at hp3633
    linear_combination (2 / 3 : ℂ) * hp3633
  push_cast at t3433
  obtain ⟨t5433, hp5633⟩ : W 5 4 3 3 = ((-1 : ℝ) : ℂ) ∧
      ((3 / 2 : ℝ) : ℂ) * W 5 6 3 3 = -((1 + 5 / 2 * (-1) : ℝ) : ℂ) := by
    refine eq_of_degenerate (s := 1) (r := 1) ?_ a5633 a5433 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h := hW.sum_U 3 3 5 7 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t5233, t7233,
      t7433, t7633] at h
    push_cast
    linear_combination h
  have t5633 : W 5 6 3 3 = 1 := by
    push_cast at hp5633
    linear_combination (2 / 3 : ℂ) * hp5633
  push_cast at t5433
  obtain ⟨t4544, hp4644⟩ : W 4 5 4 4 = ((-1 : ℝ) : ℂ) ∧
      ((3 / 2 : ℝ) : ℂ) * W 4 6 4 4 = -((4 + 5 / 2 * (-1) : ℝ) : ℂ) := by
    refine eq_of_degenerate (s := 1) (r := 1) ?_ a4644 a4544 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h := hW.sum_U 4 4 4 7 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t4344, t7344,
      t7544, t7644] at h
    push_cast
    linear_combination h
  have t4644 : W 4 6 4 4 = -1 := by
    push_cast at hp4644
    linear_combination (2 / 3 : ℂ) * hp4644
  push_cast at t4544
  obtain ⟨t6544, hp6644⟩ : W 6 5 4 4 = ((-1 : ℝ) : ℂ) ∧
      ((3 / 2 : ℝ) : ℂ) * W 6 6 4 4 = -((1 + 5 / 2 * (-1) : ℝ) : ℂ) := by
    refine eq_of_degenerate (s := 1) (r := 1) ?_ a6644 a6544 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h := hW.sum_U 4 4 6 7 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [s5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t6344, t7344,
      t7544, t7644] at h
    push_cast
    linear_combination h
  have t6644 : W 6 6 4 4 = 1 := by
    push_cast at hp6644
    linear_combination (2 / 3 : ℂ) * hp6644
  push_cast at t6544
  exact ⟨t3433, t3633, t5433, t5633, t4544, t4644, t6544, t6644⟩

/-- A biunitary family whose values on `s5Tree` are non-negative has the values `s5Values`. -/
theorem s5_eq_values (hW : s5Square.IsBiunitary W)
    (hn : ∀ p ∈ s5Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    ∀ p ∈ s5Values, W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (p.2 : ℂ) := by
  obtain ⟨t0200, t5000, t7432, t2522, t1111, t7423, t6341, t5230, t7644, t7634, t6314, t7522,
    t7524, t6111, t4344, t5203, t7633, t6344, t7344, t3233, t5233, t7433, t7544, t7233⟩ :=
    s5_tree_values hW hn
  obtain ⟨t5200, t6311, t7422, t7542, t7643, t0000, t1311, t2422⟩ :=
    s5_block_values hW hn
  obtain ⟨t3433, t3633, t5433, t5633, t4544, t4644, t6544, t6644⟩ :=
    s5_corner_values hW hn
  simp [s5Values, t0000, t0200, t1111, t1311, t2422, t2522, t3233, t3433, t3633, t4344, t4544,
    t4644, t5000, t5200, t5203, t5230, t5233, t5433, t5633, t6111, t6311, t6314, t6341, t6344,
      t6544, t6644, t7233, t7344, t7422, t7423, t7432, t7433, t7522, t7524, t7542, t7544, t7633,
        t7634, t7643, t7644]

/-- **The cells of `S₄ < S₅` are unique up to gauge.** -/
theorem s5_gaugeEq {W W' : Cells (Fin 8) (Fin 5) (Fin 5) (Fin 7)} (hW : s5Square.IsBiunitary W)
    (hW' : s5Square.IsBiunitary W') : GaugeEq W W' := by
  have key : ∀ {V : Cells (Fin 8) (Fin 5) (Fin 5) (Fin 7)}, s5Square.IsBiunitary V →
      ∃ g, ∀ p ∈ s5Values, act g V p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (p.2 : ℂ) := by
    intro V hV
    obtain ⟨g, hg⟩ := exists_act_eq_norm V s5Tree (by decide +kernel) (by decide +kernel)
    refine ⟨g, s5_eq_values (hV.act g) fun p hp => ?_⟩
    rw [hg p hp]
    simp
  obtain ⟨g, hg⟩ := key hW
  obtain ⟨g', hg'⟩ := key hW'
  have h : act g W = act g' W' := (hW.act g).ext_mem (hW'.act g') (s5Values.map Prod.fst)
    (by decide +kernel) (List.forall_mem_map.2 fun p hp => (hg p hp).trans (hg' p hp).symm)
  exact GaugeEq.trans ⟨g, h⟩ (GaugeEq.symm ⟨g', rfl⟩)

end SmallIndexSubfactors
