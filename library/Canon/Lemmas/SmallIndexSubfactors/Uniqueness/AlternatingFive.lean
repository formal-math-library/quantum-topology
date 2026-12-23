import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AlternatingCorner
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Rigidity

/-!
# The biunitary cells of `A₄ < A₅` up to gauge

The square of the pair of graphs of `A₄ < A₅` has the odd vertices of both graphs labelled by the
irreducible representations `1, ω, ω̄, 3` of `A₄`, the vertices of `U` by the representations
`1, 3, 3', 4, 5` of `A₅` and those of `X` by four vertices of weights `1, 1, 1, 3` and three of
weight `4`.  A gauge makes seventeen values positive.  The others are then those of `a5Values q`
for one of two complex conjugate numbers `q`, and exchanging `3` and `3'` exchanges the two.

## Main results

* `SmallIndexSubfactors.a5Square`, `SmallIndexSubfactors.a5Swap`.
* `SmallIndexSubfactors.a5_gaugeEq_or`: two biunitary families differ by a gauge, followed or not
  by the exchange of `3` and `3'`.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

/-- The graph between the even and the odd vertices of the dual graph of `A₄ < A₅`. -/
def a5Top : Fin 7 → Fin 4 → Bool := fun x y =>
  (![[0], [1], [2], [3], [0, 3], [1, 3], [2, 3]] x : List (Fin 4)).contains y

/-- The twisted graph: the even vertices against the duals of the odd vertices. -/
def a5Left : Fin 7 → Fin 4 → Bool := fun x z =>
  (![[0], [1], [2], [3], [0, 3], [2, 3], [1, 3]] x : List (Fin 4)).contains z

/-- The principal graph of `A₄ < A₅`: restriction of representations. -/
def a5Res : Fin 4 → Fin 5 → Bool := fun y u =>
  (![[0], [3], [3], [0, 3], [1, 2, 3]] u : List (Fin 4)).contains y

/-- The square of four graphs of `A₄ < A₅`. -/
noncomputable def a5Square : Square (Fin 7) (Fin 4) (Fin 4) (Fin 5) where
  top := a5Top
  left := a5Left
  right := a5Res
  bottom := a5Res
  wX := ![1, 1, 1, 3, 4, 4, 4]
  wY := fun y => √5 * ![1, 1, 1, 3] y
  wZ := fun y => √5 * ![1, 1, 1, 3] y
  wU := ![1, 3, 3, 4, 5]

/-- Seventeen cells, each with an edge that is on none of the later ones. -/
def a5Tree : List ((Fin 7 × Fin 5 × Fin 4 × Fin 4) × Edge (Fin 7) (Fin 4) (Fin 4) (Fin 5)) :=
  [((3, 1, 3, 3), .inl (.inr (3, 1))), ((3, 2, 3, 3), .inl (.inr (3, 2))),
    ((4, 3, 0, 3), .inl (.inr (0, 3))), ((3, 3, 3, 3), .inr (.inr (3, 3))),
    ((3, 4, 3, 3), .inl (.inl (3, 3))), ((4, 4, 3, 3), .inl (.inl (4, 3))),
    ((4, 3, 3, 0), .inl (.inr (3, 3))), ((5, 4, 2, 3), .inr (.inl (5, 2))),
    ((5, 4, 3, 3), .inl (.inl (5, 3))), ((5, 4, 3, 1), .inl (.inl (5, 1))),
    ((6, 4, 1, 3), .inr (.inl (6, 1))), ((6, 4, 3, 3), .inl (.inl (6, 3))),
    ((6, 4, 3, 2), .inl (.inl (6, 2))), ((0, 0, 0, 0), .inl (.inl (0, 0))),
    ((4, 0, 0, 0), .inl (.inl (4, 0))), ((1, 4, 1, 1), .inl (.inl (1, 1))),
    ((2, 4, 2, 2), .inl (.inl (2, 2)))]

/-- The normal form of the values, with one free number `q`. -/
noncomputable def a5Values (q : ℂ) : List ((Fin 7 × Fin 5 × Fin 4 × Fin 4) × ℂ) :=
  [((0, 0, 0, 0), 1), ((0, 3, 0, 0), 1), ((1, 4, 1, 1), 1), ((2, 4, 2, 2), 1), ((3, 1, 3, 3), 1),
    ((3, 2, 3, 3), 1), ((3, 3, 3, 3), 1), ((3, 4, 3, 3), 1), ((4, 0, 0, 0), 1),
    ((4, 1, 3, 3), -1), ((4, 2, 3, 3), -1), ((4, 3, 0, 0), -1 / 4),
    ((4, 3, 0, 3), (√15 : ℂ) / 4), ((4, 3, 3, 0), (√15 : ℂ) / 4), ((4, 3, 3, 3), 1 / 4),
    ((4, 4, 3, 3), 1), ((5, 1, 3, 3), q), ((5, 2, 3, 3), conj q), ((5, 3, 3, 3), -1),
    ((5, 4, 2, 1), -1 / 2), ((5, 4, 2, 3), (√3 : ℂ) / 2), ((5, 4, 3, 1), (√3 : ℂ) / 2),
    ((5, 4, 3, 3), 1 / 2), ((6, 1, 3, 3), conj q), ((6, 2, 3, 3), q), ((6, 3, 3, 3), -1),
    ((6, 4, 1, 2), -1 / 2), ((6, 4, 1, 3), (√3 : ℂ) / 2), ((6, 4, 3, 2), (√3 : ℂ) / 2),
    ((6, 4, 3, 3), 1 / 2)]

variable {W : Cells (Fin 7) (Fin 4) (Fin 4) (Fin 5)}

/-- The absolute values on the blocks of size two. -/
private theorem a5_norms (hW : a5Square.IsBiunitary W) :
    ‖W 4 3 3 3‖ = 1 / 4 ∧ ‖W 5 4 3 3‖ = 1 / 2 ∧ ‖W 6 4 3 3‖ = 1 / 2 ∧
    ‖W 4 3 0 3‖ = √15 / 4 ∧ ‖W 4 3 3 0‖ = √15 / 4 ∧ ‖W 5 4 2 3‖ = √3 / 2 ∧
    ‖W 5 4 3 1‖ = √3 / 2 ∧ ‖W 6 4 1 3‖ = √3 / 2 ∧ ‖W 6 4 3 2‖ = √3 / 2 := by
  have s55 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have s15 : √15 ^ 2 = (15 : ℝ) := Real.sq_sqrt (by norm_num)
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have n1 : ∀ {x u z y}, a5Square.left x z = true → a5Square.bottom z u = true →
      (∀ y', a5Square.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a3333 : ‖W 3 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5133 : ‖W 5 1 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5233 : ‖W 5 2 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5333 : ‖W 5 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6133 : ‖W 6 1 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6233 : ‖W 6 2 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6333 : ‖W 6 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4333 : ‖W 4 3 3 3‖ = 1 / 4 := by
    have h := hW.sum_norm_sq_X 3 3 3 (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_seven, hW.eq_zero, a3333, a5333, a6333] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a5433 : ‖W 5 4 3 3‖ = 1 / 2 := by
    have h := hW.sum_norm_sq_U 3 3 5 (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_five, hW.eq_zero, a5133, a5233, a5333] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a6433 : ‖W 6 4 3 3‖ = 1 / 2 := by
    have h := hW.sum_norm_sq_U 3 3 6 (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_five, hW.eq_zero, a6133, a6233, a6333] at h
    refine norm_eq_of_sq_eq (by norm_num) ?_
    linarith
  have a4303 : ‖W 4 3 0 3‖ = √15 / 4 := by
    have h := hW.sum_norm_sq_Z 4 3 3 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, a4333] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √15 4 2]
  have a4330 : ‖W 4 3 3 0‖ = √15 / 4 := by
    have h := hW.sum_norm_sq_Y 4 3 3 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, a4333] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √15 4 2]
  have a5423 : ‖W 5 4 2 3‖ = √3 / 2 := by
    have h := hW.sum_norm_sq_Z 5 4 3 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, a5433] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √3 2 2]
  have a5431 : ‖W 5 4 3 1‖ = √3 / 2 := by
    have h := hW.sum_norm_sq_Y 5 4 3 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, a5433] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √3 2 2]
  have a6413 : ‖W 6 4 1 3‖ = √3 / 2 := by
    have h := hW.sum_norm_sq_Z 6 4 3 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, a6433] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √3 2 2]
  have a6432 : ‖W 6 4 3 2‖ = √3 / 2 := by
    have h := hW.sum_norm_sq_Y 6 4 3 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, a6433] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    linarith [div_pow √3 2 2]
  exact ⟨a4333, a5433, a6433, a4303, a4330, a5423, a5431, a6413, a6432⟩

/-- The values on `a5Tree`. -/
private theorem a5_tree_values (hW : a5Square.IsBiunitary W) (hn : ∀ p ∈ a5Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 3 1 3 3 = 1 ∧ W 3 2 3 3 = 1 ∧ W 4 3 0 3 = (√15 : ℂ) / 4 ∧ W 3 3 3 3 = 1 ∧
    W 3 4 3 3 = 1 ∧ W 4 4 3 3 = 1 ∧ W 4 3 3 0 = (√15 : ℂ) / 4 ∧ W 5 4 2 3 = (√3 : ℂ) / 2 ∧
    W 5 4 3 3 = 1 / 2 ∧ W 5 4 3 1 = (√3 : ℂ) / 2 ∧ W 6 4 1 3 = (√3 : ℂ) / 2 ∧
    W 6 4 3 3 = 1 / 2 ∧ W 6 4 3 2 = (√3 : ℂ) / 2 ∧ W 0 0 0 0 = 1 ∧ W 4 0 0 0 = 1 ∧
    W 1 4 1 1 = 1 ∧ W 2 4 2 2 = 1 := by
  obtain ⟨-, a5433, a6433, a4303, a4330, a5423, a5431, a6413, a6432⟩ := a5_norms hW
  have n1 : ∀ {x u z y}, a5Square.left x z = true → a5Square.bottom z u = true →
      (∀ y', a5Square.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a3133 : ‖W 3 1 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3233 : ‖W 3 2 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3333 : ‖W 3 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3433 : ‖W 3 4 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4433 : ‖W 4 4 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4000 : ‖W 4 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1411 : ‖W 1 4 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2422 : ‖W 2 4 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  simp only [a5Tree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, a3133, a3233, a3333, a3433, a4433, a0000, a4000, a1411, a2422, a5433, a6433,
    a4303, a4330, a5423, a5431, a6413, a6432] at hn
  push_cast at hn
  exact hn

/-- The values derived in the corner of size four. -/
private theorem a5_corner_values (hW : a5Square.IsBiunitary W) (hn : ∀ p ∈ a5Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 4 3 3 3 = 1 / 4 ∧ W 5 3 3 3 = -1 ∧ W 6 3 3 3 = -1 ∧ W 4 1 3 3 = -1 ∧ W 4 2 3 3 = -1 ∧
    W 6 1 3 3 = conj (W 5 1 3 3) ∧ W 5 2 3 3 = conj (W 5 1 3 3) ∧ W 6 2 3 3 = W 5 1 3 3 ∧
    (W 5 1 3 3).re = 1 / 4 ∧ (W 5 1 3 3).im ^ 2 = 15 / 16 := by
  obtain ⟨t3133, t3233, -, t3333, t3433, t4433, -, -, t5433, -, -, t6433, -, -, -, -, -⟩ :=
    a5_tree_values hW hn
  obtain ⟨a4333, -, -, -, -, -, -, -, -⟩ := a5_norms hW
  have n1 : ∀ {x u z y}, a5Square.left x z = true → a5Square.bottom z u = true →
      (∀ y', a5Square.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a4133 : ‖W 4 1 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4233 : ‖W 4 2 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5133 : ‖W 5 1 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5233 : ‖W 5 2 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6133 : ‖W 6 1 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6233 : ‖W 6 2 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5333 : ‖W 5 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6333 : ‖W 6 3 3 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have ha : ‖4 * W 4 3 3 3‖ = 1 := by simp [a4333]
  have hA : 3 * (W 4 1 3 3 + W 4 2 3 3) + 4 * W 4 3 3 3 + 5 = 0 := by
    have h := hW.sum_U 3 3 4 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_five, hW.eq_zero, t3133, t3233, t3333,
      t3433, t4433] at h
    linear_combination h
  have hB : 3 * (W 5 1 3 3 + W 5 2 3 3) + 4 * W 5 3 3 3 + 5 / 2 = 0 := by
    have h := hW.sum_U 3 3 5 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_five, hW.eq_zero, t3133, t3233, t3333,
      t3433, t5433] at h
    linear_combination h
  have hAB : 3 * (W 4 1 3 3 * conj (W 5 1 3 3) + W 4 2 3 3 * conj (W 5 2 3 3)) +
      4 * W 4 3 3 3 * conj (W 5 3 3 3) + 5 / 2 = 0 := by
    have h := hW.sum_U 3 3 4 5 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_five, hW.eq_zero, map_ofNat, t4433, t5433] at h
    linear_combination h
  have hab := im_relation ha a5333 a4133 a4233 a5133 a5233 hA hB hAB
  have h34 : 3 + 4 * W 4 3 3 3 + 2 * W 5 3 3 3 + 2 * W 6 3 3 3 = 0 := by
    have h := hW.sum_X 3 3 3 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t3333, t3433,
      t4433, t5433, t6433] at h
    linear_combination h
  obtain ⟨ta, tb, tc⟩ := corner_third_column ha a5333 a6333 h34 hab
  have t4333 : W 4 3 3 3 = 1 / 4 := by linear_combination (1 / 4 : ℂ) * ta
  have h14 : 3 + 4 * W 4 1 3 3 + 2 * W 5 1 3 3 + 2 * W 6 1 3 3 = 0 := by
    have h := hW.sum_X 3 3 1 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t3133, t3433,
      t4433, t5433, t6433] at h
    linear_combination h
  have h13 : 3 + W 4 1 3 3 - 4 * W 5 1 3 3 - 4 * W 6 1 3 3 = 0 := by
    have h := hW.sum_X 3 3 1 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t3133, t3333,
      t4333, tb, tc] at h
    linear_combination h
  obtain ⟨t4133, t6133, hre1, him1⟩ := corner_first_column a5133 a6133 h14 h13
  have h24 : 3 + 4 * W 4 2 3 3 + 2 * W 5 2 3 3 + 2 * W 6 2 3 3 = 0 := by
    have h := hW.sum_X 3 3 2 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t3233, t3433,
      t4433, t5433, t6433] at h
    linear_combination h
  have h23 : 3 + W 4 2 3 3 - 4 * W 5 2 3 3 - 4 * W 6 2 3 3 = 0 := by
    have h := hW.sum_X 3 3 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_seven, hW.eq_zero, map_ofNat, t3233, t3333,
      t4333, tb, tc] at h
    linear_combination h
  obtain ⟨t4233, t6233, hre2, him2⟩ := corner_first_column a5233 a6233 h24 h23
  have h12 : 3 + 4 * (1 + W 5 1 3 3 * conj (W 5 2 3 3) + conj (W 5 1 3 3) * W 5 2 3 3) = 0 := by
    have h := hW.sum_X 3 3 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_seven, hW.eq_zero, t3133, t3233,
      t4133, t4233, t6133, t6233] at h
    linear_combination h
  have t5233 := corner_second_column hre1 him1 hre2 him2 h12
  rw [t5233, Complex.conj_conj] at t6233
  exact ⟨t4333, tb, tc, t4133, t4233, t6133, t5233, t6233, hre1, him1⟩

/-- The values derived in the blocks of size two. -/
private theorem a5_block_values (hW : a5Square.IsBiunitary W) (hn : ∀ p ∈ a5Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 4 3 0 0 = -1 / 4 ∧ W 5 4 2 1 = -1 / 2 ∧ W 6 4 1 2 = -1 / 2 ∧ W 0 3 0 0 = 1 := by
  obtain ⟨-, -, t4303, -, -, -, t4330, t5423, t5433, t5431, t6413, t6433, t6432, t0000, t4000,
    -, -⟩ := a5_tree_values hW hn
  obtain ⟨t4333, -, -, -, -, -, -, -, -, -⟩ := a5_corner_values hW hn
  have c15 : (√15 : ℂ) ≠ 0 := by simp
  have c3 : (√3 : ℂ) ≠ 0 := by simp
  have t4300 : W 4 3 0 0 = -1 / 4 := by
    have h := hW.sum_Y 4 3 0 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, map_ofNat, t4330, t4303, t4333] at h
    apply mul_right_cancel₀ c15
    linear_combination 4 * h
  have t5421 : W 5 4 2 1 = -1 / 2 := by
    have h := hW.sum_Y 5 4 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, map_ofNat, t5431, t5423, t5433] at h
    apply mul_right_cancel₀ c3
    linear_combination 2 * h
  have t6412 : W 6 4 1 2 = -1 / 2 := by
    have h := hW.sum_Y 6 4 1 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, map_ofNat, t6432, t6413, t6433] at h
    apply mul_right_cancel₀ c3
    linear_combination 2 * h
  have t0300 : W 0 3 0 0 = 1 := by
    have h := hW.sum_U 0 0 0 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [a5Square, Fin.sum_univ_five, hW.eq_zero, map_ofNat, t0000, t4000,
      t4300] at h
    linear_combination -h
  exact ⟨t4300, t5421, t6412, t0300⟩

/-- A biunitary family whose values on `a5Tree` are non-negative has the values `a5Values q`,
where `q` is one of the two numbers `(1 ± i √15) / 4`. -/
theorem a5_eq_values (hW : a5Square.IsBiunitary W) (hn : ∀ p ∈ a5Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (∀ p ∈ a5Values (W 5 1 3 3), W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2) ∧
      (W 5 1 3 3).re = 1 / 4 ∧ (W 5 1 3 3).im ^ 2 = 15 / 16 := by
  obtain ⟨t3133, t3233, t4303, t3333, t3433, t4433, t4330, t5423, t5433, t5431, t6413, t6433,
    t6432, t0000, t4000, t1411, t2422⟩ := a5_tree_values hW hn
  obtain ⟨t4333, t5333, t6333, t4133, t4233, t6133, t5233, t6233, hre, him⟩ :=
    a5_corner_values hW hn
  obtain ⟨t4300, t5421, t6412, t0300⟩ := a5_block_values hW hn
  refine ⟨?_, hre, him⟩
  simp [a5Values, t3133, t3233, t4303, t3333, t3433, t4433, t4330, t5423, t5433, t5431, t6413,
    t6433, t6432, t0000, t4000, t1411, t2422, t4333, t5333, t6333, t4133, t4233, t6133, t5233,
    t6233, t4300, t5421, t6412, t0300]

/-- The values after the exchange of the representations `3` and `3'` of `A₅`. -/
def a5Swap (W : Cells (Fin 7) (Fin 4) (Fin 4) (Fin 5)) : Cells (Fin 7) (Fin 4) (Fin 4) (Fin 5) :=
  fun x u z y => W x (Equiv.swap 1 2 u) z y

/-- The exchange of `3` and `3'` keeps biunitarity. -/
theorem isBiunitary_a5Swap (hW : a5Square.IsBiunitary W) : a5Square.IsBiunitary (a5Swap W) := by
  have hr : ∀ y u, a5Res y (Equiv.swap 1 2 u) = a5Res y u := by decide
  have hw : ∀ u, a5Square.wU (Equiv.swap 1 2 u) = a5Square.wU u := fun u => by
    fin_cases u <;> simp [a5Square, Equiv.swap_apply_def]
  have hc : ∀ x u z y, a5Square.IsCell x (Equiv.swap 1 2 u) z y → a5Square.IsCell x u z y :=
    fun x u z y h => by simpa [Square.IsCell, a5Square, hr] using h
  have hb : ∀ z u, a5Square.bottom z (Equiv.swap 1 2 u) = a5Square.bottom z u := hr
  have hright : ∀ y u, a5Square.right y (Equiv.swap 1 2 u) = a5Square.right y u := hr
  refine ⟨fun x u z y h => hW.eq_zero _ _ _ _ fun h' => h (hc x u z y h'),
    fun x u z z' h₁ h₂ h₃ h₄ => hW.sum_Y _ _ _ _ h₁ ((hb z u).trans h₂) h₃ ((hb z' u).trans h₄),
    fun x u y y' h₁ h₂ h₃ h₄ =>
      hW.sum_Z _ _ _ _ h₁ ((hright y u).trans h₂) h₃ ((hright y' u).trans h₄),
    fun z y x x' h₁ h₂ h₃ h₄ => ?_, fun z y u u' h₁ h₂ h₃ h₄ => ?_⟩
  · rw [← hW.sum_U z y x x' h₁ h₂ h₃ h₄, ← Equiv.sum_comp (Equiv.swap 1 2)
      (fun u => (a5Square.wU u : ℂ) * (W x u z y * conj (W x' u z y)))]
    exact Finset.sum_congr rfl fun u _ => by rw [hw]; rfl
  · simp only [a5Swap]
    rw [hW.sum_X z y _ _ ((hb z u).trans h₁) ((hright y u).trans h₂) ((hb z u').trans h₃)
      ((hright y u').trans h₄), hw]
    simp only [EmbeddingLike.apply_eq_iff_eq]

/-- A product of four values that no gauge changes. -/
private noncomputable def a5Invariant (W : Cells (Fin 7) (Fin 4) (Fin 4) (Fin 5)) : ℂ :=
  W 5 1 3 3 * conj (W 5 2 3 3) * (W 3 2 3 3 * conj (W 3 1 3 3))

/-- A gauge keeps the product. -/
private theorem a5Invariant_act (g : Edge (Fin 7) (Fin 4) (Fin 4) (Fin 5) → Circle) :
    a5Invariant (act g W) = a5Invariant W := by
  have h1 : ∀ e, (g e : ℂ) * conj (g e : ℂ) = 1 := fun e => by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  calc a5Invariant (act g W)
      = (g (.inl (.inl (5, 3))) : ℂ) * conj (g (.inl (.inl (5, 3))) : ℂ) *
          ((g (.inr (.inl (5, 3))) : ℂ) * conj (g (.inr (.inl (5, 3))) : ℂ)) *
          ((g (.inl (.inr (3, 1))) : ℂ) * conj (g (.inl (.inr (3, 1))) : ℂ)) *
          (((g (.inl (.inl (3, 3))) : ℂ) * conj (g (.inl (.inl (3, 3))) : ℂ)) *
          ((g (.inr (.inl (3, 3))) : ℂ) * conj (g (.inr (.inl (3, 3))) : ℂ)) *
          ((g (.inl (.inr (3, 2))) : ℂ) * conj (g (.inl (.inr (3, 2))) : ℂ)) *
          (((g (.inr (.inr (3, 1))) : ℂ) * conj (g (.inr (.inr (3, 1))) : ℂ)) *
          ((g (.inr (.inr (3, 2))) : ℂ) * conj (g (.inr (.inr (3, 2))) : ℂ)) *
          a5Invariant W)) := by
        simp only [a5Invariant, act, phase, Circle.coe_mul, map_mul]
        ring
    _ = a5Invariant W := by simp only [h1, one_mul]

/-- A gauge gives the values `a5Values q`, and the product above is then `q * q`. -/
private theorem a5_exists_normal (hW : a5Square.IsBiunitary W) :
    ∃ g q, (∀ p ∈ a5Values q, act g W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2) ∧
      q.re = 1 / 4 ∧ q.im ^ 2 = 15 / 16 ∧ a5Invariant W = q * q := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W a5Tree (by decide +kernel) (by decide +kernel)
  obtain ⟨hv, hre, him⟩ := a5_eq_values (hW.act g) fun p hp => by rw [hg p hp]; simp
  refine ⟨g, _, hv, hre, him, ?_⟩
  simp only [a5Values, List.forall_mem_cons] at hv
  obtain ⟨-, -, -, -, e3133, e3233, -, -, -, -, -, -, -, -, -, -, -, e5233, -⟩ := hv
  rw [← a5Invariant_act g, a5Invariant, e3133, e3233, e5233]
  simp

/-- Equal free numbers give values equal up to gauge. -/
private theorem a5_gaugeEq_of_eq {W' : Cells (Fin 7) (Fin 4) (Fin 4) (Fin 5)}
    (hW : a5Square.IsBiunitary W) (hW' : a5Square.IsBiunitary W')
    {g g' : Edge (Fin 7) (Fin 4) (Fin 4) (Fin 5) → Circle} {q : ℂ}
    (hg : ∀ p ∈ a5Values q, act g W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2)
    (hg' : ∀ p ∈ a5Values q, act g' W' p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2) :
    GaugeEq W W' := by
  have hl : (a5Values q).map Prod.fst = (a5Values 0).map Prod.fst := rfl
  have h : act g W = act g' W' := (hW.act g).ext_mem (hW'.act g') ((a5Values q).map Prod.fst)
    (by rw [hl]; decide +kernel)
    (List.forall_mem_map.2 fun p hp => (hg p hp).trans (hg' p hp).symm)
  exact GaugeEq.trans ⟨g, h⟩ (GaugeEq.symm ⟨g', rfl⟩)

/-- **The cells of `A₄ < A₅` up to gauge.** Two biunitary families differ by a gauge, followed or
not by the exchange of `3` and `3'`. -/
theorem a5_gaugeEq_or {W W' : Cells (Fin 7) (Fin 4) (Fin 4) (Fin 5)}
    (hW : a5Square.IsBiunitary W) (hW' : a5Square.IsBiunitary W') :
    GaugeEq W W' ∨ GaugeEq W (a5Swap W') := by
  obtain ⟨g, q, hg, hre, him, hq⟩ := a5_exists_normal hW
  obtain ⟨g', q', hg', hre', him', hq'⟩ := a5_exists_normal hW'
  have hi : (q.im - q'.im) * (q.im + q'.im) = 0 := by linear_combination him - him'
  rcases mul_eq_zero.1 hi with h | h
  · have : q = q' := Complex.ext (hre.trans hre'.symm) (by linarith)
    exact .inl (a5_gaugeEq_of_eq hW hW' hg (this ▸ hg'))
  · obtain ⟨g'', q'', hg'', hre'', him'', hq''⟩ := a5_exists_normal (isBiunitary_a5Swap hW')
    have hc : a5Invariant (a5Swap W') = conj (a5Invariant W') := by
      simp [a5Invariant, a5Swap]
      ring
    rw [hq', hq''] at hc
    have hc' := congrArg Complex.im hc
    simp [hre', hre''] at hc'
    have : q = q'' := Complex.ext (hre.trans hre''.symm) (by linarith)
    exact .inr (a5_gaugeEq_of_eq hW (isBiunitary_a5Swap hW') hg (this ▸ hg''))

end SmallIndexSubfactors
