import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.ShapeMatching
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SuTwoFiveSquare

/-!
# The pair of graphs of `su(3)` at level four determines the lattice

Both graphs of the pair of index `d ^ 2`, `d = 1 + 2 cos (2 π / 7)`, are a chain up to depth two
with two vertices at depth three, three at depth four and two at depth five; duality exchanges the
two even vertices of weight `d` at depth four. A gauge makes twenty-one values positive, and the
unitarity relations give the other thirteen: the two triangles of the block at depth two are
degenerate. So the square is rigid and no further equation is needed.

## Main results

* `SmallIndexSubfactors.suThreeFourGraded`: the square.
* `SmallIndexSubfactors.suThreeFour_gaugeEq`: its biunitary values are unique up to gauge.
* `SmallIndexSubfactors.suThreeFourGraded_isomorphic`: the uniqueness.
-/

open LambdaLattice
open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

/-- The weight of the vertex of depth two. -/
abbrev suThreeFourG : ℝ := suTwoFiveD ^ 2 - 1

/-- The edges of the graph. -/
def suThreeFourTop : Fin 5 → Fin 5 → Bool := fun x y =>
  (![[0], [0, 1, 2], [1, 3], [2, 3], [2, 4]] x : List (Fin 5)).contains y

/-- The edges out of the dual vertex: the two even vertices of weight `d` are exchanged. -/
def suThreeFourLeft : Fin 5 → Fin 5 → Bool := fun x z =>
  (![[0], [0, 1, 2], [2, 4], [2, 3], [1, 3]] x : List (Fin 5)).contains z

/-- The square with depths and bases. -/
abbrev suThreeFourGraded : GradedSquare (Fin 5) (Fin 5) (Fin 5) (Fin 5) where
  top := suThreeFourTop
  left := suThreeFourLeft
  right y u := suThreeFourLeft u y
  bottom z u := suThreeFourTop u z
  wX := ![1, suThreeFourG, suTwoFiveD, suTwoFiveD * (suTwoFiveD - 1), suTwoFiveD]
  wY := ![suTwoFiveD, suTwoFiveD * (suTwoFiveD - 1), suThreeFourG, suTwoFiveD, 1]
  wZ := ![suTwoFiveD, suTwoFiveD * (suTwoFiveD - 1), suThreeFourG, suTwoFiveD, 1]
  wU := ![1, suThreeFourG, suTwoFiveD, suTwoFiveD * (suTwoFiveD - 1), suTwoFiveD]
  dX := ![0, 2, 4, 4, 4]
  dY := ![1, 3, 3, 5, 5]
  dZ := ![1, 3, 3, 5, 5]
  dU := ![0, 2, 4, 4, 4]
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
    obtain ⟨hd, -⟩ := suTwoFiveD_bounds
    have := le_abs_self suTwoFiveD
    fin_cases x <;> simp <;> nlinarith
  wY_pos y := by
    obtain ⟨hd, -⟩ := suTwoFiveD_bounds
    have := le_abs_self suTwoFiveD
    fin_cases y <;> simp <;> nlinarith
  wZ_pos z := by
    obtain ⟨hd, -⟩ := suTwoFiveD_bounds
    have := le_abs_self suTwoFiveD
    fin_cases z <;> simp <;> nlinarith
  wU_pos u := by
    obtain ⟨hd, -⟩ := suTwoFiveD_bounds
    have := le_abs_self suTwoFiveD
    fin_cases u <;> simp <;> nlinarith

/-- Twenty-one cells, each with an edge that is on none of the later ones. -/
def suThreeFourTree :
    List ((Fin 5 × Fin 5 × Fin 5 × Fin 5) × Edge (Fin 5) (Fin 5) (Fin 5) (Fin 5)) :=
  [((2, 3, 2, 3), .inr (.inr (3, 3))), ((1, 3, 2, 2), .inl (.inr (2, 3))),
    ((3, 2, 3, 2), .inr (.inl (3, 3))), ((3, 1, 2, 2), .inl (.inl (3, 2))),
    ((3, 4, 2, 3), .inl (.inl (3, 3))), ((4, 3, 3, 2), .inl (.inr (3, 3))),
    ((2, 4, 2, 3), .inl (.inl (2, 3))), ((1, 4, 2, 1), .inl (.inr (2, 4))),
    ((2, 1, 2, 1), .inr (.inl (2, 2))), ((1, 1, 0, 1), .inl (.inl (1, 1))),
    ((1, 1, 2, 0), .inl (.inr (2, 1))), ((2, 4, 4, 1), .inl (.inl (2, 1))),
    ((4, 2, 3, 2), .inl (.inr (3, 2))), ((1, 2, 1, 2), .inr (.inr (2, 2))),
    ((4, 1, 1, 2), .inl (.inl (4, 2))), ((1, 1, 0, 2), .inl (.inl (1, 2))),
    ((0, 1, 0, 0), .inl (.inr (0, 1))), ((0, 0, 0, 0), .inl (.inl (0, 0))),
    ((1, 0, 0, 0), .inl (.inr (0, 0))), ((1, 1, 1, 0), .inl (.inl (1, 0))),
    ((4, 2, 1, 4), .inl (.inl (4, 4)))]

/-- The cells of the square. -/
def suThreeFourCells : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  suThreeFourTree.map Prod.fst ++
    [(1, 1, 0, 0), (1, 1, 1, 1), (1, 1, 1, 2), (1, 1, 2, 1), (1, 1, 2, 2), (4, 2, 1, 2),
      (2, 4, 2, 1), (3, 3, 2, 2), (3, 3, 2, 3), (3, 3, 3, 2), (3, 3, 3, 3), (2, 4, 4, 3),
      (4, 2, 3, 4)]

/-- The absolute value off the diagonal between the vertices of weight `d` and `d (d - 1)`. -/
def suThreeFourA : ℝ := suTwoFiveD * √(suTwoFiveD - 1) / suThreeFourG

/-- The absolute value off the diagonal between the vertices of weight `d` and `d ^ 2 - 1`. -/
def suThreeFourB : ℝ :=
  suTwoFiveE * √suTwoFiveD * √(suTwoFiveD - 1) / suThreeFourG

/-- The absolute value off the diagonal in the blocks of size two. -/
def suThreeFourC : ℝ := √((suTwoFiveD - 1) / suTwoFiveD)

/-- The three absolute values are positive. -/
private theorem suThreeFour_pos : 0 < suThreeFourA ∧ 0 < suThreeFourB ∧ 0 < suThreeFourC := by
  obtain ⟨hd, -⟩ := suTwoFiveD_bounds
  have he := lt_suTwoFiveE
  have hg : 0 < suThreeFourG := by simp only [suThreeFourG]; nlinarith
  have h1 : 0 < suTwoFiveD - 1 := by linarith
  have h0 : 0 < suTwoFiveD := by linarith
  have h2 : 0 < suTwoFiveE := by linarith
  exact ⟨by unfold suThreeFourA; positivity, by unfold suThreeFourB; positivity,
    by unfold suThreeFourC; positivity⟩

/-- The squares of the three absolute values. -/
private theorem suThreeFour_sq :
    suThreeFourA ^ 2 = suTwoFiveD ^ 2 * (suTwoFiveD - 1) / suThreeFourG ^ 2 ∧
    suThreeFourB ^ 2 = suTwoFiveD / suThreeFourG ∧
    suThreeFourC ^ 2 = (suTwoFiveD - 1) / suTwoFiveD := by
  obtain ⟨hd, -⟩ := suTwoFiveD_bounds
  have hc := suTwoFiveD_cubic
  have hg : suThreeFourG ≠ 0 := (by nlinarith : (0 : ℝ) < suTwoFiveD ^ 2 - 1).ne'
  refine ⟨?_, ?_, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))⟩
  · rw [suThreeFourA, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  · rw [suThreeFourB, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith)]
    simp only [suTwoFiveE, suThreeFourG] at hg ⊢
    field_simp
    linear_combination (suTwoFiveD * (suTwoFiveD - 1)) * hc

variable {W W' : Cells (Fin 5) (Fin 5) (Fin 5) (Fin 5)}

/-- The values on the tree. -/
private theorem suThreeFour_tree_values (hW : suThreeFourGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ suThreeFourTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (W 2 3 2 3 = 1 ∧ W 1 3 2 2 = 1 ∧ W 3 2 3 2 = 1 ∧ W 3 1 2 2 = 1 ∧ W 3 4 2 3 = 1 ∧
      W 4 3 3 2 = 1 ∧ W 1 4 2 1 = 1 ∧ W 2 1 2 1 = 1 ∧ W 1 2 1 2 = 1 ∧ W 4 1 1 2 = 1 ∧
      W 0 1 0 0 = 1 ∧ W 0 0 0 0 = 1 ∧ W 1 0 0 0 = 1) ∧
    W 2 4 2 3 = suThreeFourC ∧ W 4 2 3 2 = suThreeFourC ∧ W 2 4 4 1 = suThreeFourC ∧
    W 4 2 1 4 = suThreeFourC ∧ W 1 1 0 1 = suThreeFourA ∧ W 1 1 1 0 = suThreeFourA ∧
    W 1 1 0 2 = suThreeFourB ∧ W 1 1 2 0 = suThreeFourB := by
  obtain ⟨hA, hB, hC⟩ := suThreeFour_pos
  obtain ⟨hA2, hB2, hC2⟩ := suThreeFour_sq
  obtain ⟨hd, -⟩ := suTwoFiveD_bounds
  have hg : suThreeFourG ≠ 0 := (by nlinarith : (0 : ℝ) < suTwoFiveD ^ 2 - 1).ne'
  have hd0 : suTwoFiveD ≠ 0 := by linarith
  have n1 : ∀ {x u z y}, suThreeFourGraded.left x z = true → suThreeFourGraded.bottom z u = true →
      (∀ y', suThreeFourGraded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a2323 : ‖W 2 3 2 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1322 : ‖W 1 3 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3232 : ‖W 3 2 3 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3122 : ‖W 3 1 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3423 : ‖W 3 4 2 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4332 : ‖W 4 3 3 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1421 : ‖W 1 4 2 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2121 : ‖W 2 1 2 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1212 : ‖W 1 2 1 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4112 : ‖W 4 1 1 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0100 : ‖W 0 1 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1000 : ‖W 1 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2423 : ‖W 2 4 2 3‖ = suThreeFourC := by
    have h := hW.sum_norm_sq_U 2 3 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, a2323] at h
    refine norm_eq_of_sq_eq hC.le ?_
    rw [hC2]
    field_simp at h ⊢
    linear_combination h
  have a4232 : ‖W 4 2 3 2‖ = suThreeFourC := by
    have h := hW.sum_norm_sq_U 3 2 4 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, a4332] at h
    refine norm_eq_of_sq_eq hC.le ?_
    rw [hC2]
    field_simp at h ⊢
    linear_combination h
  have a2441 : ‖W 2 4 4 1‖ = suThreeFourC := by
    have h := hW.sum_norm_sq_U 4 1 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hC.le ?_
    rw [hC2]
    field_simp at h ⊢
    linear_combination h
  have a4214 : ‖W 4 2 1 4‖ = suThreeFourC := by
    have h := hW.sum_norm_sq_U 1 4 4 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hC.le ?_
    rw [hC2]
    field_simp at h ⊢
    linear_combination h
  have a1101 : ‖W 1 1 0 1‖ = suThreeFourA := by
    have h := hW.sum_norm_sq_U 0 1 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hA.le ?_
    rw [hA2]
    field_simp at h ⊢
    linear_combination h
  have a1110 : ‖W 1 1 1 0‖ = suThreeFourA := by
    have h := hW.sum_norm_sq_U 1 0 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hA.le ?_
    rw [hA2]
    field_simp at h ⊢
    linear_combination h
  have a1102 : ‖W 1 1 0 2‖ = suThreeFourB := by
    have h := hW.sum_norm_sq_U 0 2 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hB.le ?_
    rw [hB2]
    field_simp at h ⊢
    linear_combination h
  have a1120 : ‖W 1 1 2 0‖ = suThreeFourB := by
    have h := hW.sum_norm_sq_U 2 0 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hB.le ?_
    rw [hB2]
    field_simp at h ⊢
    linear_combination h
  simp only [suThreeFourTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, a2323, a1322, a3232, a3122, a3423, a4332, a1421, a2121, a1212, a4112,
    a0100, a0000, a1000, a2423, a4232, a2441, a4214, a1101, a1110, a1102, a1120,
    Complex.ofReal_one] at hn
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
    t20, t21⟩ := hn
  exact ⟨⟨t1, t2, t3, t4, t5, t6, t8, t9, t14, t15, t17, t18, t19⟩, t7, t13, t12, t21, t10, t20,
    t16, t11⟩

/-- A number with a given real conjugate is that real number. -/
private theorem eq_of_conj_eq {w : ℂ} {r : ℝ} (h : conj w = (r : ℂ)) : w = (r : ℂ) := by
  rw [← Complex.conj_conj w, h, Complex.conj_ofReal]

/-- The identities that make the two triangles of the block at depth two degenerate. -/
private theorem block_identities {d g A B p q : ℝ} (hc : d ^ 3 - 2 * d ^ 2 - d + 1 = 0)
    (hg : g = d ^ 2 - 1) (hg0 : g ≠ 0) (hp : p ^ 2 = d) (hq : q ^ 2 = d - 1)
    (hA : A = d * q / g) (hB : B = (d ^ 2 - d - 1) * p * q / g) :
    1 - A ^ 2 - (d * (d - 1) / g) ^ 2 = d / g ^ 2 ∧
    -1 / g * A + B * (-p / g) = -(A * (d * (d - 1) / g)) ∧
    -1 / g * B + A * (-p / g) = -(p * q / g) ∧
    (p * q / g) ^ 2 = B ^ 2 * (1 - B ^ 2 - d / g ^ 2) := by
  subst hA hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    rw [hq, hg]
    linear_combination hc
  · field_simp
    linear_combination (-(d ^ 2 - d - 1) * q) * hp
  · field_simp
    rw [hg]
    ring
  · have hB2 : ((d ^ 2 - d - 1) * p * q / g) ^ 2 = d / g := by
      field_simp
      rw [hp, hq, hg]
      linear_combination (d * (d - 1)) * hc * d
    rw [hB2]
    field_simp
    rw [hp, hq, hg]
    linear_combination -d ^ 2 * hc

/-- The block at depth two: the two triangles are degenerate. -/
private theorem suThreeFour_block (hW : suThreeFourGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ suThreeFourTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 1 1 0 0 = ((-1 / suThreeFourG : ℝ) : ℂ) ∧
    (suThreeFourA : ℂ) * conj (W 1 1 1 1) =
      ((suThreeFourA * (suTwoFiveD * (suTwoFiveD - 1) / suThreeFourG) : ℝ) : ℂ) ∧
    W 1 1 1 2 = ((-√suTwoFiveD / suThreeFourG : ℝ) : ℂ) ∧
    W 1 1 2 1 = ((-√suTwoFiveD / suThreeFourG : ℝ) : ℂ) ∧
    (suThreeFourB : ℂ) * conj (W 1 1 2 2) =
      ((√suTwoFiveD * √(suTwoFiveD - 1) / suThreeFourG : ℝ) : ℂ) := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, t01, t00, t10⟩, -, -, -, -, b01, b10, b02, b20⟩ :=
    suThreeFour_tree_values hW hn
  obtain ⟨hd, -⟩ := suTwoFiveD_bounds
  obtain ⟨hA, hB, -⟩ := suThreeFour_pos
  have hg : (0 : ℝ) < suTwoFiveD ^ 2 - 1 := by nlinarith
  have hgC : (suTwoFiveD : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hg.ne'
  have hrd : √suTwoFiveD ^ 2 = suTwoFiveD := Real.sq_sqrt (by linarith)
  obtain ⟨i12, s1, s2, hsq⟩ := block_identities (g := suThreeFourG) suTwoFiveD_cubic rfl hg.ne'
    hrd (Real.sq_sqrt (by linarith : 0 ≤ suTwoFiveD - 1)) (A := suThreeFourA) rfl
    (B := suThreeFourB) rfl
  have v0 : W 1 1 0 0 = ((-1 / suThreeFourG : ℝ) : ℂ) := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, t01, t00, t10] at h
    push_cast [suThreeFourG]
    field_simp
    linear_combination h
  have r11 : ‖W 1 1 1 1‖ ^ 2 = (suTwoFiveD * (suTwoFiveD - 1) / suThreeFourG) ^ 2 := by
    have h := hW.sum_norm_sq_U 1 1 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
    field_simp at h ⊢
    linear_combination h
  have r12 : ‖W 1 1 1 2‖ ^ 2 = suTwoFiveD / suThreeFourG ^ 2 := by
    have h := hW.sum_norm_sq_Y 1 1 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, b10, r11] at h
    linarith
  have r21 : ‖W 1 1 2 1‖ ^ 2 = suTwoFiveD / suThreeFourG ^ 2 := by
    have h := hW.sum_norm_sq_Z 1 1 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, b01, r11] at h
    linarith
  have r22 : ‖W 1 1 2 2‖ ^ 2 =
      1 - suThreeFourB ^ 2 - suTwoFiveD / suThreeFourG ^ 2 := by
    have h := hW.sum_norm_sq_Z 1 1 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, b02, r12] at h
    linarith
  have nr : ∀ {w : ℂ} {c : ℝ}, ‖w‖ ^ 2 = c → ‖conj w‖ = √c := fun {w c} h => by
    rw [RCLike.norm_conj, ← h, Real.sqrt_sq (norm_nonneg w)]
  have ht : (-√suTwoFiveD / suThreeFourG) ^ 2 = √(suTwoFiveD / suThreeFourG ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (r12 ▸ sq_nonneg _), div_pow, neg_sq, hrd]
  have h1 := hW.sum_Y 1 1 0 1 (by decide) (by decide) (by decide) (by decide)
  simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, v0, b10, b01, b02] at h1
  obtain ⟨e12, e11⟩ := eq_of_degenerate (A := suThreeFourA) (B := suThreeFourB)
    (C := -1 / suThreeFourG * suThreeFourA) (by push_cast; linear_combination h1) (nr r11)
    (nr r12) ht (by rw [s1, neg_sq, mul_pow, mul_pow, Real.sq_sqrt (sq_nonneg _)]) hB.ne'
    (mul_ne_zero (div_ne_zero (by norm_num) hg.ne') hA.ne')
  have h2 := hW.sum_Y 1 1 0 2 (by decide) (by decide) (by decide) (by decide)
  simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, v0, b20, b01, b02] at h2
  obtain ⟨e21, e22⟩ := eq_of_degenerate (A := suThreeFourB) (B := suThreeFourA)
    (C := -1 / suThreeFourG * suThreeFourB) (by push_cast; linear_combination h2) (nr r22)
    (nr r21) ht (by rw [s2, neg_sq, mul_pow, hsq, Real.sq_sqrt (r22 ▸ sq_nonneg _)]) hA.ne'
    (mul_ne_zero (div_ne_zero (by norm_num) hg.ne') hB.ne')
  exact ⟨v0, by simpa [s1] using e11, eq_of_conj_eq e12, eq_of_conj_eq e21,
    by simpa [s2] using e22⟩

/-- Two normal forms agree on all cells. -/
private theorem suThreeFour_normal_eq (hW : suThreeFourGraded.toSquare.IsBiunitary W)
    (hW' : suThreeFourGraded.toSquare.IsBiunitary W')
    (hn : ∀ p ∈ suThreeFourTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    (hn' : ∀ p ∈ suThreeFourTree,
      W' p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W' p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W = W' := by
  obtain ⟨⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13⟩, c1, c2, c3, c4, b01, b10,
    b02, b20⟩ := suThreeFour_tree_values hW hn
  obtain ⟨⟨u1', u2', u3', u4', u5', u6', u7', u8', u9', u10', u11', u12', u13'⟩, c1', c2', c3',
    c4', b01', b10', b02', b20'⟩ := suThreeFour_tree_values hW' hn'
  obtain ⟨v0, v11, v12, v21, v22⟩ := suThreeFour_block hW hn
  obtain ⟨v0', v11', v12', v21', v22'⟩ := suThreeFour_block hW' hn'
  obtain ⟨hA, hB, hC⟩ := suThreeFour_pos
  obtain ⟨hd, -⟩ := suTwoFiveD_bounds
  have hd0 : (suTwoFiveD : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hq0 : (suTwoFiveD : ℂ) * ((suTwoFiveD : ℂ) - 1) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.ofReal_ne_zero]
    nlinarith
  have hC0 : (suThreeFourC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.ne'
  have inj := (starRingEnd ℂ).injective
  have w11 : W 1 1 1 1 = W' 1 1 1 1 :=
    inj (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hA.ne') (v11.trans v11'.symm))
  have w22 : W 1 1 2 2 = W' 1 1 2 2 :=
    inj (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hB.ne') (v22.trans v22'.symm))
  have w4212 : W 4 2 1 2 = W' 4 2 1 2 := by
    have h := hW.sum_U 1 2 1 4 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_U 1 2 1 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, v12, u9, u10] at h
    simp (disch := decide) [Fin.sum_univ_five, hW'.eq_zero, v12', u9', u10'] at h'
    exact inj (mul_left_cancel₀ hd0 (by linear_combination h - h'))
  have w2421 : W 2 4 2 1 = W' 2 4 2 1 := by
    have h := hW.sum_U 2 1 1 2 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_U 2 1 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, v21, u7, u8] at h
    simp (disch := decide) [Fin.sum_univ_five, hW'.eq_zero, v21', u7', u8'] at h'
    exact inj (mul_left_cancel₀ hd0 (by linear_combination h - h'))
  have w3322 : W 3 3 2 2 = W' 3 3 2 2 := by
    have h := hW.sum_U 2 2 1 3 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_U 2 2 1 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, w22, u2, u4] at h
    simp (disch := decide) [Fin.sum_univ_five, hW'.eq_zero, u2', u4'] at h'
    exact inj (mul_left_cancel₀ hq0 (by linear_combination h - h'))
  have key : ∀ {V : Cells (Fin 5) (Fin 5) (Fin 5) (Fin 5)},
      suThreeFourGraded.toSquare.IsBiunitary V → V 2 3 2 3 = 1 → V 3 4 2 3 = 1 →
      V 2 4 2 3 = suThreeFourC →
      (suTwoFiveD : ℂ) * ((suTwoFiveD : ℂ) - 1) * conj (V 3 3 2 3) =
        -((suTwoFiveD : ℂ) * suThreeFourC) := by
    intro V hV e1 e2 e3
    have h := hV.sum_U 2 3 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hV.eq_zero, e1, e2, e3] at h
    linear_combination h
  have k := key hW u1 u5 c1
  have k' := key hW' u1' u5' c1'
  have w3323 : W 3 3 2 3 = W' 3 3 2 3 := inj (mul_left_cancel₀ hq0 (k.trans k'.symm))
  have w3332 : W 3 3 3 2 = W' 3 3 3 2 := by
    have h := hW.sum_U 3 2 4 3 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_U 3 2 4 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, c2, u3, u6] at h
    simp (disch := decide) [Fin.sum_univ_five, hW'.eq_zero, c2', u3', u6'] at h'
    exact inj (mul_left_cancel₀ hq0 (by linear_combination h - h'))
  have hne : W' 3 3 2 3 ≠ 0 := fun h0 => by
    rw [h0, map_zero, mul_zero] at k'
    exact neg_ne_zero.2 (mul_ne_zero hd0 hC0) k'.symm
  have w3333 : W 3 3 3 3 = W' 3 3 3 3 := by
    have h := hW.sum_Y 3 3 2 3 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_Y 3 3 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, w3322, w3332, w3323] at h
    simp (disch := decide) [Fin.sum_univ_five, hW'.eq_zero] at h'
    exact inj (mul_left_cancel₀ hne (by linear_combination h - h'))
  have w2443 : W 2 4 4 3 = W' 2 4 4 3 := by
    have h := hW.sum_Y 2 4 2 4 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_Y 2 4 2 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, w2421, c1, c3] at h
    simp (disch := decide) [Fin.sum_univ_five, hW'.eq_zero, c1', c3'] at h'
    exact inj (mul_left_cancel₀ hC0 (by linear_combination h - h'))
  have w4234 : W 4 2 3 4 = W' 4 2 3 4 := by
    have h := hW.sum_Y 4 2 1 3 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_Y 4 2 1 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero, w4212, c2, c4] at h
    simp (disch := decide) [Fin.sum_univ_five, hW'.eq_zero, c2', c4'] at h'
    exact inj (mul_left_cancel₀ hC0 (by linear_combination h - h'))
  refine hW.ext_mem hW' suThreeFourCells (by decide +kernel) ?_
  simp only [suThreeFourCells, suThreeFourTree, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨u1.trans u1'.symm, u2.trans u2'.symm, u3.trans u3'.symm, u4.trans u4'.symm,
    u5.trans u5'.symm, u6.trans u6'.symm, c1.trans c1'.symm, u7.trans u7'.symm,
    u8.trans u8'.symm, b01.trans b01'.symm, b20.trans b20'.symm, c3.trans c3'.symm,
    c2.trans c2'.symm, u9.trans u9'.symm, u10.trans u10'.symm, b02.trans b02'.symm,
    u11.trans u11'.symm, u12.trans u12'.symm, u13.trans u13'.symm, b10.trans b10'.symm,
    c4.trans c4'.symm, v0.trans v0'.symm, w11, v12.trans v12'.symm, v21.trans v21'.symm, w22,
    w4212, w2421, w3322, w3323, w3332, w3333, w2443, w4234⟩

/-- **The biunitary values of the square are unique up to gauge.** -/
theorem suThreeFour_gaugeEq (hW : suThreeFourGraded.toSquare.IsBiunitary W)
    (hW' : suThreeFourGraded.toSquare.IsBiunitary W') : GaugeEq W W' := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W suThreeFourTree (by decide +kernel) (by decide +kernel)
  obtain ⟨g', hg'⟩ := exists_act_eq_norm W' suThreeFourTree (by decide +kernel) (by decide +kernel)
  have h := suThreeFour_normal_eq (hW.act g) (hW'.act g') (fun p hp => by rw [hg p hp]; simp)
    (fun p hp => by rw [hg' p hp]; simp)
  exact GaugeEq.trans ⟨g, rfl⟩ (h ▸ GaugeEq.symm ⟨g', rfl⟩)

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- A lattice matched with the square has the modulus `suTwoFiveD`. -/
theorem suThreeFour_modulus_eq {p : suThreeFourGraded.topShape.V → 𝔄}
    (h : IsRowShape L 0 suThreeFourGraded.topShape p) : L.modulus = suTwoFiveD := by
  have h' := h.sum_weight (Sum.inl 0)
  rw [Fintype.sum_sum_type] at h'
  simpa [GradedSquare.crossRel, suThreeFourTop, Fin.sum_univ_five] using h'.symm

/-- **Uniqueness for the pair of graphs of `su(3)` at level four.** Two λ-lattices whose graphs
are matched with the square are isomorphic. -/
theorem suThreeFourGraded_isomorphic {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅]
    [StarModule ℂ 𝔅] {L' : LambdaLattice 𝔅}
    {f : suThreeFourGraded.topShape.V ≃ L.PrincipalVertex}
    {g : suThreeFourGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : suThreeFourGraded.topShape.V ≃ L'.PrincipalVertex}
    {g' : suThreeFourGraded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L suThreeFourGraded.topShape suThreeFourGraded.bottomShape
      suThreeFourGraded.sideShape f g)
    (h' : IsShapeMatching L' suThreeFourGraded.topShape suThreeFourGraded.bottomShape
      suThreeFourGraded.sideShape f' g') : L.Isomorphic L' := by
  have hm := suThreeFour_modulus_eq (isRowShape_zero f h.depth_left h.adj_left h.wt_left)
  have hm' := suThreeFour_modulus_eq (isRowShape_zero f' h'.depth_left h'.adj_left h'.wt_left)
  obtain ⟨F, E, -, -, ⟨V⟩⟩ := h.exists_frames
  obtain ⟨F', E', -, -, ⟨V'⟩⟩ := h'.exists_frames
  exact suThreeFourGraded.isomorphic_of_gaugeEq (hm.trans hm'.symm) (by decide) V V'
    (GradedSquare.Symmetry.refl suThreeFourGraded)
    (suThreeFour_gaugeEq (suThreeFourGraded.isBiunitary_values V)
      (suThreeFourGraded.isBiunitary_values V'))

end SmallIndexSubfactors

end
