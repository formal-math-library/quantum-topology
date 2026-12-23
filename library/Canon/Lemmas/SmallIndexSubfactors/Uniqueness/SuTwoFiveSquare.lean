import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Rigidity
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSymmetry
import Mathlib.Topology.Order.IntermediateValue

/-!
# The square of the even part of `su(2)` at level five

Both rows and both vertical graphs of the square are one graph with three even and three odd
vertices, of weights `1, d, e` and `d, 1, e`, where `d ^ 3 - 2 d ^ 2 - d + 1 = 0` and
`e = d ^ 2 - d - 1`. Its biunitary values form a one-parameter family up to gauge. The overlaps of
the two branches at depth two are built from the cells at the vertex of depth one; one bilinear
equation in them makes these cells real and singles out one value, and then the family is rigid.

## Main results

* `SmallIndexSubfactors.suTwoFiveGraded`: the square.
* `SmallIndexSubfactors.suTwoFiveTurn`: the equation, invariant under gauge by
  `SmallIndexSubfactors.suTwoFiveTurn_act`.
* `SmallIndexSubfactors.suTwoFive_gaugeEq`: two solutions are gauge equivalent.
-/

open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

/-- The cubic of the modulus has a root between `2.246` and `2.248`. -/
theorem exists_suTwoFiveD :
    ∃ d : ℝ, 2246 / 1000 < d ∧ d < 2248 / 1000 ∧ d ^ 3 - 2 * d ^ 2 - d + 1 = 0 := by
  have h := intermediate_value_Ioo (f := fun d : ℝ => d ^ 3 - 2 * d ^ 2 - d + 1)
    (by norm_num : (2246 / 1000 : ℝ) ≤ 2248 / 1000) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Ioo _ _ by norm_num)
  obtain ⟨d, ⟨h₁, h₂⟩, h₃⟩ := h
  exact ⟨d, h₁, h₂, h₃⟩

/-- The modulus `1 + 2 cos (2 π / 7)`, as the root of its cubic above two. -/
def suTwoFiveD : ℝ := Classical.choose exists_suTwoFiveD

/-- Bounds on the modulus. -/
theorem suTwoFiveD_bounds : 2246 / 1000 < suTwoFiveD ∧ suTwoFiveD < 2248 / 1000 :=
  ⟨(Classical.choose_spec exists_suTwoFiveD).1, (Classical.choose_spec exists_suTwoFiveD).2.1⟩

/-- The cubic of the modulus. -/
theorem suTwoFiveD_cubic : suTwoFiveD ^ 3 - 2 * suTwoFiveD ^ 2 - suTwoFiveD + 1 = 0 :=
  (Classical.choose_spec exists_suTwoFiveD).2.2

/-- The modulus is the only root of the cubic above two. -/
theorem eq_suTwoFiveD {x : ℝ} (h2 : 2 ≤ x) (hx : x ^ 3 - 2 * x ^ 2 - x + 1 = 0) :
    x = suTwoFiveD := by
  obtain ⟨h₁, -⟩ := suTwoFiveD_bounds
  have : (x - suTwoFiveD) * (x ^ 2 + x * suTwoFiveD + suTwoFiveD ^ 2 -
      2 * (x + suTwoFiveD) - 1) = 0 := by
    linear_combination hx - suTwoFiveD_cubic
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · nlinarith

/-- The weight of the second branch. -/
abbrev suTwoFiveE : ℝ := suTwoFiveD ^ 2 - suTwoFiveD - 1

/-- The weight of the second branch is more than `1.79`. -/
theorem lt_suTwoFiveE : 179 / 100 < suTwoFiveE := by
  obtain ⟨h₁, h₂⟩ := suTwoFiveD_bounds
  simp only [suTwoFiveE]
  nlinarith

/-- The edges of the graph. -/
def suTwoFiveAdj : Fin 3 → Fin 3 → Bool := fun x y =>
  (![[0], [0, 1, 2], [0, 2]] x : List (Fin 3)).contains y

/-- The square with depths and bases. -/
abbrev suTwoFiveGraded : GradedSquare (Fin 3) (Fin 3) (Fin 3) (Fin 3) where
  top := suTwoFiveAdj
  left := suTwoFiveAdj
  right y u := suTwoFiveAdj u y
  bottom z u := suTwoFiveAdj u z
  wX := ![1, suTwoFiveD, suTwoFiveE]
  wY := ![suTwoFiveD, 1, suTwoFiveE]
  wZ := ![suTwoFiveD, 1, suTwoFiveE]
  wU := ![1, suTwoFiveD, suTwoFiveE]
  dX := ![0, 2, 2]
  dY := ![1, 3, 3]
  dZ := ![1, 3, 3]
  dU := ![0, 2, 2]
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
    have := lt_suTwoFiveE
    have := suTwoFiveD_bounds
    fin_cases x <;> simp <;> linarith
  wY_pos y := by
    have := lt_suTwoFiveE
    have := suTwoFiveD_bounds
    fin_cases y <;> simp <;> linarith
  wZ_pos z := by
    have := lt_suTwoFiveE
    have := suTwoFiveD_bounds
    fin_cases z <;> simp <;> linarith
  wU_pos u := by
    have := lt_suTwoFiveE
    have := suTwoFiveD_bounds
    fin_cases u <;> simp <;> linarith

/-- The trace, times `d ^ 5`, of the product of the branches `i`, `j` of the row `1` and `x`, `x'`
of the row `0` in the order `i, x, j, x'`, in terms of the cells. -/
def suTwoFiveOverlap (W : Cells (Fin 3) (Fin 3) (Fin 3) (Fin 3)) (i x j x' : Fin 3) : ℂ :=
  ((suTwoFiveGraded.wU i * suTwoFiveGraded.wX x * suTwoFiveGraded.wU j * suTwoFiveGraded.wX x' :
      ℝ) : ℂ) *
    ∑ y, ((suTwoFiveGraded.wY y)⁻¹ : ℂ) *
      (W x i 0 y * conj (W x j 0 y) * (W x' j 0 y * conj (W x' i 0 y)))

/-- The expectation of `x` between the clicks of the two branches, paired with `x'`. -/
def suTwoFiveTurn (W : Cells (Fin 3) (Fin 3) (Fin 3) (Fin 3)) (x x' : Fin 3) : ℂ :=
  ∑ i, ∑ j, conj (suTwoFiveOverlap W i 0 0 1 / (suTwoFiveGraded.wU i : ℂ)) *
    (suTwoFiveOverlap W j 0 0 2 / (suTwoFiveGraded.wU j : ℂ)) * suTwoFiveOverlap W i x j x'

variable {W W' : Cells (Fin 3) (Fin 3) (Fin 3) (Fin 3)}

/-- The overlaps are invariant under gauge. -/
theorem suTwoFiveOverlap_act (g : Edge (Fin 3) (Fin 3) (Fin 3) (Fin 3) → Circle)
    (W : Cells (Fin 3) (Fin 3) (Fin 3) (Fin 3)) (i x j x' : Fin 3) :
    suTwoFiveOverlap (act g W) i x j x' = suTwoFiveOverlap W i x j x' := by
  simp only [suTwoFiveOverlap]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  simp only [act, phase, Circle.coe_mul, map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  field_simp

/-- The equation is invariant under gauge. -/
theorem suTwoFiveTurn_act (g : Edge (Fin 3) (Fin 3) (Fin 3) (Fin 3) → Circle)
    (W : Cells (Fin 3) (Fin 3) (Fin 3) (Fin 3)) :
    suTwoFiveTurn (act g W) = suTwoFiveTurn W := by
  funext x x'
  simp only [suTwoFiveTurn, suTwoFiveOverlap_act]

/-- Thirteen cells, each with an edge that is on none of the later ones. -/
def suTwoFiveTree :
    List ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × Edge (Fin 3) (Fin 3) (Fin 3) (Fin 3)) :=
  [((2, 1, 0, 2), .inl (.inl (2, 2))), ((1, 2, 0, 2), .inr (.inr (2, 2))),
    ((1, 1, 0, 2), .inl (.inl (1, 2))), ((2, 1, 2, 0), .inr (.inl (2, 2))),
    ((1, 2, 2, 0), .inl (.inr (2, 2))), ((1, 1, 2, 0), .inr (.inl (1, 2))),
    ((1, 1, 0, 1), .inl (.inl (1, 1))), ((1, 1, 1, 0), .inr (.inl (1, 1))),
    ((0, 2, 0, 0), .inl (.inr (0, 2))), ((0, 1, 0, 0), .inl (.inr (0, 1))),
    ((2, 0, 0, 0), .inl (.inl (2, 0))), ((1, 0, 0, 0), .inl (.inl (1, 0))),
    ((0, 0, 0, 0), .inr (.inl (0, 0)))]

/-- Two unit rows orthogonal to each other and to the first make each other real when the second
is also orthogonal to the conjugate of the first. -/
private theorem real_of_pairings {d e : ℝ} (hd : 0 < d) (he : 0 < e) {a a' b b' : ℂ}
    (ha : 1 + (d : ℂ) * a + e * a' = 0) (hb : 1 + (d : ℂ) * b + e * b' = 0)
    (hab : 1 + (d : ℂ) * a * conj b + e * a' * conj b' = 0)
    (hM : 1 + (d : ℂ) * a * b + e * a' * b' = 0) : conj b = b ∧ conj b' = b' := by
  have hb' : 1 + (d : ℂ) * conj b + e * conj b' = 0 := by simpa using congrArg conj hb
  have h : (d : ℂ) * (b - conj b) * (a - a') = 0 := by
    linear_combination hM - hab - a' * hb + a' * hb'
  have hne : a - a' ≠ 0 := fun h0 => by
    have h1 : a = 1 := by linear_combination a * hb - (e : ℂ) * b' * h0 - hM
    rw [h1] at ha h0
    have h2 := congrArg Complex.re ha
    rw [← sub_eq_zero.1 h0] at h2
    simp at h2
    linarith
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have h1 : conj b = b :=
    (sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)).resolve_left hd')).symm
  refine ⟨h1, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 he.ne') ?_⟩
  linear_combination hb' - hb - (d : ℂ) * h1

/-- The sum of the squares of a unit row does not vanish. -/
private theorem sum_sq_ne_zero {a a' : ℂ}
    (ha : 1 + (suTwoFiveD : ℂ) * a + suTwoFiveE * a' = 0)
    (hn : suTwoFiveD * ‖a‖ ^ 2 + suTwoFiveE * ‖a'‖ ^ 2 = suTwoFiveD - 1) :
    1 + (suTwoFiveD : ℂ) * a ^ 2 + suTwoFiveE * a' ^ 2 ≠ 0 := by
  intro h
  have he := lt_suTwoFiveE
  obtain ⟨hd, -⟩ := suTwoFiveD_bounds
  set d := suTwoFiveD with hdd
  set e := suTwoFiveE with hee
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at hn
  have r1 : 1 + d * a.re + e * a'.re = 0 := by simpa using congrArg Complex.re ha
  have i1 : d * a.im + e * a'.im = 0 := by simpa using congrArg Complex.im ha
  have r2 : 1 + d * (a.re ^ 2 - a.im ^ 2) + e * (a'.re ^ 2 - a'.im ^ 2) = 0 := by
    have := congrArg Complex.re h
    simp [pow_two] at this ⊢
    linarith
  have i2 : d * (a.re * a.im) + e * (a'.re * a'.im) = 0 := by
    have := congrArg Complex.im h
    simp [pow_two] at this
    linarith
  have h0 : (d * a.im) * (a.re - a'.re) = 0 := by linear_combination i2 - a'.re * i1
  rcases mul_eq_zero.1 h0 with h0 | h0
  · have ha0 : a.im = 0 := (mul_eq_zero.1 h0).resolve_left (by linarith)
    have ha0' : a'.im = 0 := (mul_eq_zero.1 (by linarith [h0] : e * a'.im = 0)).resolve_left
      (by linarith)
    rw [ha0, ha0'] at r2
    nlinarith [sq_nonneg a.re, sq_nonneg a'.re]
  · have hx : (d + e) * a.re = -1 := by linear_combination r1 + e * h0
    have hx' : a'.re = a.re := by linarith
    rw [hx'] at r2 hn
    have hc := suTwoFiveD_cubic
    rw [← hdd] at hc
    have h1 : (d - 2) * (d + e) = 2 := by
      linear_combination -(d + e) * hn - (d + e) * r2 +
        2 * ((d + e) * a.re - 1) * hx
    rw [hee] at h1
    linarith [show (d - 2) * (d + (d ^ 2 - d - 1)) = 1 by linear_combination hc]

/-- The values at the vertex of depth one when the cells of the base are one. -/
private theorem depth_one_values (hW : suTwoFiveGraded.toSquare.IsBiunitary W)
    (h00 : W 0 0 0 0 = 1) (h01 : W 0 1 0 0 = 1) (h02 : W 0 2 0 0 = 1) (h10 : W 1 0 0 0 = 1)
    (h20 : W 2 0 0 0 = 1) (hf : suTwoFiveTurn W = 0) :
    W 1 1 0 0 = ((3 + suTwoFiveD - suTwoFiveD ^ 2 : ℝ) : ℂ) ∧
    W 1 2 0 0 = ((2 + suTwoFiveD - suTwoFiveD ^ 2 : ℝ) : ℂ) ∧
    W 2 1 0 0 = ((2 + suTwoFiveD - suTwoFiveD ^ 2 : ℝ) : ℂ) ∧
    W 2 2 0 0 = ((1 + 2 * suTwoFiveD - suTwoFiveD ^ 2 : ℝ) : ℂ) := by
  have he := lt_suTwoFiveE
  obtain ⟨hd, hd'⟩ := suTwoFiveD_bounds
  set a := W 1 1 0 0 with ha
  set a' := W 1 2 0 0 with ha'
  set b := W 2 1 0 0 with hb
  set b' := W 2 2 0 0 with hb'
  set d := suTwoFiveD with hdd
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have he0 : (suTwoFiveE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hc := suTwoFiveD_cubic
  rw [← hdd] at hc
  have hcC : (d : ℂ) ^ 3 - 2 * (d : ℂ) ^ 2 - d + 1 = 0 := by exact_mod_cast hc
  have hee : suTwoFiveE = d ^ 2 - d - 1 := rfl
  have heC : (suTwoFiveE : ℂ) = (d : ℂ) ^ 2 - d - 1 := by rw [hee]; push_cast; ring
  have ra : 1 + (d : ℂ) * a + suTwoFiveE * a' = 0 := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, h00, h01, h02, h10, ← ha, ← ha'] at h
    simpa using h
  have rb : 1 + (d : ℂ) * b + suTwoFiveE * b' = 0 := by
    have h := hW.sum_U 0 0 2 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, h00, h01, h02, h20, ← hb, ← hb'] at h
    simpa using h
  have rab : 1 + (d : ℂ) * a * conj b + suTwoFiveE * a' * conj b' = 0 := by
    have h := hW.sum_U 0 0 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, h10, h20, ← ha, ← ha', ← hb, ← hb', ← hdd] at h
    rw [heC]
    linear_combination h
  have na : d * ‖a‖ ^ 2 + suTwoFiveE * ‖a'‖ ^ 2 = d - 1 := by
    have h := hW.sum_norm_sq_U 0 0 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, h10, ← ha, ← ha', ← hdd] at h
    field_simp at h
    linarith
  -- the branch of weight `d` paired with the base
  have key : (1 + (d : ℂ) * a ^ 2 + suTwoFiveE * a' ^ 2) *
      conj (1 + (d : ℂ) * a * b + suTwoFiveE * a' * b') = 0 := by
    have h := congrFun (congrFun hf 1) 0
    have z : ∀ u y, y ≠ 0 → W 0 u 0 y = 0 := fun u y hy => hW.eq_zero _ _ _ _ (by
      clear * - hy; revert u y; decide)
    simp [suTwoFiveTurn, suTwoFiveOverlap, Fin.sum_univ_three, z, h00, h01, h02, h10, h20,
      ← ha, ← ha', ← hb, ← hb', ← hdd] at h
    field_simp at h
    refine mul_left_cancel₀ he0 ?_
    rw [mul_zero]
    simp only [map_add, map_mul, map_one, Complex.conj_ofReal, heC]
    simp only [map_sub, map_pow, map_one, Complex.conj_ofReal]
    linear_combination h
  have hM : 1 + (d : ℂ) * a * b + suTwoFiveE * a' * b' = 0 :=
    (map_eq_zero conj).1 ((mul_eq_zero.1 key).resolve_left (sum_sq_ne_zero ra na))
  obtain ⟨kb, kb'⟩ := real_of_pairings (by linarith) (by linarith) ra rb rab hM
  obtain ⟨ka, ka'⟩ := real_of_pairings (by linarith) (by linarith) rb ra
    (by have h := congrArg conj rab
        simp [← hdd] at h
        rw [heC]
        linear_combination h)
    (by linear_combination hM)
  obtain ⟨p, hp⟩ := Complex.conj_eq_iff_real.1 ka
  obtain ⟨p', hp'⟩ := Complex.conj_eq_iff_real.1 ka'
  obtain ⟨q, hq⟩ := Complex.conj_eq_iff_real.1 kb
  obtain ⟨q', hq'⟩ := Complex.conj_eq_iff_real.1 kb'
  rw [hp, hp'] at ra hM na
  rw [hq, hq'] at rb hM
  have r1 : 1 + d * p + suTwoFiveE * p' = 0 := by exact_mod_cast ra
  have r2 : 1 + d * q + suTwoFiveE * q' = 0 := by exact_mod_cast rb
  have r3 : 1 + d * p * q + suTwoFiveE * p' * q' = 0 := by exact_mod_cast hM
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at na
  have hroots : (d ^ 2 * p - 1) * ((d + 1) * p + d) = 0 := by
    simp only [hee] at r1 na
    refine mul_left_cancel₀ (by linarith : d - 1 ≠ 0) ?_
    linear_combination d * (d ^ 2 - d - 1) * na -
      d * ((d ^ 2 - d - 1) * p' - 1 - d * p) * r1 + ((d + 1) * p + d) * hc
  -- the branch of weight `d` paired with itself
  have flat : ((1 + d * p ^ 3 + suTwoFiveE * p' ^ 3) *
      (1 + d * p ^ 2 * q + suTwoFiveE * p' ^ 2 * q')) * (1 + 2 * d - d ^ 2) + p * q +
      (p + (1 + d * p ^ 3 + suTwoFiveE * p' ^ 3)) *
        (q + (1 + d * p ^ 2 * q + suTwoFiveE * p' ^ 2 * q')) * (d ^ 2 - 2 * d) = 0 := by
    have m0 : W 1 0 0 1 = 0 ∧ W 1 0 0 2 = 0 ∧ W 1 2 0 1 = 0 :=
      ⟨hW.eq_zero _ _ _ _ (by decide), hW.eq_zero _ _ _ _ (by decide),
        hW.eq_zero _ _ _ _ (by decide)⟩
    have m1 : W 1 1 0 1 * conj (W 1 1 0 1) = ((1 / d : ℝ) : ℂ) := by
      have h := hW.sum_U 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_three, m0, ← hdd] at h
      field_simp at h
      push_cast
      field_simp
      linear_combination h
    have m2 : W 1 1 0 2 * conj (W 1 1 0 2) = ((1 - 1 / d - p ^ 2 : ℝ) : ℂ) := by
      have h := hW.sum_Y 1 1 0 0 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_three, m1, ← ha, hp] at h
      push_cast
      linear_combination h
    have m3 : W 1 2 0 2 * conj (W 1 2 0 2) = ((1 - p' ^ 2 : ℝ) : ℂ) := by
      have h := hW.sum_Y 1 2 0 0 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_three, m0, ← ha', hp'] at h
      push_cast
      linear_combination h
    have h := congrFun (congrFun hf 1) 1
    simp only [suTwoFiveTurn, suTwoFiveOverlap, Pi.zero_apply] at h
    simp only [show ∀ i j y, W 1 i 0 y * conj (W 1 j 0 y) * (W 1 j 0 y * conj (W 1 i 0 y)) =
      W 1 i 0 y * conj (W 1 i 0 y) * (W 1 j 0 y * conj (W 1 j 0 y)) from
        fun _ _ _ => by ring] at h
    have z : ∀ u y, y ≠ 0 → W 0 u 0 y = 0 := fun u y hy => hW.eq_zero _ _ _ _ (by
      clear * - hy; revert u y; decide)
    simp [Fin.sum_univ_three, z, m0, m1, m2, m3, h00, h01, h02,
      h10, h20, ← ha, ← ha', ← hb, ← hb', hp, hp', hq, hq', ← hdd] at h
    norm_cast at h
    have hd1 : d ≠ 0 := by linarith
    have he1 : d ^ 2 - d - 1 ≠ 0 := by rw [← hee]; linarith
    have i1 : 1 + 2 * d - d ^ 2 = d⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination -hc)
    have i2 : d ^ 2 - 2 * d = (d ^ 2 - d - 1)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by linear_combination (d - 1) * hc)
    simp only [hee] at r1 r2 ⊢
    rw [i1, i2]
    field_simp at h
    obtain ⟨e, hE⟩ : ∃ e, e = d ^ 2 - d - 1 := ⟨_, rfl⟩
    rw [show d * (d - 1) - 1 = e by rw [hE]; ring] at h
    rw [← hE] at r1 r2 he1 ⊢
    field_simp at h ⊢
    linear_combination h -
      d * (d * q * (1 - p ^ 2) - q + e * q' * (1 - p' ^ 2)) * r1 +
      d * (p + (1 + d * p ^ 3 + e * p' ^ 3)) * r2
  have hpv : p = 3 + d - d ^ 2 := by
    rcases mul_eq_zero.1 hroots with h | h
    · refine mul_left_cancel₀ (pow_ne_zero 2 (by linarith : d ≠ 0)) ?_
      linear_combination h + (d + 1) * hc
    · exfalso
      have hp1 : p = 1 - 3 * d + d ^ 2 := by
        refine mul_left_cancel₀ (by linarith : d + 1 ≠ 0) ?_
        linear_combination h - hc
      have hp2 : p' = 2 - 3 * d + d ^ 2 := by
        refine mul_left_cancel₀ (by linarith : suTwoFiveE ≠ 0) ?_
        rw [hp1] at r1
        simp only [hee] at r1 ⊢
        linear_combination r1 - (d - 1) * hc
      have hq1 : q = 2 - 3 * d + d ^ 2 := by
        refine mul_left_cancel₀ (by linarith : d ≠ 0) ?_
        rw [hp1, hp2] at r3
        linear_combination (2 - 3 * d + d ^ 2) * r2 - r3 - hc
      have hq2 : q' = 3 - 4 * d + d ^ 2 := by
        refine mul_left_cancel₀ (by linarith : suTwoFiveE ≠ 0) ?_
        rw [hq1] at r2
        simp only [hee] at r2 ⊢
        linear_combination r2 - (d - 2) * hc
      rw [hp1, hp2, hq1, hq2] at flat
      simp only [hee] at flat
      have : 72 * d ^ 2 - 202 * d + 90 = 0 := by
        linear_combination flat - (-11 - 385 * d + 1073 * d ^ 2 - 1182 * d ^ 3 - 256 * d ^ 4 +
          2867 * d ^ 5 - 4897 * d ^ 6 + 4988 * d ^ 7 - 3477 * d ^ 8 + 1704 * d ^ 9 -
          578 * d ^ 10 + 129 * d ^ 11 - 17 * d ^ 12 + d ^ 13) * hc
      nlinarith
  have hpv' : p' = 2 + d - d ^ 2 := by
    refine mul_left_cancel₀ (by linarith : suTwoFiveE ≠ 0) ?_
    rw [hpv] at r1
    simp only [hee] at r1 ⊢
    linear_combination r1 + (d + 1) * hc
  have hqv : q = 2 + d - d ^ 2 := by
    rw [hpv, hpv'] at r3
    refine mul_left_cancel₀ (by linarith : d ≠ 0) ?_
    linear_combination r3 - (2 + d - d ^ 2) * r2 + hc
  have hqv' : q' = 1 + 2 * d - d ^ 2 := by
    refine mul_left_cancel₀ (by linarith : suTwoFiveE ≠ 0) ?_
    rw [hqv] at r2
    simp only [hee] at r2 ⊢
    linear_combination r2 + d * hc
  exact ⟨by rw [hp, hpv], by rw [hp', hpv'], by rw [hq, hqv], by rw [hq', hqv']⟩

/-- The squares of the absolute values off the vertex of depth one. -/
private theorem tree_norms (hW : suTwoFiveGraded.toSquare.IsBiunitary W)
    {a a' b : ℂ} (ha : W 1 1 0 0 = a) (ha' : W 1 2 0 0 = a') (hb : W 2 1 0 0 = b) :
    ‖W 1 1 0 1‖ ^ 2 = 1 / suTwoFiveD ∧ ‖W 1 1 1 0‖ ^ 2 = 1 / suTwoFiveD ∧
    ‖W 1 1 0 2‖ ^ 2 = 1 - 1 / suTwoFiveD - ‖a‖ ^ 2 ∧
    ‖W 1 1 2 0‖ ^ 2 = 1 - 1 / suTwoFiveD - ‖a‖ ^ 2 ∧
    ‖W 1 2 0 2‖ ^ 2 = 1 - ‖a'‖ ^ 2 ∧ ‖W 1 2 2 0‖ ^ 2 = 1 - ‖a'‖ ^ 2 ∧
    ‖W 2 1 0 2‖ ^ 2 = 1 - ‖b‖ ^ 2 ∧ ‖W 2 1 2 0‖ ^ 2 = 1 - ‖b‖ ^ 2 ∧
    ‖W 1 1 1 1‖ ^ 2 = 1 / suTwoFiveD ^ 2 ∧ ‖W 1 1 1 2‖ ^ 2 = suTwoFiveE / suTwoFiveD ^ 2 ∧
    ‖W 1 1 2 1‖ ^ 2 = suTwoFiveE / suTwoFiveD ^ 2 := by
  obtain ⟨hd, -⟩ := suTwoFiveD_bounds
  have n01 : ‖W 1 1 0 1‖ ^ 2 = 1 / suTwoFiveD := by
    have h := hW.sum_norm_sq_U 0 1 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero] at h
    field_simp at h ⊢
    linear_combination h
  have n10 : ‖W 1 1 1 0‖ ^ 2 = 1 / suTwoFiveD := by
    have h := hW.sum_norm_sq_U 1 0 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero] at h
    field_simp at h ⊢
    linear_combination h
  have row : ∀ x u, suTwoFiveGraded.left x 0 = true → suTwoFiveGraded.bottom 0 u = true →
      ‖W x u 0 0‖ ^ 2 + ‖W x u 0 1‖ ^ 2 + ‖W x u 0 2‖ ^ 2 = 1 := fun x u h h' => by
    simpa [Fin.sum_univ_three] using hW.sum_norm_sq_Y x u 0 h h'
  have col : ∀ x u, suTwoFiveGraded.top x 0 = true → suTwoFiveGraded.right 0 u = true →
      ‖W x u 0 0‖ ^ 2 + ‖W x u 1 0‖ ^ 2 + ‖W x u 2 0‖ ^ 2 = 1 := fun x u h h' => by
    simpa [Fin.sum_univ_three] using hW.sum_norm_sq_Z x u 0 h h'
  have r11 := row 1 1 rfl rfl
  have r12 := row 1 2 rfl rfl
  have r21 := row 2 1 rfl rfl
  have c11 := col 1 1 rfl rfl
  have c12 := col 1 2 rfl rfl
  have c21 := col 2 1 rfl rfl
  simp (disch := decide) [hW.eq_zero, ha, ha', hb, n01, n10] at r11 r12 r21 c11 c12 c21
  refine ⟨n01, n10, by rw [one_div]; linarith, by rw [one_div]; linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  all_goals first
    | (have h := hW.sum_norm_sq_U 1 1 1 (by decide) (by decide)
       simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero] at h
       field_simp at h ⊢
       linear_combination h)
    | (have h := hW.sum_norm_sq_U 1 2 1 (by decide) (by decide)
       simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero] at h
       field_simp at h ⊢
       linear_combination h)
    | (have h := hW.sum_norm_sq_U 2 1 1 (by decide) (by decide)
       simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero] at h
       field_simp at h ⊢
       linear_combination h)

/-- The cells of the square. -/
def suTwoFiveCells : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  suTwoFiveTree.map Prod.fst ++
    [(1, 1, 0, 0), (1, 2, 0, 0), (2, 1, 0, 0), (2, 2, 0, 0), (1, 1, 1, 1), (1, 1, 1, 2),
      (1, 1, 2, 1), (1, 1, 2, 2), (1, 2, 2, 2), (2, 1, 2, 2), (2, 2, 0, 2), (2, 2, 2, 0),
      (2, 2, 2, 2)]

/-- The values on the tree and at the vertex of depth one. -/
private theorem normal_values (hW : suTwoFiveGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ suTwoFiveTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    (hf : suTwoFiveTurn W = 0) :
    let d := suTwoFiveD
    W 0 0 0 0 = 1 ∧ W 0 1 0 0 = 1 ∧ W 0 2 0 0 = 1 ∧ W 1 0 0 0 = 1 ∧ W 2 0 0 0 = 1 ∧
    W 1 1 0 0 = ((3 + d - d ^ 2 : ℝ) : ℂ) ∧ W 1 2 0 0 = ((2 + d - d ^ 2 : ℝ) : ℂ) ∧
    W 2 1 0 0 = ((2 + d - d ^ 2 : ℝ) : ℂ) ∧ W 2 2 0 0 = ((1 + 2 * d - d ^ 2 : ℝ) : ℂ) ∧
    W 1 1 0 1 = (√(1 / d) : ℝ) ∧ W 1 1 1 0 = (√(1 / d) : ℝ) ∧
    W 1 1 0 2 = (√(1 - 1 / d - (3 + d - d ^ 2) ^ 2) : ℝ) ∧
    W 1 1 2 0 = (√(1 - 1 / d - (3 + d - d ^ 2) ^ 2) : ℝ) ∧
    W 1 2 0 2 = (√(1 - (2 + d - d ^ 2) ^ 2) : ℝ) ∧
    W 1 2 2 0 = (√(1 - (2 + d - d ^ 2) ^ 2) : ℝ) ∧
    W 2 1 0 2 = (√(1 - (2 + d - d ^ 2) ^ 2) : ℝ) ∧
    W 2 1 2 0 = (√(1 - (2 + d - d ^ 2) ^ 2) : ℝ) ∧
    ‖W 1 1 1 1‖ ^ 2 = 1 / d ^ 2 ∧ ‖W 1 1 1 2‖ ^ 2 = suTwoFiveE / d ^ 2 ∧
    ‖W 1 1 2 1‖ ^ 2 = suTwoFiveE / d ^ 2 := by
  simp only [suTwoFiveTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hn
  obtain ⟨t2102, t1202, t1102, t2120, t1220, t1120, t1101, t1110, t0200, t0100, t2000, t1000,
    t0000⟩ := hn
  have n1 : ∀ {x u z y}, suTwoFiveGraded.left x z = true → suTwoFiveGraded.bottom z u = true →
      (∀ y', suTwoFiveGraded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  rw [n1 (by decide) (by decide) (by decide), Complex.ofReal_one] at t0000 t0100 t0200 t1000 t2000
  obtain ⟨v1100, v1200, v2100, v2200⟩ := depth_one_values hW t0000 t0100 t0200 t1000 t2000 hf
  obtain ⟨n01, n10, n02, n20, m02, m20, k02, k20, r11, r12, r21⟩ :=
    tree_norms hW v1100 v1200 v2100
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at n02 n20 m02 m20 k02 k20
  have root : ∀ {w : ℂ} {c : ℝ}, w = (‖w‖ : ℂ) → ‖w‖ ^ 2 = c → w = ((√c : ℝ) : ℂ) := by
    intro w c hw hc
    rw [← hc, Real.sqrt_sq (norm_nonneg w)]
    exact hw
  exact ⟨t0000, t0100, t0200, t1000, t2000, v1100, v1200, v2100, v2200, root t1101 n01,
    root t1110 n10, root t1102 n02, root t1120 n20, root t1202 m02, root t1220 m20,
    root t2102 k02, root t2120 k20, r11, r12, r21⟩

/-- The four numbers of the degenerate relation at the cell of the branch of weight `d`. -/
private theorem degenerate_identity (A B : ℝ)
    (hA : A ^ 2 = 1 - 1 / suTwoFiveD - (3 + suTwoFiveD - suTwoFiveD ^ 2) ^ 2)
    (hB : B ^ 2 = 1 / suTwoFiveD) :
    ((3 + suTwoFiveD - suTwoFiveD ^ 2) * B + B * (1 / suTwoFiveD)) ^ 2 =
      (A * √(suTwoFiveE / suTwoFiveD ^ 2)) ^ 2 := by
  obtain ⟨hd, -⟩ := suTwoFiveD_bounds
  have he := lt_suTwoFiveE
  set d := suTwoFiveD
  have hc : d ^ 3 - 2 * d ^ 2 - d + 1 = 0 := suTwoFiveD_cubic
  have i1 : 1 / d = 1 + 2 * d - d ^ 2 := by
    rw [div_eq_iff (by linarith)]
    linear_combination hc
  have i2 : suTwoFiveE / d ^ 2 = (d ^ 2 - d - 1) * (1 + 2 * d - d ^ 2) * (1 + 2 * d - d ^ 2) := by
    rw [← i1]
    field_simp
    rfl
  rw [mul_pow A, Real.sq_sqrt (div_nonneg (by linarith) (by positivity)), hA, i1, i2,
    show ((3 + d - d ^ 2) * B + B * (1 + 2 * d - d ^ 2)) ^ 2 =
      B ^ 2 * ((3 + d - d ^ 2) + (1 + 2 * d - d ^ 2)) ^ 2 by ring, hB, i1]
  linear_combination (7 + 10 * d - 30 * d ^ 2 - 21 * d ^ 3 + 28 * d ^ 4 - 5 * d ^ 6 + d ^ 7) * hc

/-- The square of the absolute value of the cell off the diagonal at the two branches of weight
`d`. -/
private theorem normA_pos :
    0 < 1 - 1 / suTwoFiveD - (3 + suTwoFiveD - suTwoFiveD ^ 2) ^ 2 := by
  obtain ⟨hd, hd'⟩ := suTwoFiveD_bounds
  have i1 : 1 / suTwoFiveD < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have h0 : 0 < 3 + suTwoFiveD - suTwoFiveD ^ 2 := by nlinarith
  have h1 : 3 + suTwoFiveD - suTwoFiveD ^ 2 < 1 / 4 := by nlinarith
  nlinarith

/-- The square of the absolute value of the cell off the diagonal at two different branches. -/
private theorem normP_pos : 0 < 1 - (2 + suTwoFiveD - suTwoFiveD ^ 2) ^ 2 := by
  obtain ⟨hd, hd'⟩ := suTwoFiveD_bounds
  have h0 : -(9 / 10) < 2 + suTwoFiveD - suTwoFiveD ^ 2 := by nlinarith
  have h1 : 2 + suTwoFiveD - suTwoFiveD ^ 2 < 0 := by nlinarith
  nlinarith

/-- A cell of known absolute value is fixed by the degenerate relations of its row and column. -/
private theorem branch_corner (hW : suTwoFiveGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ suTwoFiveTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    (hf : suTwoFiveTurn W = 0) :
    let d := suTwoFiveD
    let t : ℂ := -(((3 + d - d ^ 2) * √(1 / d) + √(1 / d) * (1 / d)) /
      √(1 - 1 / d - (3 + d - d ^ 2) ^ 2) : ℝ)
    W 1 1 1 1 = ((1 / d : ℝ) : ℂ) ∧ W 1 1 1 2 = t ∧ W 1 1 2 1 = t := by
  obtain ⟨-, -, -, -, -, a11, -, -, -, b01, b10, b02, b20, -, -, -, -, r11, r12, r21⟩ :=
    normal_values hW hn hf
  obtain ⟨hd, hd'⟩ := suTwoFiveD_bounds
  intro d t
  set A := √(1 - 1 / d - (3 + d - d ^ 2) ^ 2) with hA
  set B := √(1 / d) with hB
  have hA0 : A ≠ 0 := (Real.sqrt_pos.2 normA_pos).ne'
  have hB0 : B ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hC0 : (3 + d - d ^ 2) * B ≠ 0 :=
    mul_ne_zero (by nlinarith [show d = suTwoFiveD from rfl]) hB0
  have ht : (1 / d) ^ 2 = √(1 / d ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hsq : ((3 + d - d ^ 2) * B + B * (1 / d)) ^ 2 = (A * √(suTwoFiveE / d ^ 2)) ^ 2 :=
    degenerate_identity A B (Real.sq_sqrt normA_pos.le) (Real.sq_sqrt (by positivity))
  have nr : ∀ {w : ℂ} {c : ℝ}, ‖w‖ ^ 2 = c → ‖conj w‖ = √c := fun {w c} h => by
    rw [RCLike.norm_conj, ← h, Real.sqrt_sq (norm_nonneg w)]
  have conv : ∀ {w : ℂ} {r : ℝ}, conj w = (r : ℂ) → w = (r : ℂ) := fun {w r} h => by
    rw [← Complex.conj_conj w, h, Complex.conj_ofReal]
  have solve : ∀ {w : ℂ}, (A : ℂ) * conj w = -(((3 + d - d ^ 2) * B + B * (1 / d) : ℝ) : ℂ) →
      w = t := fun {w} h => by
    refine conv (r := -(((3 + d - d ^ 2) * B + B * (1 / d)) / A)) ?_ |>.trans (by
      simp [t, A, B])
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hA0) (h.trans ?_)
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hA0]
  have h1 := hW.sum_Y 1 1 0 1 (by decide) (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_three, a11, b01, b10, b02] at h1
  obtain ⟨e11, e12⟩ := eq_of_degenerate (A := A) (B := B) (C := (3 + d - d ^ 2) * B)
    (by push_cast; linear_combination h1) (nr r12) (nr r11) ht hsq hB0 hC0
  have h2 := hW.sum_Z 1 1 0 1 (by decide) (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_three, a11, b01, b10, b20] at h2
  obtain ⟨-, e21⟩ := eq_of_degenerate (A := A) (B := B) (C := (3 + d - d ^ 2) * B)
    (by push_cast; linear_combination h2) (nr r21) (nr r11) ht hsq hB0 hC0
  exact ⟨conv e11, solve e12, solve e21⟩

/-- The cells at two branches of weight other than `d` are equal in two normal forms. -/
private theorem branch_sides (hW : suTwoFiveGraded.toSquare.IsBiunitary W)
    (hW' : suTwoFiveGraded.toSquare.IsBiunitary W')
    (hn : ∀ p ∈ suTwoFiveTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    (hn' : ∀ p ∈ suTwoFiveTree,
      W' p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W' p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    (hf : suTwoFiveTurn W = 0) (hf' : suTwoFiveTurn W' = 0) :
    W 2 2 0 2 = W' 2 2 0 2 ∧ W 2 2 2 0 = W' 2 2 2 0 ∧ W 1 1 2 2 = W' 1 1 2 2 ∧
      W 1 2 2 2 = W' 1 2 2 2 ∧ W 2 1 2 2 = W' 2 1 2 2 ∧ W' 1 2 2 2 ≠ 0 := by
  obtain ⟨-, -, -, -, -, a11, a12, a21, -, b01, -, b02, b20, c02, c20, e02, e20, -⟩ :=
    normal_values hW hn hf
  obtain ⟨-, -, -, -, -, a11', a12', a21', -, b01', -, b02', b20', c02', c20', e02', e20', -⟩ :=
    normal_values hW' hn' hf'
  obtain ⟨-, -, v21⟩ := branch_corner hW hn hf
  obtain ⟨-, -, v21'⟩ := branch_corner hW' hn' hf'
  have hP0 : ((√(1 - (2 + suTwoFiveD - suTwoFiveD ^ 2) ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 normP_pos).ne'
  have hA0 : ((√(1 - 1 / suTwoFiveD - (3 + suTwoFiveD - suTwoFiveD ^ 2) ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 normA_pos).ne'
  have he := lt_suTwoFiveE
  have he0 : (suTwoFiveE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hW.sum_U 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_U 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero, b02, c02, e02] at h
    simp (disch := decide) [Fin.sum_univ_three, hW'.eq_zero, b02', c02', e02'] at h'
    refine (starRingEnd ℂ).injective (mul_left_cancel₀ (mul_ne_zero he0 hP0) ?_)
    push_cast [suTwoFiveE]
    linear_combination h - h'
  · have h := hW.sum_U 2 0 1 2 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_U 2 0 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero, b20, c20, e20] at h
    simp (disch := decide) [Fin.sum_univ_three, hW'.eq_zero, b20', c20', e20'] at h'
    refine (starRingEnd ℂ).injective (mul_left_cancel₀ (mul_ne_zero he0 hP0) ?_)
    push_cast [suTwoFiveE]
    linear_combination h - h'
  · have h := hW.sum_Y 1 1 0 2 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_Y 1 1 0 2 (by decide) (by decide) (by decide) (by decide)
    simp [Fin.sum_univ_three, a11, b01, b02, b20, v21] at h
    simp [Fin.sum_univ_three, a11', b01', b02', b20', v21'] at h'
    refine (starRingEnd ℂ).injective (mul_left_cancel₀ hA0 ?_)
    simp only [one_div]
    linear_combination h - h'
  · have h := hW.sum_Y 1 2 0 2 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_Y 1 2 0 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero, a12, c02, c20] at h
    simp (disch := decide) [Fin.sum_univ_three, hW'.eq_zero, a12', c02', c20'] at h'
    exact (starRingEnd ℂ).injective (mul_left_cancel₀ hP0 (by linear_combination h - h'))
  · have h := hW.sum_Y 2 1 0 2 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_Y 2 1 0 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero, a21, e02, e20] at h
    simp (disch := decide) [Fin.sum_univ_three, hW'.eq_zero, a21', e02', e20'] at h'
    exact (starRingEnd ℂ).injective (mul_left_cancel₀ hP0 (by linear_combination h - h'))
  · intro hz
    have h := hW'.sum_norm_sq_Y 1 2 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, hW'.eq_zero, c20', hz,
      Real.sq_sqrt normP_pos.le] at h
    obtain ⟨hd, hd'⟩ := suTwoFiveD_bounds
    nlinarith

/-- **Rigidity of the normal form.** -/
private theorem normal_eq (hW : suTwoFiveGraded.toSquare.IsBiunitary W)
    (hW' : suTwoFiveGraded.toSquare.IsBiunitary W')
    (hn : ∀ p ∈ suTwoFiveTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    (hn' : ∀ p ∈ suTwoFiveTree,
      W' p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W' p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    (hf : suTwoFiveTurn W = 0) (hf' : suTwoFiveTurn W' = 0) : W = W' := by
  obtain ⟨v2202, v2220, v1122, v1222, v2122, hne⟩ := branch_sides hW hW' hn hn' hf hf'
  have v2222 : W 2 2 2 2 = W' 2 2 2 2 := by
    have h := hW.sum_U 2 2 1 2 (by decide) (by decide) (by decide) (by decide)
    have h' := hW'.sum_U 2 2 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero, v1122, v1222, v2122] at h
    simp (disch := decide) [Fin.sum_univ_three, hW'.eq_zero] at h'
    have he := lt_suTwoFiveE
    refine (starRingEnd ℂ).injective (mul_left_cancel₀ (mul_ne_zero
      (Complex.ofReal_ne_zero.2 (by linarith : suTwoFiveE ≠ 0)) hne) ?_)
    push_cast [suTwoFiveE]
    linear_combination h - h'
  obtain ⟨a0, a01, a02, a10, a20, a11, a12, a21, a22, b01, b10, b02, b20, c02, c20, e02, e20,
    -⟩ := normal_values hW hn hf
  obtain ⟨a0', a01', a02', a10', a20', a11', a12', a21', a22', b01', b10', b02', b20', c02',
    c20', e02', e20', -⟩ := normal_values hW' hn' hf'
  obtain ⟨v11, v12, v21⟩ := branch_corner hW hn hf
  obtain ⟨v11', v12', v21'⟩ := branch_corner hW' hn' hf'
  refine hW.ext_mem hW' suTwoFiveCells (by decide +kernel) ?_
  simp only [suTwoFiveCells, suTwoFiveTree, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨e02.trans e02'.symm, c02.trans c02'.symm, b02.trans b02'.symm, e20.trans e20'.symm,
    c20.trans c20'.symm, b20.trans b20'.symm, b01.trans b01'.symm, b10.trans b10'.symm,
    a02.trans a02'.symm, a01.trans a01'.symm, a20.trans a20'.symm, a10.trans a10'.symm,
    a0.trans a0'.symm, a11.trans a11'.symm, a12.trans a12'.symm, a21.trans a21'.symm,
    a22.trans a22'.symm, v11.trans v11'.symm, v12.trans v12'.symm, v21.trans v21'.symm, v1122,
    v1222, v2122, v2202, v2220, v2222⟩

/-- **Two solutions of the equation are gauge equivalent.** -/
theorem suTwoFive_gaugeEq (hW : suTwoFiveGraded.toSquare.IsBiunitary W)
    (hW' : suTwoFiveGraded.toSquare.IsBiunitary W') (hf : suTwoFiveTurn W = 0)
    (hf' : suTwoFiveTurn W' = 0) : GaugeEq W W' := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W suTwoFiveTree (by decide +kernel) (by decide +kernel)
  obtain ⟨g', hg'⟩ := exists_act_eq_norm W' suTwoFiveTree (by decide +kernel) (by decide +kernel)
  have h := normal_eq (hW.act g) (hW'.act g') (fun p hp => by rw [hg p hp]; simp)
    (fun p hp => by rw [hg' p hp]; simp) (by rw [suTwoFiveTurn_act, hf])
    (by rw [suTwoFiveTurn_act, hf'])
  exact GaugeEq.trans ⟨g, rfl⟩ (h ▸ GaugeEq.symm ⟨g', rfl⟩)


end SmallIndexSubfactors

end
