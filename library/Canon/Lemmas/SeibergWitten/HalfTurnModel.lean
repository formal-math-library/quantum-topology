/-
The part of order zero of the linearised operator on the half-turn manifold: eigenvalues.
-/
import Canon.Lemmas.SeibergWitten.HalfTurnSymbol

/-!
# The constant model of the linearised operator on the half-turn manifold

The part of order zero `SeibergWitten.halfTurnModel t` of the linearised operator at the
constant configuration with spinor `t / 4` and gauge field `A₀ + 8 i θ¹` is a symmetric matrix
made of four blocks of size two.  For `0 ≤ t ≤ 1` its eigenvalues in the window `[-1/2, 1/2]`
are given by two branches, which both vanish at `t = 0`; at `t = 1` the first is negative and
the second is not.

* `SeibergWitten.tripleNormSq_smul_sub_halfTurnModel_le`: a bound for `μ - N_t`.
* `SeibergWitten.halfTurnBranch`, `SeibergWitten.halfTurnKernelMap`: the two eigenvalues in the
  window and their eigenvectors.
* `SeibergWitten.halfTurnModel_eq_smul_iff`: the eigenvectors of `N_t` for `|μ| ≤ 1/2`.
-/

open Set Quaternion

noncomputable section

namespace SeibergWitten

/-- The square of a combination of two numbers with bounded coefficients. -/
theorem sq_mul_add_mul_le {A B x y : ℝ} (hA : A ^ 2 ≤ 59) (hB : B ^ 2 ≤ 1 / 16) :
    (A * x + B * y) ^ 2 ≤ 118 * x ^ 2 + 1 / 8 * y ^ 2 := by
  nlinarith [sq_nonneg (A * x - B * y), mul_nonneg (sub_nonneg.2 hA) (sq_nonneg x),
    mul_nonneg (sub_nonneg.2 hB) (sq_nonneg y)]

/-- A number between `-a` and `a` has square at most `a ^ 2`. -/
theorem sq_le_of_mem_Icc {A a : ℝ} (h1 : -a ≤ A) (h2 : A ≤ a) : A ^ 2 ≤ a ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- The part of order zero, shifted by `μ`, is bounded. -/
theorem tripleNormSq_smul_sub_halfTurnModel_le {t μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hμ : |μ| ≤ 1 / 2) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (μ • v - halfTurnModel t v) ≤ 150 * tripleNormSq v := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hμ0, hμ1⟩ := abs_le.1 hμ
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have e1 : (μ • v - halfTurnModel t v).1.re =
      (μ - (4 - Real.pi)) * v.1.re + (-(t / 8)) * v.2.1 1 := by
    simp [halfTurnModel_re]; ring
  have e2 : (μ • v - halfTurnModel t v).1.imI =
      (μ + (4 + Real.pi)) * v.1.imI + (-(t / 8)) * v.2.1 2 := by
    simp [halfTurnModel_imI]; ring
  have e3 : (μ • v - halfTurnModel t v).1.imJ =
      (μ - (4 - Real.pi)) * v.1.imJ + (-(t / 4)) * v.2.2 := by
    simp [halfTurnModel_imJ]; ring
  have e4 : (μ • v - halfTurnModel t v).1.imK =
      (μ + (4 + Real.pi)) * v.1.imK + (t / 8) * v.2.1 0 := by
    simp [halfTurnModel_imK]; ring
  have e5 : (μ • v - halfTurnModel t v).2.1 0 = μ * v.2.1 0 + (t / 8) * v.1.imK := by
    simp [halfTurnModel_form]
  have e6 : (μ • v - halfTurnModel t v).2.1 1 =
      (μ - 2 * Real.pi) * v.2.1 1 + (-(t / 8)) * v.1.re := by
    simp [halfTurnModel_form]; ring
  have e7 : (μ • v - halfTurnModel t v).2.1 2 =
      (μ - 2 * Real.pi) * v.2.1 2 + (-(t / 8)) * v.1.imI := by
    simp [halfTurnModel_form]; ring
  have e8 : (μ • v - halfTurnModel t v).2.2 = μ * v.2.2 + (-(t / 4)) * v.1.imJ := by
    simp [halfTurnModel_fn]; ring
  have hB8 : (t / 8) ^ 2 ≤ 1 / 16 := by nlinarith
  have hB8' : (-(t / 8)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hB4' : (-(t / 4)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hAc : (μ - (4 - Real.pi)) ^ 2 ≤ 59 :=
    (sq_le_of_mem_Icc (a := 2) (by linarith) (by linarith)).trans (by norm_num)
  have hAd : (μ + (4 + Real.pi)) ^ 2 ≤ 59 :=
    (sq_le_of_mem_Icc (a := 7.65) (by linarith) (by linarith)).trans (by norm_num)
  have hAp : (μ - 2 * Real.pi) ^ 2 ≤ 59 :=
    (sq_le_of_mem_Icc (a := 7) (by linarith) (by linarith)).trans (by norm_num)
  have hAm : μ ^ 2 ≤ 59 :=
    (sq_le_of_mem_Icc (a := 1) (by linarith) (by linarith)).trans (by norm_num)
  have b1 := sq_mul_add_mul_le (x := v.1.re) (y := v.2.1 1) hAc hB8'
  have b2 := sq_mul_add_mul_le (x := v.1.imI) (y := v.2.1 2) hAd hB8'
  have b3 := sq_mul_add_mul_le (x := v.1.imJ) (y := v.2.2) hAc hB4'
  have b4 := sq_mul_add_mul_le (x := v.1.imK) (y := v.2.1 0) hAd hB8
  have b5 := sq_mul_add_mul_le (x := v.2.1 0) (y := v.1.imK) hAm hB8
  have b6 := sq_mul_add_mul_le (x := v.2.1 1) (y := v.1.re) hAp hB8'
  have b7 := sq_mul_add_mul_le (x := v.2.1 2) (y := v.1.imI) hAp hB8'
  have b8 := sq_mul_add_mul_le (x := v.2.2) (y := v.1.imJ) hAm hB4'
  rw [tripleNormSq, tripleNormSq, e1, e2, e3, e4, e5, e6, e7, e8]
  linarith [b1, b2, b3, b4, b5, b6, b7, b8, sq_nonneg v.1.re, sq_nonneg v.1.imI,
    sq_nonneg v.1.imJ, sq_nonneg v.1.imK, sq_nonneg (v.2.1 0), sq_nonneg (v.2.1 1),
    sq_nonneg (v.2.1 2), sq_nonneg v.2.2]

/-- The two eigenvalues of the part of order zero in the window `[-1/2, 1/2]`:
`c/2 - √(c²/4 + t²/16)` for `c = 4 - π`, which is `≤ 0`, and `-d/2 + √(d²/4 + t²/64)` for
`d = 4 + π`, which is `≥ 0`. -/
def halfTurnBranch (t : ℝ) : Fin 2 → ℝ :=
  ![(4 - Real.pi) / 2 - Real.sqrt ((4 - Real.pi) ^ 2 / 4 + t ^ 2 / 16),
    -(4 + Real.pi) / 2 + Real.sqrt ((4 + Real.pi) ^ 2 / 4 + t ^ 2 / 64)]

/-- The eigenvectors of the two branches: `x 0` times the triple with spinor `(t/4) j` and
function `λ₀ - (4 - π)`, plus `x 1` times the triple with spinor `-(t/8) k` and one-form
`(λ₁ + 4 + π) e⁰`. -/
def halfTurnKernelMap (t : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ where
  toFun x := (⟨0, 0, x 0 * (t / 4), -(x 1 * (t / 8))⟩,
    ![x 1 * (halfTurnBranch t 1 + (4 + Real.pi)), 0, 0],
    x 0 * (halfTurnBranch t 0 - (4 - Real.pi)))
  map_add' x y := by
    refine Prod.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Prod.ext (funext fun i => ?_) ?_)
    · show (0 : ℝ) = 0 + 0
      ring
    · show (0 : ℝ) = 0 + 0
      ring
    · show (x 0 + y 0) * (t / 4) = x 0 * (t / 4) + y 0 * (t / 4)
      ring
    · show -((x 1 + y 1) * (t / 8)) = -(x 1 * (t / 8)) + -(y 1 * (t / 8))
      ring
    · fin_cases i
      · show (x 1 + y 1) * (halfTurnBranch t 1 + (4 + Real.pi)) =
          x 1 * (halfTurnBranch t 1 + (4 + Real.pi)) + y 1 * (halfTurnBranch t 1 + (4 + Real.pi))
        ring
      · show (0 : ℝ) = 0 + 0
        ring
      · show (0 : ℝ) = 0 + 0
        ring
    · show (x 0 + y 0) * (halfTurnBranch t 0 - (4 - Real.pi)) =
        x 0 * (halfTurnBranch t 0 - (4 - Real.pi)) + y 0 * (halfTurnBranch t 0 - (4 - Real.pi))
      ring
  map_smul' c x := by
    refine Prod.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Prod.ext (funext fun i => ?_) ?_)
    · show (0 : ℝ) = c * 0
      ring
    · show (0 : ℝ) = c * 0
      ring
    · show c * x 0 * (t / 4) = c * (x 0 * (t / 4))
      ring
    · show -(c * x 1 * (t / 8)) = c * -(x 1 * (t / 8))
      ring
    · fin_cases i
      · show c * x 1 * (halfTurnBranch t 1 + (4 + Real.pi)) =
          c * (x 1 * (halfTurnBranch t 1 + (4 + Real.pi)))
        ring
      · show (0 : ℝ) = c * 0
        ring
      · show (0 : ℝ) = c * 0
        ring
    · show c * x 0 * (halfTurnBranch t 0 - (4 - Real.pi)) =
        c * (x 0 * (halfTurnBranch t 0 - (4 - Real.pi)))
      ring

/-- The first branch, written out. -/
theorem halfTurnBranch_apply_zero (t : ℝ) : halfTurnBranch t 0 =
    (4 - Real.pi) / 2 - Real.sqrt ((4 - Real.pi) ^ 2 / 4 + t ^ 2 / 16) :=
  rfl

/-- The second branch, written out. -/
theorem halfTurnBranch_apply_one (t : ℝ) : halfTurnBranch t 1 =
    -(4 + Real.pi) / 2 + Real.sqrt ((4 + Real.pi) ^ 2 / 4 + t ^ 2 / 64) :=
  rfl

/-- The branches are continuous. -/
theorem continuous_halfTurnBranch (i : Fin 2) : Continuous fun t => halfTurnBranch t i := by
  fin_cases i
  · show Continuous fun t : ℝ =>
      (4 - Real.pi) / 2 - Real.sqrt ((4 - Real.pi) ^ 2 / 4 + t ^ 2 / 16)
    fun_prop
  · show Continuous fun t : ℝ =>
      -(4 + Real.pi) / 2 + Real.sqrt ((4 + Real.pi) ^ 2 / 4 + t ^ 2 / 64)
    fun_prop

/-- The square root in the first branch: it is at least `(4 - π) / 2`, less than
`(4 - π) / 2 + 1 / 2` for `0 ≤ t ≤ 1`, and its square is the radicand. -/
theorem sqrt_halfTurnBranch_zero (t : ℝ) :
    (4 - Real.pi) / 2 ≤ Real.sqrt ((4 - Real.pi) ^ 2 / 4 + t ^ 2 / 16) ∧
      Real.sqrt ((4 - Real.pi) ^ 2 / 4 + t ^ 2 / 16) ^ 2 = (4 - Real.pi) ^ 2 / 4 + t ^ 2 / 16 :=
  ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t]), Real.sq_sqrt (by positivity)⟩

/-- The square root in the second branch: it is at least `(4 + π) / 2`, and its square is the
radicand. -/
theorem sqrt_halfTurnBranch_one (t : ℝ) :
    (4 + Real.pi) / 2 ≤ Real.sqrt ((4 + Real.pi) ^ 2 / 4 + t ^ 2 / 64) ∧
      Real.sqrt ((4 + Real.pi) ^ 2 / 4 + t ^ 2 / 64) ^ 2 = (4 + Real.pi) ^ 2 / 4 + t ^ 2 / 64 :=
  ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t]), Real.sq_sqrt (by positivity)⟩

/-- The first branch lies in `(-1/2, 0]` and is a root of `λ² - (4 - π) λ - t²/16`. -/
theorem halfTurnBranch_zero_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    -1 / 2 < halfTurnBranch t 0 ∧ halfTurnBranch t 0 ≤ 0 ∧
      halfTurnBranch t 0 ^ 2 - (4 - Real.pi) * halfTurnBranch t 0 = t ^ 2 / 16 := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨h1, h2⟩ := sqrt_halfTurnBranch_zero t
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  rw [halfTurnBranch_apply_zero]
  set s := Real.sqrt ((4 - Real.pi) ^ 2 / 4 + t ^ 2 / 16) with hs
  refine ⟨?_, by linarith, by nlinarith⟩
  by_contra hcon
  have h3 : (4 - Real.pi) / 2 + 1 / 2 ≤ s := by linarith
  nlinarith

/-- The second branch lies in `[0, 1/2)` and is a root of `λ² + (4 + π) λ - t²/64`. -/
theorem halfTurnBranch_one_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ halfTurnBranch t 1 ∧ halfTurnBranch t 1 < 1 / 2 ∧
      halfTurnBranch t 1 ^ 2 + (4 + Real.pi) * halfTurnBranch t 1 = t ^ 2 / 64 := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨h1, h2⟩ := sqrt_halfTurnBranch_one t
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  rw [halfTurnBranch_apply_one]
  set s := Real.sqrt ((4 + Real.pi) ^ 2 / 4 + t ^ 2 / 64) with hs
  refine ⟨by linarith, ?_, by nlinarith⟩
  by_contra hcon
  have h3 : (4 + Real.pi) / 2 + 1 / 2 ≤ s := by linarith
  nlinarith

/-- The branches stay in the open window. -/
theorem abs_halfTurnBranch_lt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    |halfTurnBranch t i| < 1 / 2 := by
  rw [abs_lt]
  fin_cases i
  · obtain ⟨h1, h2, -⟩ := halfTurnBranch_zero_mem ht
    exact ⟨by simpa using by linarith, by simpa using by linarith⟩
  · obtain ⟨h1, h2, -⟩ := halfTurnBranch_one_mem ht
    exact ⟨by simpa using by linarith, by simpa using h2⟩

/-- Both branches start at zero. -/
theorem halfTurnBranch_zero (i : Fin 2) : halfTurnBranch 0 i = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hπ2 := Real.pi_lt_d2
  fin_cases i
  · obtain ⟨h1, h2, h3⟩ := halfTurnBranch_zero_mem h0
    show halfTurnBranch 0 0 = 0
    have h4 : halfTurnBranch 0 0 * (halfTurnBranch 0 0 - (4 - Real.pi)) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact h5
    · linarith
  · obtain ⟨h1, h2, h3⟩ := halfTurnBranch_one_mem h0
    show halfTurnBranch 0 1 = 0
    have h4 : halfTurnBranch 0 1 * (halfTurnBranch 0 1 + (4 + Real.pi)) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact h5
    · linarith [Real.pi_pos]

/-- The first branch is negative at `t = 1`. -/
theorem halfTurnBranch_one_zero_neg : halfTurnBranch 1 0 < 0 := by
  obtain ⟨h1, h2, h3⟩ := halfTurnBranch_zero_mem (t := 1) ⟨zero_le_one, le_refl _⟩
  rcases h2.lt_or_eq with h | h
  · exact h
  · rw [h] at h3
    norm_num at h3

/-- The second branch is non-negative at `t = 1`. -/
theorem halfTurnBranch_one_one_nonneg : 0 ≤ halfTurnBranch 1 1 := by
  have h := halfTurnBranch_one_mem (t := 1) ⟨zero_le_one, le_refl _⟩
  exact h.1

/-- The map onto the eigenvectors is injective. -/
theorem halfTurnKernelMap_injective {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.Injective (halfTurnKernelMap t) := by
  intro x y h
  have hπ2 := Real.pi_lt_d2
  obtain ⟨-, h0, -⟩ := halfTurnBranch_zero_mem ht
  obtain ⟨h1, -, -⟩ := halfTurnBranch_one_mem ht
  have hf : x 0 * (halfTurnBranch t 0 - (4 - Real.pi)) =
      y 0 * (halfTurnBranch t 0 - (4 - Real.pi)) :=
    congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.2) h
  have hb : x 1 * (halfTurnBranch t 1 + (4 + Real.pi)) =
      y 1 * (halfTurnBranch t 1 + (4 + Real.pi)) :=
    congrFun (congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.1) h) 0
  funext i
  fin_cases i
  · exact mul_right_cancel₀ (by linarith : halfTurnBranch t 0 - (4 - Real.pi) ≠ 0) hf
  · exact mul_right_cancel₀ (by linarith [Real.pi_pos] :
      halfTurnBranch t 1 + (4 + Real.pi) ≠ 0) hb

/-- A symmetric block `[[a, e], [e, b]]` whose shift by `μ` has non-zero determinant has no
eigenvector for `μ`. -/
theorem eq_zero_of_block_eq {a b e μ x y : ℝ} (h1 : a * x + e * y = μ * x)
    (h2 : e * x + b * y = μ * y) (hdet : (a - μ) * (b - μ) - e ^ 2 ≠ 0) (hb : b - μ ≠ 0) :
    x = 0 ∧ y = 0 := by
  have hx : ((a - μ) * (b - μ) - e ^ 2) * x = 0 := by
    linear_combination (b - μ) * h1 - e * h2
  have hx0 : x = 0 := (mul_eq_zero.1 hx).resolve_left hdet
  subst hx0
  have hy : (b - μ) * y = 0 := by linear_combination h2
  exact ⟨rfl, (mul_eq_zero.1 hy).resolve_left hb⟩

/-- The eigenvectors for `μ` of a symmetric block `[[a, e], [e, 0]]`, for a root `l` of
`l² - a l = e²` whose companion root `a - l` is not `μ`: either `l = μ` or the second
coordinate vanishes, and the vector is a multiple of `(e, l - a)`. -/
theorem block_eq_smul {a e μ l x y : ℝ} (h1 : a * x + e * y = μ * x) (h2 : e * x = μ * y)
    (hl : l ^ 2 - a * l = e ^ 2) (hother : μ - (a - l) ≠ 0) (ha : a - μ ≠ 0) :
    (l - μ) * y = 0 ∧ x * (l - a) = e * y := by
  have h3 : (μ - (a - l)) * ((l - μ) * y) = 0 := by
    linear_combination e * h1 - (a - μ) * h2 + y * hl
  have h4 : (l - μ) * y = 0 := (mul_eq_zero.1 h3).resolve_left hother
  refine ⟨h4, ?_⟩
  rcases mul_eq_zero.1 h4 with h5 | h5
  · have h6 : l = μ := by linarith
    subst h6
    linear_combination -h1
  · subst h5
    have h6 : (a - μ) * x = 0 := by linear_combination h1
    rw [(mul_eq_zero.1 h6).resolve_left ha]
    ring

/-- **The eigenvectors of the model in the window.**  For `0 ≤ t ≤ 1` and `|μ| ≤ 1/2` the
solutions of `N_t p = μ p` are the combinations of the two eigenvectors whose branch is `μ`. -/
theorem halfTurnModel_eq_smul_iff {t μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hμ : |μ| ≤ 1 / 2)
    (p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    halfTurnModel t p = μ • p ↔
      ∃ x : Fin 2 → ℝ, (∀ i, halfTurnBranch t i * x i = μ * x i) ∧ halfTurnKernelMap t x = p := by
  obtain ⟨hμ0, hμ1⟩ := abs_le.1 hμ
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  obtain ⟨hl0, hl0', hr0⟩ := halfTurnBranch_zero_mem ht
  obtain ⟨hl1, hl1', hr1⟩ := halfTurnBranch_one_mem ht
  obtain ⟨ht0, ht1⟩ := ht
  have hne0 : halfTurnBranch t 0 - (4 - Real.pi) ≠ 0 := by linarith
  have hne1 : halfTurnBranch t 1 + (4 + Real.pi) ≠ 0 := by linarith
  constructor
  · intro h
    -- the eight coordinates of the equation
    have e1 : (4 - Real.pi) * p.1.re + t / 8 * p.2.1 1 = μ * p.1.re :=
      congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.re) h
    have e2 : (-4 - Real.pi) * p.1.imI + t / 8 * p.2.1 2 = μ * p.1.imI :=
      congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.imI) h
    have e3 : (4 - Real.pi) * p.1.imJ + t / 4 * p.2.2 = μ * p.1.imJ :=
      congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.imJ) h
    have e4 : (-4 - Real.pi) * p.1.imK - t / 8 * p.2.1 0 = μ * p.1.imK :=
      congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.imK) h
    have e5 : -(t / 8) * p.1.imK = μ * p.2.1 0 :=
      congrFun (congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.1) h) 0
    have e6 : t / 8 * p.1.re + 2 * Real.pi * p.2.1 1 = μ * p.2.1 1 :=
      congrFun (congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.1) h) 1
    have e7 : t / 8 * p.1.imI + 2 * Real.pi * p.2.1 2 = μ * p.2.1 2 :=
      congrFun (congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.1) h) 2
    have e8 : t / 4 * p.1.imJ = μ * p.2.2 :=
      congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.2) h
    -- the first two blocks are invertible
    obtain ⟨hre, hb1⟩ := eq_zero_of_block_eq e1 e6
      (by nlinarith : (4 - Real.pi - μ) * (2 * Real.pi - μ) - (t / 8) ^ 2 ≠ 0)
      (by linarith : 2 * Real.pi - μ ≠ 0)
    obtain ⟨him, hb2⟩ := eq_zero_of_block_eq e2 e7
      (by nlinarith : (-4 - Real.pi - μ) * (2 * Real.pi - μ) - (t / 8) ^ 2 ≠ 0)
      (by linarith : 2 * Real.pi - μ ≠ 0)
    -- the last two blocks
    obtain ⟨hj1, hj2⟩ := block_eq_smul (l := halfTurnBranch t 0) e3 e8
      (by linear_combination hr0) (by linarith) (by linarith)
    obtain ⟨hk1, hk2⟩ := block_eq_smul (a := -4 - Real.pi) (e := -(t / 8))
      (l := halfTurnBranch t 1) (x := p.1.imK) (y := p.2.1 0) (by linear_combination e4) e5
      (by linear_combination hr1) (by linarith) (by linarith)
    refine ⟨![p.2.2 / (halfTurnBranch t 0 - (4 - Real.pi)),
      p.2.1 0 / (halfTurnBranch t 1 + (4 + Real.pi))], fun i => ?_, ?_⟩
    · fin_cases i
      · show halfTurnBranch t 0 * (p.2.2 / (halfTurnBranch t 0 - (4 - Real.pi))) =
          μ * (p.2.2 / (halfTurnBranch t 0 - (4 - Real.pi)))
        rw [← mul_div_assoc, ← mul_div_assoc]
        congr 1
        linear_combination hj1
      · show halfTurnBranch t 1 * (p.2.1 0 / (halfTurnBranch t 1 + (4 + Real.pi))) =
          μ * (p.2.1 0 / (halfTurnBranch t 1 + (4 + Real.pi)))
        rw [← mul_div_assoc, ← mul_div_assoc]
        congr 1
        linear_combination hk1
    · refine Prod.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Prod.ext (funext fun i => ?_) ?_)
      · show (0 : ℝ) = p.1.re
        exact hre.symm
      · show (0 : ℝ) = p.1.imI
        exact him.symm
      · show p.2.2 / (halfTurnBranch t 0 - (4 - Real.pi)) * (t / 4) = p.1.imJ
        rw [div_mul_eq_mul_div, div_eq_iff hne0]
        linear_combination -hj2
      · show -(p.2.1 0 / (halfTurnBranch t 1 + (4 + Real.pi)) * (t / 8)) = p.1.imK
        rw [div_mul_eq_mul_div, ← neg_div, div_eq_iff hne1]
        linear_combination -hk2
      · fin_cases i
        · show p.2.1 0 / (halfTurnBranch t 1 + (4 + Real.pi)) *
            (halfTurnBranch t 1 + (4 + Real.pi)) = p.2.1 0
          exact div_mul_cancel₀ _ hne1
        · show (0 : ℝ) = p.2.1 1
          exact hb1.symm
        · show (0 : ℝ) = p.2.1 2
          exact hb2.symm
      · show p.2.2 / (halfTurnBranch t 0 - (4 - Real.pi)) *
          (halfTurnBranch t 0 - (4 - Real.pi)) = p.2.2
        exact div_mul_cancel₀ _ hne0
  · rintro ⟨x, hx, rfl⟩
    have hx0 := hx 0
    have hx1 := hx 1
    refine Prod.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Prod.ext (funext fun i => ?_) ?_)
    · show (4 - Real.pi) * 0 + t / 8 * 0 = μ * 0
      ring
    · show (-4 - Real.pi) * 0 + t / 8 * 0 = μ * 0
      ring
    · show (4 - Real.pi) * (x 0 * (t / 4)) + t / 4 * (x 0 * (halfTurnBranch t 0 - (4 - Real.pi)))
        = μ * (x 0 * (t / 4))
      linear_combination t / 4 * hx0
    · show (-4 - Real.pi) * -(x 1 * (t / 8)) -
          t / 8 * (x 1 * (halfTurnBranch t 1 + (4 + Real.pi))) = μ * -(x 1 * (t / 8))
      linear_combination -(t / 8) * hx1
    · fin_cases i
      · show -(t / 8) * -(x 1 * (t / 8)) = μ * (x 1 * (halfTurnBranch t 1 + (4 + Real.pi)))
        linear_combination (halfTurnBranch t 1 + (4 + Real.pi)) * hx1 - x 1 * hr1
      · show t / 8 * 0 + 2 * Real.pi * 0 = μ * 0
        ring
      · show t / 8 * 0 + 2 * Real.pi * 0 = μ * 0
        ring
    · show t / 4 * (x 0 * (t / 4)) = μ * (x 0 * (halfTurnBranch t 0 - (4 - Real.pi)))
      linear_combination (halfTurnBranch t 0 - (4 - Real.pi)) * hx0 - x 0 * hr0

end SeibergWitten
