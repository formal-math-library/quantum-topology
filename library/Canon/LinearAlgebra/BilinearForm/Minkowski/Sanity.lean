import Canon.AlgebraicTopology.TQFT.SymmetryType.Minkowski
import Canon.Geometry.Hyperbolic.ThickThin
import Canon.LinearAlgebra.BilinearForm.Minkowski
import Canon.LinearAlgebra.CliffordAlgebra.Lorentz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace MinkowskiSpace

section Form

/-- The form in coordinates: `⟨v, w⟩ = v₀ w₀ - ∑_{i ≥ 1} vᵢ wᵢ`. -/
theorem form_apply (n : ℕ) (v w : Fin n → ℝ) :
    form n v w = ∑ i : Fin n, (if (i : ℕ) = 0 then 1 else -1) * (v i * w i) := by
  simp only [form, Matrix.toBilin'_apply', Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `⟨e₀, e₀⟩ = 1`. -/
theorem form_single_zero (n : ℕ) :
    form (n + 1) (Pi.single 0 1) (Pi.single 0 1) = 1 := by
  simp [form]

/-- `⟨eᵢ, eᵢ⟩ = -1` for `i ≥ 1`. -/
theorem form_single_succ (n : ℕ) (i : Fin n) :
    form (n + 1) (Pi.single i.succ 1) (Pi.single i.succ 1) = -1 := by
  simp [form]

/-- `⟨e_μ, e_ν⟩ = 0` for `μ ≠ ν`. -/
theorem form_single_of_ne (n : ℕ) {μ ν : Fin n} (h : μ ≠ ν) :
    form n (Pi.single μ 1) (Pi.single ν 1) = 0 := by
  simp [form, Matrix.diagonal_apply_ne _ h]

/-- In `ℝ^{1,1}`: `⟨v, w⟩ = v₀ w₀ - v₁ w₁`. -/
theorem form_two (v w : Fin 2 → ℝ) : form 2 v w = v 0 * w 0 - v 1 * w 1 := by
  rw [form_apply, Fin.sum_univ_two]
  simp
  ring

/-- In `ℝ^{1,3}`: `⟨v, w⟩ = v₀ w₀ - v₁ w₁ - v₂ w₂ - v₃ w₃`. -/
theorem form_four (v w : Fin 4 → ℝ) :
    form 4 v w = v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3 := by
  rw [form_apply, Fin.sum_univ_four]
  simp
  ring

/-- In general `⟨v, w⟩ = v₀ w₀ - ∑ᵢ vᵢ₊₁ wᵢ₊₁`. -/
theorem form_succ (n : ℕ) (v w : Fin (n + 1) → ℝ) :
    form (n + 1) v w = v 0 * w 0 - ∑ i : Fin n, v i.succ * w i.succ := by
  rw [form_apply, Fin.sum_univ_succ]
  simp [Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The form is symmetric. -/
theorem form_isSymm (n : ℕ) : (form n).IsSymm :=
  ⟨fun v w => by
    rw [form_apply, form_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]⟩

/-- The form is determined by its values on the standard basis: a bilinear form on `ℝⁿ⁺¹` with
`⟨e₀, e₀⟩ = 1`, `⟨eᵢ, eᵢ⟩ = -1` for `i ≥ 1` and `⟨e_μ, e_ν⟩ = 0` for `μ ≠ ν` is the form of
Minkowski space. -/
theorem eq_form_of_single (n : ℕ) (B : LinearMap.BilinForm ℝ (Fin (n + 1) → ℝ))
    (h₀ : B (Pi.single 0 1) (Pi.single 0 1) = 1)
    (h₁ : ∀ i : Fin n, B (Pi.single i.succ 1) (Pi.single i.succ 1) = -1)
    (h₂ : ∀ μ ν : Fin (n + 1), μ ≠ ν → B (Pi.single μ 1) (Pi.single ν 1) = 0) :
    B = form (n + 1) := by
  rw [form, ← Matrix.toBilin'_toMatrix' B]
  congr 1
  ext μ ν
  rw [LinearMap.BilinForm.toMatrix'_apply]
  by_cases h : μ = ν
  · subst h
    rw [Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun i => ?_) μ
    · simpa using h₀
    · simpa using h₁ i
  · rw [Matrix.diagonal_apply_ne _ h]
    exact h₂ μ ν h

/-- The form is non-degenerate: `⟨v, eᵢ⟩ = ± vᵢ`. -/
theorem form_nondegenerate (n : ℕ) : (form n).Nondegenerate := by
  have key : ∀ v : Fin n → ℝ, (∀ w, form n v w = 0) → v = 0 := by
    intro v hv
    funext i
    have h := hv (Pi.single i 1)
    rw [form_apply, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => absurd (Finset.mem_univ i) h)] at h
    by_cases hi : (i : ℕ) = 0 <;> simpa [hi] using h
  exact ⟨key, fun w hw => key w fun v => by rw [(form_isSymm n).eq]; exact hw v⟩

/-- The vector `e₀ + e₁` of `ℝ^{1,1}` is light-like: it is non-zero of square `0`. -/
theorem form_two_lightlike : form 2 ![1, 1] ![1, 1] = 0 := by
  rw [form_two]
  simp

/-- The form is indefinite: neither `⟨v, v⟩ ≥ 0` for all `v` nor `⟨v, v⟩ ≤ 0` for all `v`. -/
theorem form_two_indefinite :
    (¬ ∀ v : Fin 2 → ℝ, 0 ≤ form 2 v v) ∧ ¬ ∀ v : Fin 2 → ℝ, form 2 v v ≤ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h ![0, 1]
    rw [form_two] at this
    norm_num at this
  · have := h ![1, 0]
    rw [form_two] at this
    norm_num at this

/-- Lorentz signature: the form is negative definite on the hyperplane `v₀ = 0` spanned by
`e₁, …, e_{n-1}`, and positive on `e₀`. -/
theorem form_self_neg_of_zero (n : ℕ) (v : Fin (n + 1) → ℝ) (h₀ : v 0 = 0) (hv : v ≠ 0) :
    form (n + 1) v v < 0 := by
  rw [form_succ, h₀, mul_zero, zero_sub, neg_lt_zero]
  obtain ⟨j, hj⟩ : ∃ j : Fin n, v j.succ ≠ 0 := by
    by_contra hcon
    exact hv (funext fun i => Fin.cases h₀ (fun j => not_not.mp fun hj => hcon ⟨j, hj⟩) i)
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩

/-- The quadratic form of Minkowski space is `Lorentz.minkowskiForm`, the weighted sum of squares
`v₀² - v₁² - ⋯`. -/
theorem toQuadraticMap_form (n : ℕ) :
    (form n).toQuadraticMap = Lorentz.minkowskiForm n := by
  ext v
  rw [LinearMap.BilinMap.toQuadraticMap_apply, form_apply, Lorentz.minkowskiForm,
    QuadraticMap.weightedSumSquares_apply]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- The form is the pairing `Minkowski.pairing` beneath the Lorentz group of the symmetry
types. -/
theorem form_eq_pairing (n : ℕ) : form n = Minkowski.pairing n :=
  rfl

/-- The hyperboloid model uses the opposite sign convention `-v₀ w₀ + ∑ vᵢ wᵢ`. -/
theorem form_eq_neg_hyperboloid (n : ℕ) (v w : Fin (n + 1) → ℝ) :
    form (n + 1) v w = -Hyperboloid.minkowskiForm v w := by
  rw [form_succ, Hyperboloid.minkowskiForm]
  ring

end Form

section OrthogonalGroup

/-- A linear automorphism is an isometry as soon as it preserves squares `⟨v, v⟩`, by
polarisation. -/
theorem mem_orthogonalGroup_iff_self (n : ℕ) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    A ∈ orthogonalGroup n ↔ ∀ v, form n (A v) (A v) = form n v v := by
  refine ⟨fun h v => h v v, fun h v w => ?_⟩
  have h₁ := h (v + w)
  have h₂ := h v
  have h₃ := h w
  simp only [map_add, LinearMap.add_apply] at h₁
  rw [(form_isSymm n).eq (A w) (A v), (form_isSymm n).eq w v] at h₁
  linarith

/-- `O_{1,n-1}` is the isometry group `Lorentz.orthogonalGroup` of the quadratic form. -/
theorem orthogonalGroup_eq_lorentz (n : ℕ) : orthogonalGroup n = Lorentz.orthogonalGroup n := by
  ext A
  rw [mem_orthogonalGroup_iff_self, Lorentz.orthogonalGroup, ← toQuadraticMap_form]
  rfl

/-- The central symmetry `v ↦ -v` is an isometry. -/
theorem neg_mem_orthogonalGroup (n : ℕ) : LinearEquiv.neg ℝ ∈ orthogonalGroup n := by
  intro v w
  simp

/-- The Lorentz boost of rapidity `t` in `ℝ^{1,1}`, with matrix
`[[cosh t, sinh t], [sinh t, cosh t]]`. -/
noncomputable def boost (t : ℝ) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin' !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t])
    (Matrix.toLin' !![Real.cosh t, -Real.sinh t; -Real.sinh t, Real.cosh t])
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination Real.cosh_sq t
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination Real.cosh_sq t)
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination Real.cosh_sq t
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination Real.cosh_sq t)

/-- The boost sends `e₀` to `(cosh t, sinh t)`. -/
theorem boost_single_zero (t : ℝ) : boost t (Pi.single 0 1) = ![Real.cosh t, Real.sinh t] := by
  ext i
  fin_cases i <;> simp [boost, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Lorentz boosts are isometries of `ℝ^{1,1}`, by `cosh² t - sinh² t = 1`. -/
theorem boost_mem_orthogonalGroup (t : ℝ) : boost t ∈ orthogonalGroup 2 := by
  intro v w
  rw [form_two, form_two]
  simp only [boost, LinearEquiv.coe_ofLinearMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (v 0 * w 0 - v 1 * w 1) * Real.cosh_sq t

/-- The exchange of `e₀` and `e₁` is not an isometry of `ℝ^{1,1}`: it changes the sign of the
form. -/
theorem funCongrLeft_swap_notMem_orthogonalGroup :
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1) ∉ orthogonalGroup 2 := by
  intro h
  have h' := h (Pi.single 0 1) (Pi.single 0 1)
  rw [form_two, form_two] at h'
  simp [LinearMap.funLeft] at h'
  norm_num at h'

/-- The exchange of the space-like vectors `e₁` and `e₂` is an isometry of `ℝ^{1,2}`. -/
theorem funCongrLeft_swap_mem_orthogonalGroup :
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (1 : Fin 3) 2) ∈ orthogonalGroup 3 := by
  intro v w
  have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  rw [form_succ, form_succ, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [LinearMap.funLeft, h0]
  ring

/-- A homothety of ratio `2` is not an isometry of `ℝ^{1,0}`. -/
theorem smul_two_notMem_orthogonalGroup :
    LinearEquiv.smulOfUnit (Units.mk0 (2 : ℝ) two_ne_zero) ∉ orthogonalGroup 1 := by
  intro h
  have h' := h (Pi.single 0 1) (Pi.single 0 1)
  rw [form_apply, form_apply] at h'
  simp [LinearEquiv.smulOfUnit, Units.smul_def] at h'
  norm_num at h'

end OrthogonalGroup

end MinkowskiSpace
