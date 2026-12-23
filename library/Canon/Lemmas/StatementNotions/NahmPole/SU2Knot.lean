/-
The closed form of the model knot solutions of SU(2).
-/
import Canon.Gauge.NahmPole
import Canon.Lemmas.Gauge.NahmPole.StarFrame
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Torus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The model knot solutions of `SU(2)`

With `R² = (x¹)² + (x²)² + y²`, `ζ = x¹ + i x²` and
`P = (a (R + y) ^ (m + 1) - (R - y) ^ (m + 1) / a) / (2 (m + 1))` the potential `log P · t₀` and
the coefficient `ζ ^ m / P` of `t₁ - i t₂` give a solution of the Kapustin–Witten equations for
`y > 0`; for `a = 1` it has the Nahm pole off the axis.
-/

noncomputable section

namespace KapustinWitten.SU2Knot

open Set Filter SU2Rep
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On the flat metric the star is `½ ∑ ε f`. -/
theorem starTwo_flat (f : Fin 4 → Fin 4 → Matrix n n ℂ) (a b : Fin 4) :
    starTwo 1 f a b = (1 / 2 : ℝ) • ∑ c, ∑ d, leviCivita ![a, b, c, d] • f c d := by
  simp [starTwo, Matrix.one_apply]

/-- The first flat equation is skew in its indices. -/
theorem jetEquations_flat_skew (A φ : OneJet (Matrix n n ℂ)) :
    (∀ a b, (jetEquations 1 0 A φ).1 a b = -(jetEquations 1 0 A φ).1 b a) ∧
      ∀ a, (jetEquations 1 0 A φ).1 a a = 0 := by
  have h : ∀ a b c d, leviCivita ![a, b, c, d] = -leviCivita ![b, a, c, d] := fun a b c d => by
    simp only [leviCivita_eq]; ring
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · simp only [jetEquations, starTwo_flat, h a b, neg_smul, Finset.sum_neg_distrib, smul_neg]
    abel
  · have h0 : ∀ c d, leviCivita ![a, a, c, d] = 0 := fun c d => by linarith [h a a c d]
    simp [jetEquations, starTwo_flat, h0]

/-! ### The ansatz for `SU(2)` -/

/-- The fields of a potential `q t₀` and a coefficient `w` of `t₁ - i t₂`, from their jets. -/
def su2KnotJet (dq : Fin 4 → ℝ) (ddq : Fin 4 → Fin 4 → ℝ) (w : ℂ) (dw : Fin 4 → ℂ) :
    OneJet (Matrix (Fin 2) (Fin 2) ℂ) × OneJet (Matrix (Fin 2) (Fin 2) ℂ) :=
  ((![0, su2Mat (dq 2 / 2) 0 0, su2Mat (-dq 1 / 2) 0 0, 0],
      fun μ => ![0, su2Mat (ddq μ 2 / 2) 0 0, su2Mat (-ddq μ 1 / 2) 0 0, 0]),
    (![su2Mat (dq 3 / 2) 0 0, su2Mat 0 (w.re / 2) (w.im / 2), su2Mat 0 (-w.im / 2) (w.re / 2), 0],
      fun μ => ![su2Mat (ddq μ 3 / 2) 0 0, su2Mat 0 ((dw μ).re / 2) ((dw μ).im / 2),
        su2Mat 0 (-(dw μ).im / 2) ((dw μ).re / 2), 0]))

-- six matrix equations, each checked entry by entry
set_option maxHeartbeats 800000 in
/-- The equations of the ansatz reduce to one equation, of Laplace type. -/
theorem jetEquations_su2KnotJet (dq : Fin 4 → ℝ) (ddq : Fin 4 → Fin 4 → ℝ) (w : ℂ)
    (dw : Fin 4 → ℂ) (h0 : dw 0 = 0 ∧ ∀ μ, ddq 0 μ = 0) (hs : ∀ μ ν, ddq μ ν = ddq ν μ)
    (h3 : dw 3 = -(dq 3 : ℂ) * w)
    (hh : dw 1 + Complex.I * dw 2 = -((dq 1 : ℂ) + Complex.I * dq 2) * w)
    (hl : ddq 1 1 + ddq 2 2 + ddq 3 3 = -(w.re ^ 2 + w.im ^ 2)) :
    jetEquations 1 0 (su2KnotJet dq ddq w dw).1 (su2KnotJet dq ddq w dw).2 = 0 := by
  obtain ⟨h0, h0q⟩ := h0
  have hh1 := congrArg Complex.re hh
  have hh2 := congrArg Complex.im hh
  simp at hh1 hh2
  have h31 : (dw 3).re = -(dq 3) * w.re := by rw [h3]; simp
  have h32 : (dw 3).im = -(dq 3) * w.im := by rw [h3]; simp
  have s10 := h0q 1; have s20 := h0q 2; have s30 := h0q 3
  have t10 := (hs 1 0).trans s10; have t20 := (hs 2 0).trans s20; have t30 := (hs 3 0).trans s30
  set J := su2KnotJet dq ddq w dw with hJ
  have six : (jetEquations 1 0 J.1 J.2).1 0 1 = 0 ∧ (jetEquations 1 0 J.1 J.2).1 0 2 = 0 ∧
      (jetEquations 1 0 J.1 J.2).1 0 3 = 0 ∧ (jetEquations 1 0 J.1 J.2).1 1 2 = 0 ∧
      (jetEquations 1 0 J.1 J.2).1 1 3 = 0 ∧ (jetEquations 1 0 J.1 J.2).1 2 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hJ, jetEquations, su2KnotJet, starTwo_flat, leviCivita_eq,
        Fin.sum_univ_four, Gauge.su2Mat_commutator, Matrix.cons_val, Fin.isValue] <;>
      norm_num <;>
      simp only [su2Mat, h0q, hs 3 1, hs 3 2, h0, Complex.zero_re, Complex.zero_im] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Complex.ext_iff, h31, h32] <;> (try constructor) <;> linarith
  have skew := jetEquations_flat_skew J.1 J.2
  refine Prod.ext (funext fun a => funext fun b => ?_) ?_
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := six
    fin_cases a <;> fin_cases b
    exacts [skew.2 0, e1, e2, e3, by rw [skew.1]; exact neg_eq_zero.2 e1, skew.2 1, e4, e5,
      by rw [skew.1]; exact neg_eq_zero.2 e2, by rw [skew.1]; exact neg_eq_zero.2 e4, skew.2 2, e6,
      by rw [skew.1]; exact neg_eq_zero.2 e3, by rw [skew.1]; exact neg_eq_zero.2 e5,
      by rw [skew.1]; exact neg_eq_zero.2 e6, skew.2 3]
  · simp [hJ, jetEquations, divergence, su2KnotJet, Fin.sum_univ_four, Matrix.one_apply,
      Gauge.su2Mat_commutator, h0q]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, Complex.ext_iff] <;>
      (try constructor) <;> linarith

/-- The distance to the origin of the plane transverse to the knot. -/
def knotR (z : Coord) : ℝ := Real.sqrt (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)

/-- The differential of `R`. -/
def dR (z : Coord) : Fin 4 → ℝ := ![0, z 1 / knotR z, z 2 / knotR z, z 3 / knotR z]

/-- The second differential of `R`. -/
def ddR (z : Coord) (μ ν : Fin 4) : ℝ :=
  ((if μ = ν ∧ μ ≠ 0 then 1 else 0) - dR z μ * dR z ν) / knotR z

/-- The unit vector of `y`. -/
def ey : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- A covector as a map. -/
def covector (g : Fin 4 → ℝ) : Coord →L[ℝ] ℝ :=
  ∑ μ, g μ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ

theorem covector_apply (g : Fin 4 → ℝ) (μ : Fin 4) : covector g (Pi.single μ 1) = g μ := by
  simp [covector, Pi.single_apply]

theorem clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L L' : Coord →L[ℝ] E}
    (h : ∀ μ, L (Pi.single μ 1) = L' (Pi.single μ 1)) : L = L' := by
  refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun μ => LinearMap.ext_ring ?_)
  simpa using h μ

theorem knotR_sq (z : Coord) : knotR z ^ 2 = z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem knotR_pos {z : Coord} (hz : 0 < z 3) : 0 < knotR z := Real.sqrt_pos.2 (by positivity)

theorem abs_y_le (z : Coord) : |z 3| ≤ knotR z :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)])

theorem hasFDerivAt_knotR {z : Coord} (hz : 0 < z 3) :
    HasFDerivAt knotR (covector (dR z)) z := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 1 z).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 2 z).pow 2)).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).pow 2)).sqrt
      (show z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≠ 0 by positivity)
  refine h.congr_fderiv (clm_ext fun μ => ?_)
  rw [covector_apply]
  fin_cases μ <;> simp [dR, knotR] <;> field_simp

theorem hasFDerivAt_dR {z : Coord} (hz : 0 < z 3) (ν : Fin 4) :
    HasFDerivAt (fun v => dR v ν) (covector fun μ => ddR z μ ν) z := by
  have hR := (knotR_pos hz).ne'
  have key : ∀ a : Fin 4, a ≠ 0 → HasFDerivAt (fun v : Coord => v a / knotR v)
      (covector fun μ => ((if μ = a ∧ μ ≠ 0 then 1 else 0) - dR z μ * (z a / knotR z)) / knotR z)
      z := by
    intro a ha
    have hi := ((hasDerivAt_inv hR).comp_hasFDerivAt z (hasFDerivAt_knotR hz))
    refine (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) a z).mul hi).congr_fderiv
      (clm_ext fun μ => ?_)).congr_of_eventuallyEq 
        (Eventually.of_forall fun v => div_eq_mul_inv _ _)
    rw [covector_apply]
    simp [covector_apply, Pi.single_apply]
    by_cases h : μ = a
    · subst h; simp [ha]; field_simp; ring
    · simp [h, Ne.symm h]; field_simp
  fin_cases ν
  · refine (hasFDerivAt_const (0 : ℝ) z).congr_fderiv (clm_ext fun μ => ?_)
    rw [covector_apply]
    fin_cases μ <;> simp [ddR, dR]
  · simpa [ddR, dR] using key 1 (by decide)
  · simpa [ddR, dR] using key 2 (by decide)
  · simpa [ddR, dR] using key 3 (by decide)

/-- The exponential of the potential, `(a (R + y) ^ (m + 1) - (R - y) ^ (m + 1) / a) / (2 (m + 1))`;
the model solution is the one with `a = 1`. -/
def knotP (a : ℝ) (m : ℕ) (z : Coord) : ℝ :=
  (a * (knotR z + z 3) ^ (m + 1) - a⁻¹ * (knotR z - z 3) ^ (m + 1)) / (2 * (m + 1))

/-- Its differential. -/
def dP (a : ℝ) (m : ℕ) (z : Coord) (μ : Fin 4) : ℝ :=
  (a * ((knotR z + z 3) ^ m * (dR z μ + ey μ)) -
    a⁻¹ * ((knotR z - z 3) ^ m * (dR z μ - ey μ))) / 2

/-- Its second differential. -/
def ddP (a : ℝ) (m : ℕ) (z : Coord) (μ ν : Fin 4) : ℝ :=
  (a * (m * (knotR z + z 3) ^ (m - 1) * (dR z μ + ey μ) * (dR z ν + ey ν) +
      (knotR z + z 3) ^ m * ddR z μ ν) -
    a⁻¹ * (m * (knotR z - z 3) ^ (m - 1) * (dR z μ - ey μ) * (dR z ν - ey ν) +
      (knotR z - z 3) ^ m * ddR z μ ν)) / 2

theorem hasFDerivAt_y (z : Coord) : HasFDerivAt (fun v : Coord => v 3) (covector ey) z :=
  (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).congr_fderiv
    (clm_ext fun μ => by rw [covector_apply]; fin_cases μ <;> simp [ey])

theorem hasFDerivAt_knotP (a : ℝ) (ha : 1 ≤ a) (m : ℕ) {z : Coord} (hz : 0 < z 3) :
    HasFDerivAt (knotP a m) (covector (dP a m z)) z := by
  have h := (((((hasFDerivAt_knotR hz).add (hasFDerivAt_y z)).pow (m + 1)).const_mul a).sub
    ((((hasFDerivAt_knotR hz).sub (hasFDerivAt_y z)).pow (m + 1)).const_mul a⁻¹)).mul_const
      (2 * ((m : ℝ) + 1))⁻¹
  refine (h.congr_fderiv (clm_ext fun μ => ?_)).congr_of_eventuallyEq
    (Eventually.of_forall fun v => div_eq_mul_inv _ _)
  rw [covector_apply]
  simp [covector_apply, dP]
  field_simp
  try ring

theorem hasFDerivAt_dP (a : ℝ) (_ha : 1 ≤ a) (m : ℕ) {z : Coord} (hz : 0 < z 3) (ν : Fin 4) :
    HasFDerivAt (fun v => dP a m v ν) (covector fun μ => ddP a m z μ ν) z := by
  have h := ((((((hasFDerivAt_knotR hz).add (hasFDerivAt_y z)).pow m).mul
    ((hasFDerivAt_dR hz ν).add_const (ey ν))).const_mul a).sub
    (((((hasFDerivAt_knotR hz).sub (hasFDerivAt_y z)).pow m).mul
    ((hasFDerivAt_dR hz ν).sub_const (ey ν))).const_mul a⁻¹)).mul_const (2 : ℝ)⁻¹
  refine (h.congr_fderiv (clm_ext fun μ => ?_)).congr_of_eventuallyEq
    (Eventually.of_forall fun v => div_eq_mul_inv _ _)
  rw [covector_apply]
  simp [covector_apply, ddP]
  ring

theorem knotP_pos (a : ℝ) (ha : 1 ≤ a) (m : ℕ) {z : Coord} (hz : 0 < z 3) : 0 < knotP a m z := by
  have h := abs_y_le z
  rw [abs_of_pos hz] at h
  have h1 : (knotR z - z 3) ^ (m + 1) < (knotR z + z 3) ^ (m + 1) :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (Nat.succ_ne_zero m)
  have h2 : 0 ≤ (knotR z - z 3) ^ (m + 1) := pow_nonneg (by linarith) _
  have h3 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  refine div_pos (sub_pos.2 ?_) (by positivity)
  nlinarith

/-- The equation for `P`. -/
theorem knotP_laplace (a : ℝ) (ha : 1 ≤ a) (m : ℕ) {z : Coord} (hz : 0 < z 3) :
    knotP a m z * (ddP a m z 1 1 + ddP a m z 2 2 + ddP a m z 3 3) -
      (dP a m z 1 ^ 2 + dP a m z 2 ^ 2 + dP a m z 3 ^ 2) = -(z 1 ^ 2 + z 2 ^ 2) ^ m := by
  have hR := (knotR_pos hz).ne'
  have hsq := knotR_sq z
  set R := knotR z with hRdef
  set U := R + z 3 with hU
  set V := R - z 3 with hV
  have hUV : U * V = z 1 ^ 2 + z 2 ^ 2 := by rw [hU, hV]; linear_combination hsq
  have g11 : (z 1 / R) ^ 2 + (z 2 / R) ^ 2 + (z 3 / R + 1) ^ 2 = 2 * U / R := by
    rw [hU]; field_simp; linear_combination -hsq
  have g22 : (z 1 / R) ^ 2 + (z 2 / R) ^ 2 + (z 3 / R - 1) ^ 2 = 2 * V / R := by
    rw [hV]; field_simp; linear_combination -hsq
  have g12 : (z 1 / R) ^ 2 + (z 2 / R) ^ 2 + (z 3 / R + 1) * (z 3 / R - 1) = 0 := by
    field_simp; linear_combination -hsq
  have g33 : ddR z 1 1 + ddR z 2 2 + ddR z 3 3 = 2 / R := by
    simp [ddR, dR, ← hRdef]; field_simp; linear_combination hsq
  rcases m with _ | k
  · simp [knotP, dP, ddP, dR, ey, ← hRdef, ← hU, ← hV]
    field_simp at g11 g22 g12 g33 ⊢
    grind
  · have eU : U ^ (k + 1) = U ^ k * U := pow_succ _ _
    rw [show (z 1 ^ 2 + z 2 ^ 2) ^ (k + 1) = U ^ k * U * (V ^ k * V) by
      rw [← hUV, mul_pow, pow_succ, pow_succ]]
    simp [knotP, dP, ddP, dR, ey, ← hRdef, ← hU, ← hV, pow_succ]
    have hk : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hUmV : U + V = 2 * R := by rw [hU, hV]; ring
    field_simp at g11 g22 g12 g33 ⊢
    grind

/-- The potential's differential. -/
def dq (a : ℝ) (m : ℕ) (z : Coord) (μ : Fin 4) : ℝ := dP a m z μ / knotP a m z

/-- The potential's second differential. -/
def ddq (a : ℝ) (m : ℕ) (z : Coord) (μ ν : Fin 4) : ℝ :=
  ddP a m z μ ν / knotP a m z - dP a m z μ * dP a m z ν / knotP a m z ^ 2

/-- The differential of `ζ`. -/
def dζ : Fin 4 → ℂ := ![0, 1, Complex.I, 0]

/-- The coefficient `ζ ^ m / P` of the one-form across the knot. -/
def knotW (a : ℝ) (m : ℕ) (z : Coord) : ℂ :=
  ((z 1 : ℂ) + z 2 * Complex.I) ^ m / (knotP a m z : ℂ)

/-- Its differential. -/
def dW (a : ℝ) (m : ℕ) (z : Coord) (μ : Fin 4) : ℂ :=
  m * ((z 1 : ℂ) + z 2 * Complex.I) ^ (m - 1) * dζ μ / (knotP a m z : ℂ) -
    (dq a m z μ : ℂ) * knotW a m z

theorem hasFDerivAt_dq (a : ℝ) (ha : 1 ≤ a) (m : ℕ) {z : Coord} (hz : 0 < z 3) (ν : Fin 4) :
    HasFDerivAt (fun v => dq a m v ν) (covector fun μ => ddq a m z μ ν) z := by
  have hP := (knotP_pos a ha m hz).ne'
  have h := (hasFDerivAt_dP a ha m hz ν).mul
    ((hasDerivAt_inv hP).comp_hasFDerivAt z (hasFDerivAt_knotP a ha m hz))
  refine (h.congr_fderiv (clm_ext fun μ => ?_)).congr_of_eventuallyEq
    (Eventually.of_forall fun v => div_eq_mul_inv _ _)
  rw [covector_apply]
  simp [covector_apply, ddq]
  field_simp
  ring

theorem hasFDerivAt_knotW (a : ℝ) (ha : 1 ≤ a) (m : ℕ) {z : Coord} (hz : 0 < z 3) (μ : Fin 4) :
    fderiv ℝ (knotW a m) z (Pi.single μ 1) = dW a m z μ ∧ DifferentiableAt ℝ (knotW a m) z := by
  have hP : (knotP a m z : ℂ) ≠ 0 := by exact_mod_cast (knotP_pos a ha m hz).ne'
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 1 z)).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 2 z)).mul_const Complex.I)
  have h2 := (hasDerivAt_inv hP).comp_hasFDerivAt z
    (Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_knotP a ha m hz))
  have h : HasFDerivAt (knotW a m) _ z := ((h1.pow m).mul h2).congr_of_eventuallyEq
    (Eventually.of_forall fun v => div_eq_mul_inv _ _)
  refine ⟨?_, h.differentiableAt⟩
  rw [h.fderiv]
  simp [covector_apply, dW, dq, knotW]
  fin_cases μ <;> simp [dζ] <;> field_simp <;> ring

/-! ### The model solutions for `SU(2)` -/

/-- The standard basis of `su(2)` with `t₀` diagonal. -/
def diagonalTriple : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![su2Mat (1 / 2) 0 0, su2Mat 0 (1 / 2) 0, su2Mat 0 0 (1 / 2)]

theorem diagonalTriple_eq :
    diagonalTriple 0 = !![Complex.I / 2, 0; 0, -(Complex.I / 2)] ∧
      diagonalTriple 1 - Complex.I • diagonalTriple 2 = !![0, 1; 0, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [diagonalTriple, su2Mat, Complex.ext_iff]
  norm_num

theorem diagonalTriple_rel :
    diagonalTriple 0 * diagonalTriple 1 - diagonalTriple 1 * diagonalTriple 0 = diagonalTriple 2 ∧
      diagonalTriple 1 * diagonalTriple 2 - diagonalTriple 2 * diagonalTriple 1 = diagonalTriple 0 ∧
      diagonalTriple 2 * diagonalTriple 0 - diagonalTriple 0 * diagonalTriple 2 =
        diagonalTriple 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [diagonalTriple, Matrix.cons_val, Gauge.su2Mat_commutator] <;>
    norm_num

theorem diagonalTriple_mem (a : Fin 3) :
    diagonalTriple a ∈
      Submodule.span ℝ (Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
  fin_cases a <;> exact Submodule.subset_span (Gauge.su2Mat_mem_lieAlgebra _ _ _)

/-- `t₁ - i t₂` has degree one for `t₀`. -/
theorem diagonalTriple_degree :
    diagonalTriple 0 * (diagonalTriple 1 - Complex.I • diagonalTriple 2) -
      (diagonalTriple 1 - Complex.I • diagonalTriple 2) * diagonalTriple 0 =
        Complex.I • (diagonalTriple 1 - Complex.I • diagonalTriple 2) := by
  rw [diagonalTriple_eq.1, diagonalTriple_eq.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The connection of the potential `log P`. -/
def su2KnotA (a : ℝ) (m : ℕ) (z : Coord) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  (su2KnotJet (dq a m z) (ddq a m z) (knotW a m z) (dW a m z)).1.1

/-- The one-form of the potential `log P`. -/
def su2KnotPhi (a : ℝ) (m : ℕ) (z : Coord) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  (su2KnotJet (dq a m z) (ddq a m z) (knotW a m z) (dW a m z)).2.1

theorem su2Mat_half (x : ℝ) :
    su2Mat (x / 2) 0 0 = x • diagonalTriple 0 ∧ su2Mat (-x / 2) 0 0 = x • (-diagonalTriple 0) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [diagonalTriple, su2Mat, Complex.real_smul] <;> ring

/-- `w ↦` the component across the knot along `x¹`. -/
def crossOne : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.reCLM.smulRight (diagonalTriple 1) + Complex.imCLM.smulRight (diagonalTriple 2)

/-- `w ↦` the component across the knot along `x²`. -/
def crossTwo : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.imCLM.smulRight (-diagonalTriple 1) + Complex.reCLM.smulRight (diagonalTriple 2)

theorem cross_apply (w : ℂ) :
    su2Mat 0 (w.re / 2) (w.im / 2) = crossOne w ∧ su2Mat 0 (-w.im / 2) (w.re / 2) = crossTwo w := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [crossOne, crossTwo, diagonalTriple, su2Mat, Complex.real_smul, Complex.ext_iff] <;>
      ring_nf <;>
    simp

theorem jet_su2Knot (a : ℝ) (ha : 1 ≤ a) (m : ℕ) {z : Coord} (hz : 0 < z 3) :
    jet (su2KnotA a m) z = (su2KnotJet (dq a m z) (ddq a m z) (knotW a m z) (dW a m z)).1 ∧
      jet (su2KnotPhi a m) z = (su2KnotJet (dq a m z) (ddq a m z) (knotW a m z) (dW a m z)).2 := by
  have hq : ∀ (ν μ : Fin 4) (B : Matrix (Fin 2) (Fin 2) ℂ),
      fderiv ℝ (fun v => dq a m v ν • B) z (Pi.single μ 1) = ddq a m z μ ν • B := fun ν μ B => by
    exact (DFunLike.congr_fun ((hasFDerivAt_dq a ha m hz ν).smul_const B).fderiv _).trans
      (congrArg (· • B) (covector_apply _ _))
  have hw : ∀ (μ : Fin 4) (L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      fderiv ℝ (fun v => L (knotW a m v)) z (Pi.single μ 1) = L (dW a m z μ) := fun μ L => by
    obtain ⟨e, d⟩ := hasFDerivAt_knotW a ha m hz μ
    have h : HasFDerivAt (fun v => L (knotW a m v)) (L.comp (fderiv ℝ (knotW a m) z)) z :=
      L.hasFDerivAt.comp z d.hasFDerivAt
    rw [h.fderiv, ContinuousLinearMap.comp_apply, e]
  constructor <;> refine Prod.ext rfl (funext fun μ => funext fun ν => ?_)
  · change fderiv ℝ (fun v => su2KnotA a m v ν) z (Pi.single μ 1) = _
    fin_cases ν <;> simp [su2KnotA, su2KnotJet, su2Mat_half, hq]
    simpa using hq 1 μ (-diagonalTriple 0)
  · change fderiv ℝ (fun v => su2KnotPhi a m v ν) z (Pi.single μ 1) = _
    fin_cases ν <;> simp [su2KnotPhi, su2KnotJet, su2Mat_half, cross_apply, hq, hw]

/-- **The equations hold for every `a ≥ 1`.** -/
theorem jetEquations_su2Knot (a : ℝ) (ha : 1 ≤ a) (m : ℕ) {z : Coord} (hz : 0 < z 3) :
    jetEquations 1 0 (jet (su2KnotA a m) z) (jet (su2KnotPhi a m) z) = 0 := by
  rw [(jet_su2Knot a ha m hz).1, (jet_su2Knot a ha m hz).2]
  have hP := (knotP_pos a ha m hz).ne'
  have hR0 : ∀ μ, ddR z 0 μ = 0 := fun μ => by simp [ddR, dR]
  have hW : ∀ μ, dW a m z μ = (m : ℂ) * ((z 1 : ℂ) + z 2 * Complex.I) ^ (m - 1) * dζ μ /
      (knotP a m z : ℂ) - (dq a m z μ : ℂ) * knotW a m z := fun μ => rfl
  refine jetEquations_su2KnotJet _ _ _ _ ⟨?_, fun μ => ?_⟩ (fun μ ν => ?_) ?_ ?_ ?_
  · simp [hW, dζ, dq, dP, dR, ey]
  · simp [ddq, ddP, dP, dR, ey, hR0]
  · have : ∀ μ ν, ddR z μ ν = ddR z ν μ := fun μ ν => by
      unfold ddR
      by_cases h : μ = ν
      · subst h; rfl
      · simp [h, Ne.symm h, mul_comm]
    simp only [ddq, ddP, this μ ν]
    ring
  · simp [hW, dζ]
  · simp only [hW, dζ, Matrix.cons_val]
    ring_nf
    simp [Complex.I_sq]
  · have h := knotP_laplace a ha m hz
    have hn : (knotW a m z).re ^ 2 + (knotW a m z).im ^ 2 =
        (z 1 ^ 2 + z 2 ^ 2) ^ m / knotP a m z ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, knotW, Complex.normSq_div, map_pow,
        Complex.normSq_add_mul_I, Complex.normSq_ofReal, ← sq]
    rw [hn]
    simp only [ddq]
    field_simp
    linear_combination h

/-- The factor conjugating `t₁ - i t₂`. -/
theorem su2_conjugation (q : ℝ) (m : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    NormedSpace.exp (Complex.I • q • diagonalTriple 0) *
        NormedSpace.exp ((-Complex.I * Complex.log ζ) • ((m : ℝ) • diagonalTriple 0)) *
        (diagonalTriple 1 - Complex.I • diagonalTriple 2) *
        (NormedSpace.exp ((Complex.I * Complex.log ζ) • ((m : ℝ) • diagonalTriple 0)) *
          NormedSpace.exp (-(Complex.I • q • diagonalTriple 0))) =
      (ζ ^ m / (Real.exp q : ℂ)) • (diagonalTriple 1 - Complex.I • diagonalTriple 2) := by
  set e := diagonalTriple 1 - Complex.I • diagonalTriple 2 with he
  have hA : (-Complex.I * Complex.log ζ) • ((m : ℝ) • diagonalTriple 0) * e -
      e * (-Complex.I * Complex.log ζ) • ((m : ℝ) • diagonalTriple 0) =
      ((m : ℂ) * Complex.log ζ) • e := by
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, he, diagonalTriple_degree,
      ← Complex.coe_smul (m : ℝ), smul_smul]
    congr 1
    push_cast
    linear_combination (-(Complex.log ζ) * m) * Complex.I_mul_I
  have hB : Complex.I • q • diagonalTriple 0 * e - e * (Complex.I • q • diagonalTriple 0) =
      (-(q : ℂ)) • e := by
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, he, diagonalTriple_degree,
      ← Complex.coe_smul q, smul_smul]
    congr 1
    linear_combination (q : ℂ) * Complex.I_mul_I
  have e1 := exp_mul_mul_exp_neg hA
  rw [← neg_smul, show -(-Complex.I * Complex.log ζ) = Complex.I * Complex.log ζ by ring] at e1
  have e2 := exp_mul_mul_exp_neg hB
  rw [Complex.exp_nat_mul, Complex.exp_log hζ] at e1
  calc _ = NormedSpace.exp (Complex.I • q • diagonalTriple 0) *
        (NormedSpace.exp ((-Complex.I * Complex.log ζ) • ((m : ℝ) • diagonalTriple 0)) * e *
          NormedSpace.exp ((Complex.I * Complex.log ζ) • ((m : ℝ) • diagonalTriple 0))) *
        NormedSpace.exp (-(Complex.I • q • diagonalTriple 0)) := by simp only [mul_assoc]
    _ = _ := by
      rw [e1, mul_smul_comm, smul_mul_assoc, e2, smul_smul, Complex.exp_neg, Complex.ofReal_exp,
        div_eq_mul_inv]

theorem contDiffOn_knotR : ContDiffOn ℝ ∞ knotR {z : Coord | 0 < z 3} := by
  unfold knotR
  refine ContDiffOn.sqrt (by fun_prop) fun z hz => ?_
  have : 0 < z 3 := hz
  positivity

theorem contDiffOn_knotP (a : ℝ) (m : ℕ) : ContDiffOn ℝ ∞ (knotP a m) {z : Coord | 0 < z 3} := by
  unfold knotP
  have hy : ContDiffOn ℝ ∞ (fun z : Coord => z 3) {z : Coord | 0 < z 3} := by fun_prop
  exact ((contDiffOn_const.mul ((contDiffOn_knotR.add hy).pow _)).sub
    (contDiffOn_const.mul ((contDiffOn_knotR.sub hy).pow _))).div_const _

theorem contDiffOn_dR (ν : Fin 4) : ContDiffOn ℝ ∞ (fun z => dR z ν) {z : Coord | 0 < z 3} := by
  have key : ∀ μ : Fin 4, ContDiffOn ℝ ∞ (fun z : Coord => z μ / knotR z) {z : Coord | 0 < z 3} :=
    fun μ => ContDiffOn.div (by fun_prop) contDiffOn_knotR fun z hz => (knotR_pos hz).ne'
  fin_cases ν <;> simp [dR]
  exacts [contDiffOn_const, key 1, key 2, key 3]

theorem contDiffOn_dq (a : ℝ) (ha : 1 ≤ a) (m : ℕ) (ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => dq a m z ν) {z : Coord | 0 < z 3} := by
  have hy : ContDiffOn ℝ ∞ (fun z : Coord => z 3) {z : Coord | 0 < z 3} := by fun_prop
  unfold dq dP
  exact (((contDiffOn_const.mul (((contDiffOn_knotR.add hy).pow _).mul
    ((contDiffOn_dR ν).add contDiffOn_const))).sub
    (contDiffOn_const.mul (((contDiffOn_knotR.sub hy).pow _).mul
      ((contDiffOn_dR ν).sub contDiffOn_const)))).div_const _).div (contDiffOn_knotP a m)
    fun z hz => (knotP_pos a ha m hz).ne'

theorem contDiffOn_knotW (a : ℝ) (ha : 1 ≤ a) (m : ℕ) :
    ContDiffOn ℝ ∞ (knotW a m) {z : Coord | 0 < z 3} := by
  have h1 : ∀ μ : Fin 4, ContDiff ℝ ∞ fun z : Coord => ((z μ : ℝ) : ℂ) := fun μ =>
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ μ)
  exact (((h1 1).add ((h1 2).mul contDiff_const)).pow m).contDiffOn.mul
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_knotP a m)).inv fun z hz => by
      simpa using (knotP_pos a ha m hz).ne')

/-- The value of `P / y`, continued to the boundary. -/
theorem knotP_eq_mul (m : ℕ) (z : Coord) :
    knotP 1 m z = z 3 * ((∑ i ∈ Finset.range (m + 1),
      (knotR z + z 3) ^ i * (knotR z - z 3) ^ (m + 1 - 1 - i)) / (m + 1)) := by
  have h := geom_sum₂_mul (knotR z + z 3) (knotR z - z 3) (m + 1)
  rw [knotP, inv_one, one_mul, one_mul, ← h, mul_div_assoc']
  field_simp
  ring

theorem knotR_smul (z : Coord) {c : ℝ} (hc : 0 < c) : knotR (c • z) = c * knotR z := by
  simp only [knotR, Pi.smul_apply, smul_eq_mul]
  rw [show (c * z 1) ^ 2 + (c * z 2) ^ 2 + (c * z 3) ^ 2 =
    c ^ 2 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) by ring, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc.le]

theorem knotP_smul (a : ℝ) (m : ℕ) (z : Coord) {c : ℝ} (hc : 0 < c) :
    knotP a m (c • z) = c ^ (m + 1) * knotP a m z := by
  simp only [knotP, knotR_smul z hc, Pi.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub, mul_pow]
  ring

/-- All parts of the definition except the behaviour at the boundary, for every `a ≥ 1`. -/
theorem su2Knot_ansatz (a : ℝ) (ha : 1 ≤ a) (m : ℕ) {z : Coord} (hz : 0 < z 3) :
    (su2KnotA a m z 0 = 0 ∧ su2KnotA a m z 3 = 0 ∧ su2KnotPhi a m z 3 = 0 ∧
      su2KnotA a m z 1 =
        fderiv ℝ (fun v => Real.log (knotP a m v) • diagonalTriple 0) z (Pi.single 2 1) ∧
      su2KnotA a m z 2 =
        -fderiv ℝ (fun v => Real.log (knotP a m v) • diagonalTriple 0) z (Pi.single 1 1) ∧
      su2KnotPhi a m z 0 =
        fderiv ℝ (fun v => Real.log (knotP a m v) • diagonalTriple 0) z (Pi.single 3 1)) ∧
      (z 1 ^ 2 + z 2 ^ 2 ≠ 0 → su2KnotPhi a m z 1 - Complex.I • su2KnotPhi a m z 2 =
        NormedSpace.exp (Complex.I • (Real.log (knotP a m z) • diagonalTriple 0)) *
          NormedSpace.exp ((-Complex.I * Complex.log ⟨z 1, z 2⟩) • ((m : ℝ) • diagonalTriple 0)) *
          (diagonalTriple 1 - Complex.I • diagonalTriple 2) *
          (NormedSpace.exp ((Complex.I * Complex.log ⟨z 1, z 2⟩) • ((m : ℝ) • diagonalTriple 0)) *
            NormedSpace.exp (-(Complex.I • (Real.log (knotP a m z) • diagonalTriple 0))))) := by
  have hP := knotP_pos a ha m hz
  have hd := (((hasFDerivAt_knotP a ha m hz).log hP.ne').smul_const (diagonalTriple 0)).fderiv
  refine ⟨⟨rfl, rfl, rfl, ?_, ?_, ?_⟩, fun hr => ?_⟩
  · refine Eq.trans ?_ (DFunLike.congr_fun hd _).symm
    refine Eq.trans ?_ (congrArg (· • diagonalTriple 0)
      (show (knotP a m z)⁻¹ * covector (dP a m z) (Pi.single 2 1) = _ from rfl))
    rw [covector_apply, ← div_eq_inv_mul]
    exact (su2Mat_half _).1
  · refine Eq.trans ?_ (congrArg Neg.neg (DFunLike.congr_fun hd _)).symm
    refine Eq.trans ?_ (congrArg (fun x : ℝ => -(x • diagonalTriple 0))
      (show (knotP a m z)⁻¹ * covector (dP a m z) (Pi.single 1 1) = _ from rfl))
    rw [covector_apply, ← div_eq_inv_mul]
    exact (su2Mat_half _).2.trans (smul_neg _ _)
  · refine Eq.trans ?_ (DFunLike.congr_fun hd _).symm
    refine Eq.trans ?_ (congrArg (· • diagonalTriple 0)
      (show (knotP a m z)⁻¹ * covector (dP a m z) (Pi.single 3 1) = _ from rfl))
    rw [covector_apply, ← div_eq_inv_mul]
    exact (su2Mat_half _).1
  · have hζ : (⟨z 1, z 2⟩ : ℂ) ≠ 0 := fun h => hr (by
      have h1 : z 1 = 0 := congrArg Complex.re h
      have h2 : z 2 = 0 := congrArg Complex.im h
      simp [h1, h2])
    rw [su2_conjugation _ m hζ, Real.exp_log hP, diagonalTriple_eq.2,
      show (⟨z 1, z 2⟩ : ℂ) = (z 1 : ℂ) + z 2 * Complex.I from Complex.mk_eq_add_mul_I _ _]
    show su2Mat 0 ((knotW a m z).re / 2) ((knotW a m z).im / 2) -
      Complex.I • su2Mat 0 (-(knotW a m z).im / 2) ((knotW a m z).re / 2) = knotW a m z • _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, Complex.ext_iff] <;> ring_nf

/-- Near the boundary off the knot the potential `log P` is `log y + m log r`. -/
theorem tendsto_knotP (m : ℕ) {z : Coord} (hz : z 3 = 0) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    Tendsto (fun w => Real.log (knotP 1 m w) • diagonalTriple 0 -
        Real.log (w 3) • diagonalTriple 0 -
        Real.log (Real.sqrt (w 1 ^ 2 + w 2 ^ 2)) • ((m : ℝ) • diagonalTriple 0))
      (𝓝[{w | 0 < w 3}] z) (𝓝 0) := by
  set G := fun w : Coord => (∑ i ∈ Finset.range (m + 1),
    (knotR w + w 3) ^ i * (knotR w - w 3) ^ (m + 1 - 1 - i)) / ((m : ℝ) + 1) with hG
  have hRc : Continuous knotR := by unfold knotR; fun_prop
  have hGc : Continuous G := by rw [hG]; fun_prop
  set r := Real.sqrt (z 1 ^ 2 + z 2 ^ 2) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hr))
  have hGz : G z = r ^ m := by
    have hR : knotR z = r := by simp [knotR, hz, hrdef]
    simp only [hG, hR, hz, add_zero, sub_zero, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hi))]]
    simp
    field_simp
  have hlim : Tendsto (fun w => (Real.log (G w) -
      (m : ℝ) * Real.log (Real.sqrt (w 1 ^ 2 + w 2 ^ 2))) • diagonalTriple 0)
      (𝓝[{w : Coord | 0 < w 3}] z) (𝓝 0) := by
    have hc : ContinuousAt (fun w : Coord => (Real.log (G w) -
        (m : ℝ) * Real.log (Real.sqrt (w 1 ^ 2 + w 2 ^ 2))) • diagonalTriple 0) z := by
      refine (((hGc.continuousAt).log (by rw [hGz]; exact (pow_pos hr0 m).ne')).sub
        (continuousAt_const.mul ((Continuous.continuousAt (by fun_prop)).log hr0.ne'))).smul
          continuousAt_const
    have := hc.tendsto
    rw [hGz, Real.log_pow, ← hrdef, sub_self, zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hev : ∀ᶠ w in 𝓝[{w : Coord | 0 < w 3}] z, 0 < G w ∧ 0 < w 3 :=
    (((hGc.continuousAt (x := z)).eventually (eventually_gt_nhds
      (show (0 : ℝ) < G z by rw [hGz]; exact pow_pos hr0 m))).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  filter_upwards [hev] with w hw
  rw [knotP_eq_mul, Real.log_mul hw.2.ne' hw.1.ne']
  rw [smul_smul, ← sub_smul, ← sub_smul]
  congr 1
  ring

end KapustinWitten.SU2Knot

end
