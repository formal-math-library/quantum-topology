/-
The R-matrix of the matrix data of the spin module of type `B₂`, along the word `0, 1, 0, 1`.
-/
import Canon.QuantumGroup.WeightBraiding
import Canon.Lemmas.QuantumGroup.B2SpinModule
import Canon.Lemmas.QuantumGroup.WeightData
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# The R-matrix of the spin module of type `B₂`

The spin module of the quantum group of type `B₂` (`Canon.Lemmas.QuantumGroup.B2SpinModule`) has
the basis `x₀, x₁, x₂, x₃`, of weights `(1, 0)`, `(-1, 1)`, `(1, -1)`, `(-1, 0)`; the squares of
its generators vanish.  This file evaluates the product formula `QuantumGroup.rMatrixFormula` on its
matrix data, along the reduced word `0, 1, 0, 1` of the longest element and for two parameters
`v 0`, `v 1` (in the quantum group `v 1 = (v 0) ^ 2`).

* `WeightData.spin4E`, `spin4F`, `spin4W`: the divided powers and the weight projections.
* `WeightData.braidElt_spin4_zero`, `braidElt_spin4_one` and the inverses: the braid elements.
* `WeightData.braidConj_spin4_E_one` and its companions: the root vectors of the roots
  `2 α₀ + α₁`, `α₀ + α₁`, `α₁`, namely `-v₀⁻¹ e₀₃`, `e₀₂ - v₁⁻¹ e₁₃`, `e₁₂`.
* `WeightData.rMatrix_spin4`: the R-matrix is the diagonal factor times the four factors
  `1 + (v_r - v_r⁻¹) E_r ⊗ F_r` of the roots `α₀`, `2 α₀ + α₁`, `α₀ + α₁`, `α₁`, with `v_r` the
  parameter of the letter: `v 0` for the short roots and `v 1` for the long ones.
-/

open TensorProduct

namespace QuantumGroup

namespace WeightData

section Data

variable (R : Type*) [CommRing R]

/-- The weights of the basis vectors `x₀, x₁, x₂, x₃` of the spin module of type `B₂`, in the
basis of fundamental weights: `(1, 0)`, `(-1, 1)`, `(1, -1)`, `(-1, 0)`. -/
def spin4Weight (a : Fin 4) : Fin 2 → ℤ :=
  ![![1, 0], ![-1, 1], ![1, -1], ![-1, 0]] a

/-- The basis vectors of the spin module have different weights. -/
theorem spin4Weight_injective : Function.Injective spin4Weight := by
  decide

/-- The divided powers `E_i^(n)` on the spin module of type `B₂`: `E_0 x₁ = x₀`, `E_0 x₃ = x₂`,
`E_1 x₂ = x₁`, and `E_i^(n) = 0` for `n ≥ 2`. -/
def spin4E (i : Fin 2) : ℕ → Matrix (Fin 4) (Fin 4) R
  | 0 => 1
  | 1 => B2Spin.E i
  | _ + 2 => 0

/-- The divided powers `F_i^(n)` on the spin module of type `B₂`: `F_0 x₀ = x₁`, `F_0 x₂ = x₃`,
`F_1 x₁ = x₂`, and `F_i^(n) = 0` for `n ≥ 2`. -/
def spin4F (i : Fin 2) : ℕ → Matrix (Fin 4) (Fin 4) R
  | 0 => 1
  | 1 => B2Spin.F i
  | _ + 2 => 0

/-- The weight projections of the spin module of type `B₂`: the projection onto the basis
vector of weight `μ`, and `0` when no basis vector has the weight `μ`. -/
def spin4W (μ : Fin 2 → ℤ) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal fun a => if spin4Weight a = μ then 1 else 0

/-- On the spin module of type `B₂` the divided powers `E_i^(n)` vanish for `n ≥ 2`. -/
theorem spin4E_of_two_le (i : Fin 2) {n : ℕ} (h : 2 ≤ n) : spin4E R i n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- On the spin module of type `B₂` the divided powers `F_i^(n)` vanish for `n ≥ 2`. -/
theorem spin4F_of_two_le (i : Fin 2) {n : ℕ} (h : 2 ≤ n) : spin4F R i n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- The weights of the spin module of type `B₂`. -/
def spin4Weights : Finset (Fin 2 → ℤ) :=
  Finset.univ.image spin4Weight

/-- The weight projection of the weight of the basis vector `x_a` is the matrix unit
`e_(a a)`. -/
theorem spin4W_spin4Weight (a : Fin 4) : spin4W R (spin4Weight a) = Matrix.single a a 1 := by
  rw [spin4W, ← Matrix.diagonal_single]
  congr 1
  funext b
  by_cases h : b = a
  · simp [h]
  · simp [h, spin4Weight_injective.eq_iff]

/-- The weight projection of the spin module of type `B₂` vanishes outside its four weights. -/
theorem spin4W_of_notMem {μ : Fin 2 → ℤ} (h : μ ∉ spin4Weights) : spin4W R μ = 0 := by
  rw [spin4W, ← Matrix.diagonal_zero]
  congr 1
  funext a
  rw [if_neg]
  intro ha
  exact h (ha ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))

/-- The diagonal two-tensor `∑ χ(λ, μ) P_λ ⊗ P_μ` of the spin module of type `B₂`: the sum over
the pairs of basis vectors of `χ` of their weights times the projection onto `x_a ⊗ x_b`. -/
theorem cartan_spin4 (χ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → R) :
    ∑ᶠ x : (Fin 2 → ℤ) × (Fin 2 → ℤ), χ x.1 x.2 • (spin4W R x.1 ⊗ₜ[R] spin4W R x.2) =
      ∑ a : Fin 4, ∑ b : Fin 4, χ (spin4Weight a) (spin4Weight b) •
        (Matrix.single a a 1 ⊗ₜ[R] Matrix.single b b 1) := by
  rw [finsum_prod_eq_sum _ spin4Weights spin4Weights]
  · rw [spin4Weights, Finset.sum_image fun a _ b _ h => spin4Weight_injective h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image fun a _ b _ h => spin4Weight_injective h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [spin4W_spin4Weight, spin4W_spin4Weight]
  · rintro x y (h | h)
    · simp [spin4W_of_notMem R h]
    · simp [spin4W_of_notMem R h]

/-- The `4 × 4` identity matrix is the sum of the diagonal matrix units. -/
theorem one_eq_single_four : (1 : Matrix (Fin 4) (Fin 4) R) =
    Matrix.single 0 0 1 + Matrix.single 1 1 1 + Matrix.single 2 2 1 + Matrix.single 3 3 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Data

section Field

variable {K : Type*} [Field K]

/-- The coordinate projections of the spin module of type `B₂`: the sum of the matrix units
`e_(a a)` over the basis vectors `x_a` whose weight has `i`-th coordinate `n`. -/
theorem coordProj_spin4 (i : Fin 2) (n : ℤ) :
    coordProj (spin4W K) i n =
      ∑ a : Fin 4, if spin4Weight a i = n then Matrix.single a a 1 else 0 := by
  rw [coordProj, finsum_mem_eq_sum_filter _ spin4Weights _ (fun μ h => spin4W_of_notMem K h),
    spin4Weights, Finset.sum_filter, Finset.sum_image fun a _ b _ h => spin4Weight_injective h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [spin4W_spin4Weight]

/-- When the divided powers vanish from `N` on, the braid element is a finite sum. -/
theorem braidElt_eq_sum_range {A : Type*} [Ring A] [Algebra K A] (v : Kˣ) (e f : ℕ → A)
    (P : ℤ → A) (N : ℕ) (he : ∀ n, N ≤ n → e n = 0) (hf : ∀ n, N ≤ n → f n = 0) :
    braidElt v e f P = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
      braidTerm v e f P a b c := by
  rw [braidElt]
  refine finsum_nat3_eq_sum_range (fun x : ℕ × ℕ × ℕ => braidTerm v e f P x.1 x.2.1 x.2.2) N ?_
  rintro a b c (h | h | h)
  · simp [braidTerm, he a h]
  · simp [braidTerm, hf b h]
  · simp [braidTerm, he c h]

/-- The first braid element of the spin module of type `B₂`: `x₀ ↦ -v x₁`, `x₁ ↦ x₀`,
`x₂ ↦ -v x₃`, `x₃ ↦ x₂`. -/
theorem braidElt_spin4_zero (v : Kˣ) :
    braidElt v (spin4E K 0) (spin4F K 0) (coordProj (spin4W K) 0) =
      Matrix.single 0 1 1 + Matrix.single 2 3 1 -
        (v : K) • (Matrix.single 1 0 1 + Matrix.single 3 2 1) := by
  rw [braidElt_eq_sum_range v _ _ _ 2 (fun n h => spin4E_of_two_le K 0 h)
    (fun n h => spin4F_of_two_le K 0 h)]
  simp [Finset.sum_range_succ, braidTerm, spin4E, spin4F, coordProj_spin4, Fin.sum_univ_four,
    spin4Weight, B2Spin.E, B2Spin.F, mul_add, add_mul, -Matrix.smul_single]
  abel

/-- The second braid element of the spin module of type `B₂`: `x₀ ↦ x₀`, `x₁ ↦ -v x₂`,
`x₂ ↦ x₁`, `x₃ ↦ x₃`. -/
theorem braidElt_spin4_one (v : Kˣ) :
    braidElt v (spin4E K 1) (spin4F K 1) (coordProj (spin4W K) 1) =
      Matrix.single 0 0 1 + Matrix.single 3 3 1 + Matrix.single 1 2 1 -
        (v : K) • Matrix.single 2 1 1 := by
  rw [braidElt_eq_sum_range v _ _ _ 2 (fun n h => spin4E_of_two_le K 1 h)
    (fun n h => spin4F_of_two_le K 1 h)]
  simp [Finset.sum_range_succ, braidTerm, spin4E, spin4F, coordProj_spin4, Fin.sum_univ_four,
    spin4Weight, B2Spin.E, B2Spin.F, mul_add, -Matrix.smul_single]
  abel

/-- The inverse of the first braid element of the spin module of type `B₂`. -/
theorem braidElt_inv_spin4_zero (v : Kˣ) :
    braidElt v⁻¹ (spin4F K 0) (spin4E K 0) (fun n => coordProj (spin4W K) 0 (-n)) =
      Matrix.single 1 0 1 + Matrix.single 3 2 1 -
        (v : K)⁻¹ • (Matrix.single 0 1 1 + Matrix.single 2 3 1) := by
  rw [braidElt_eq_sum_range v⁻¹ _ _ _ 2 (fun n h => spin4F_of_two_le K 0 h)
    (fun n h => spin4E_of_two_le K 0 h)]
  simp [Finset.sum_range_succ, braidTerm, spin4E, spin4F, coordProj_spin4, Fin.sum_univ_four,
    spin4Weight, B2Spin.E, B2Spin.F, mul_add, add_mul, -Matrix.smul_single]
  abel

/-- The inverse of the second braid element of the spin module of type `B₂`. -/
theorem braidElt_inv_spin4_one (v : Kˣ) :
    braidElt v⁻¹ (spin4F K 1) (spin4E K 1) (fun n => coordProj (spin4W K) 1 (-n)) =
      Matrix.single 0 0 1 + Matrix.single 3 3 1 + Matrix.single 2 1 1 -
        (v : K)⁻¹ • Matrix.single 1 2 1 := by
  rw [braidElt_eq_sum_range v⁻¹ _ _ _ 2 (fun n h => spin4F_of_two_le K 1 h)
    (fun n h => spin4E_of_two_le K 1 h)]
  simp [Finset.sum_range_succ, braidTerm, spin4E, spin4F, coordProj_spin4, Fin.sum_univ_four,
    spin4Weight, B2Spin.E, B2Spin.F, mul_add, -Matrix.smul_single]
  abel

/-- Conjugation along a word on the spin module of type `B₂`, through the explicit braid
elements. -/
theorem braidConj_spin4 (v : Fin 2 → Kˣ) (w : List (Fin 2)) (x : Matrix (Fin 4) (Fin 4) K) :
    braidConj v (spin4E K) (spin4F K) (spin4W K) w x =
      w.foldr (fun i y =>
        (if i = 0 then Matrix.single 0 1 1 + Matrix.single 2 3 1 -
            (v 0 : K) • (Matrix.single 1 0 1 + Matrix.single 3 2 1)
          else Matrix.single 0 0 1 + Matrix.single 3 3 1 + Matrix.single 1 2 1 -
            (v 1 : K) • Matrix.single 2 1 1) * y *
        (if i = 0 then Matrix.single 1 0 1 + Matrix.single 3 2 1 -
            (v 0 : K)⁻¹ • (Matrix.single 0 1 1 + Matrix.single 2 3 1)
          else Matrix.single 0 0 1 + Matrix.single 3 3 1 + Matrix.single 2 1 1 -
            (v 1 : K)⁻¹ • Matrix.single 1 2 1)) x := by
  rw [braidConj]
  congr 1
  funext i y
  fin_cases i
  · simp [braidElt_spin4_zero, braidElt_inv_spin4_zero]
  · simp [braidElt_spin4_one, braidElt_inv_spin4_one]

/-- Conjugation along any word fixes the identity on the spin module of type `B₂`: the two
elements of each index are inverse to each other. -/
theorem braidConj_spin4_one (v : Fin 2 → Kˣ) (w : List (Fin 2)) :
    braidConj v (spin4E K) (spin4F K) (spin4W K) w 1 = 1 := by
  rw [braidConj_spin4]
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.foldr_cons, ih, mul_one]
    fin_cases j
    · simp [one_eq_single_four, sub_mul, mul_sub, add_mul, mul_add]
      abel
    · simp [one_eq_single_four, sub_mul, mul_sub, add_mul, mul_add]
      abel

/-- The root vector `T₀(E₁)` of the long root `2 α₀ + α₁` on the spin module of type `B₂`:
`-v₀⁻¹` times the matrix unit `e₀₃`. -/
theorem braidConj_spin4_E_one (v : Fin 2 → Kˣ) :
    braidConj v (spin4E K) (spin4F K) (spin4W K) [0] (spin4E K 1 1) =
      -((v 0 : K)⁻¹ • Matrix.single 0 3 1) := by
  rw [braidConj_spin4]
  simp [spin4E, B2Spin.E, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]

/-- The root vector `T₀(F₁)` of the root `-(2 α₀ + α₁)` on the spin module of type `B₂`:
`-v₀` times the matrix unit `e₃₀`. -/
theorem braidConj_spin4_F_one (v : Fin 2 → Kˣ) :
    braidConj v (spin4E K) (spin4F K) (spin4W K) [0] (spin4F K 1 1) =
      -((v 0 : K) • Matrix.single 3 0 1) := by
  rw [braidConj_spin4]
  simp [spin4F, B2Spin.F, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]

/-- The root vector `T₀ T₁ (E₀)` of the short root `α₀ + α₁` on the spin module of type `B₂`:
`e₀₂ - v₁⁻¹ e₁₃`. -/
theorem braidConj_spin4_E_two (v : Fin 2 → Kˣ) :
    braidConj v (spin4E K) (spin4F K) (spin4W K) [0, 1] (spin4E K 0 1) =
      Matrix.single 0 2 1 - (v 1 : K)⁻¹ • Matrix.single 1 3 1 := by
  rw [braidConj_spin4]
  simp [spin4E, B2Spin.E, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The root vector `T₀ T₁ (F₀)` of the root `-(α₀ + α₁)` on the spin module of type `B₂`:
`e₂₀ - v₁ e₃₁`. -/
theorem braidConj_spin4_F_two (v : Fin 2 → Kˣ) :
    braidConj v (spin4E K) (spin4F K) (spin4W K) [0, 1] (spin4F K 0 1) =
      Matrix.single 2 0 1 - (v 1 : K) • Matrix.single 3 1 1 := by
  rw [braidConj_spin4]
  simp [spin4F, B2Spin.F, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The last root vector of the word `0, 1, 0, 1`: `T₀ T₁ T₀ (E₁) = E₁`, the matrix unit `e₁₂`
on the spin module of type `B₂`. -/
theorem braidConj_spin4_E_three (v : Fin 2 → Kˣ) :
    braidConj v (spin4E K) (spin4F K) (spin4W K) [0, 1, 0] (spin4E K 1 1) =
      Matrix.single 1 2 1 := by
  rw [braidConj_spin4]
  simp [spin4E, B2Spin.E, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The last negative root vector of the word `0, 1, 0, 1`: `T₀ T₁ T₀ (F₁) = F₁`, the matrix
unit `e₂₁` on the spin module of type `B₂`. -/
theorem braidConj_spin4_F_three (v : Fin 2 → Kˣ) :
    braidConj v (spin4E K) (spin4F K) (spin4W K) [0, 1, 0] (spin4F K 1 1) =
      Matrix.single 2 1 1 := by
  rw [braidConj_spin4]
  simp [spin4F, B2Spin.F, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The R-matrix of the spin module of type `B₂` along the reduced word `0, 1, 0, 1` of the
longest element: the diagonal factor times the four factors `1 + (v_r - v_r⁻¹) E_r ⊗ F_r` of the
roots `α₀`, `2 α₀ + α₁`, `α₀ + α₁`, `α₁`, where `v_r` is `v 0` for the two short roots and `v 1`
for the two long ones. -/
theorem rMatrix_spin4 (χ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → K) (v : Fin 2 → Kˣ) :
    rMatrixFormula χ v (spin4E K) (spin4F K) (spin4W K) (spin4E K) (spin4F K) (spin4W K) [0, 1, 0, 1] =
      (∑ a : Fin 4, ∑ b : Fin 4, χ (spin4Weight a) (spin4Weight b) •
        (Matrix.single a a 1 ⊗ₜ[K] Matrix.single b b 1)) *
      ((1 + ((v 0 : K) - (v 0 : K)⁻¹) • (B2Spin.E 0 ⊗ₜ[K] B2Spin.F 0)) *
        ((1 + ((v 1 : K) - (v 1 : K)⁻¹) • (Matrix.single 0 3 1 ⊗ₜ[K] Matrix.single 3 0 1)) *
          ((1 + ((v 0 : K) - (v 0 : K)⁻¹) •
              ((Matrix.single 0 2 1 - (v 1 : K)⁻¹ • Matrix.single 1 3 1) ⊗ₜ[K]
                (Matrix.single 2 0 1 - (v 1 : K) • Matrix.single 3 1 1))) *
            (1 + ((v 1 : K) - (v 1 : K)⁻¹) •
              (Matrix.single 1 2 1 ⊗ₜ[K] Matrix.single 2 1 1))))) := by
  rw [rMatrixFormula, cartan_spin4]
  have hsum : ∀ (w : List (Fin 2)) (i : Fin 2),
      (∑ᶠ t : ℕ, ((((v i) ^ (t * (t + 1) / 2) : Kˣ) : K) *
          (1 - (((v i) ^ (-2 : ℤ) : Kˣ) : K)) ^ t * qFactorial (v i) t) •
        (braidConj v (spin4E K) (spin4F K) (spin4W K) w (spin4E K i t) ⊗ₜ[K]
          braidConj v (spin4E K) (spin4F K) (spin4W K) w (spin4F K i t))) =
      1 + ((v i : K) - (v i : K)⁻¹) •
        (braidConj v (spin4E K) (spin4F K) (spin4W K) w (spin4E K i 1) ⊗ₜ[K]
          braidConj v (spin4E K) (spin4F K) (spin4W K) w (spin4F K i 1)) := by
    intro w i
    rw [finsum_nat_eq_sum_range _ 2]
    · have hv0 : (v i : K) ≠ 0 := (v i).ne_zero
      have e0 : spin4E K i 0 = 1 := rfl
      have f0 : spin4F K i 0 = 1 := rfl
      rw [Finset.sum_range_succ, Finset.sum_range_one, e0, f0, braidConj_spin4_one,
        Algebra.TensorProduct.one_def]
      simp only [qFactorial_zero, qFactorial_one, Nat.zero_div, pow_zero,
        Units.val_one, mul_one, one_smul, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, pow_one]
      congr 2
      rw [zpow_neg, Units.val_inv_eq_inv_val]
      push_cast
      field_simp
    · intro t ht
      have hz : braidConj v (spin4E K) (spin4F K) (spin4W K) w 0 = 0 := by
        induction w with
        | nil => rfl
        | cons j w ih =>
          rw [braidConj] at ih ⊢
          rw [List.foldr_cons, ih, mul_zero, zero_mul]
      rw [spin4E_of_two_le K i ht, hz, TensorProduct.zero_tmul, smul_zero]
  simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, hsum]
  have e1 := braidConj_spin4_E_one (K := K) v
  have f1 := braidConj_spin4_F_one (K := K) v
  have e2 := braidConj_spin4_E_two (K := K) v
  have f2 := braidConj_spin4_F_two (K := K) v
  have e3 := braidConj_spin4_E_three (K := K) v
  have f3 := braidConj_spin4_F_three (K := K) v
  have hnil : ∀ x, braidConj v (spin4E K) (spin4F K) (spin4W K) [] x = x := fun _ => rfl
  have e01 : spin4E K 0 1 = B2Spin.E 0 := rfl
  have f01 : spin4F K 0 1 = B2Spin.F 0 := rfl
  rw [e01] at e2
  rw [f01] at f2
  have h2 : (-((v 0 : K)⁻¹ • Matrix.single (0 : Fin 4) (3 : Fin 4) (1 : K))) ⊗ₜ[K]
      (-((v 0 : K) • Matrix.single (3 : Fin 4) (0 : Fin 4) (1 : K))) =
      Matrix.single 0 3 1 ⊗ₜ[K] Matrix.single 3 0 1 := by
    rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, TensorProduct.smul_tmul_smul,
      inv_mul_cancel₀ (v 0).ne_zero, one_smul]
  simp only [Fin.val_zero, Fin.val_succ, List.take_zero, List.take_succ_cons,
    List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd,
    e1, f1, e2, f2, e3, f3, hnil, e01, f01, h2]

end Field

end WeightData

end QuantumGroup
