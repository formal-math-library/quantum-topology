/-
The four cases of the local five-term identity which are balanced integrals.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.Cores

/-!
# The local five-term identity: the balanced cases

In the cases `03`, `04`, `13`, `14` of the edge of the shaped 3-2 move all three factors depend on
the free variable.  After inverting some of them the product is the integrand of the balanced
integral of three quantum dilogarithms.

## Main results

* `QuantumTeichmuller.fiveTerm_zero_three`, `QuantumTeichmuller.fiveTerm_zero_four`,
  `QuantumTeichmuller.fiveTerm_one_three`, `QuantumTeichmuller.fiveTerm_one_four`:
  the four cases.
-/

open MeasureTheory Complex StateIntegral
open scoped Real

noncomputable section

namespace QuantumTeichmuller

variable {b : ℝ}

/-- The exponent of the inversion formula. -/
def invExp (b r s : ℝ) : ℂ :=
  π * I * r ^ 2 - 2 * π * phiHalfWidth b * r * s - π * I * phiHalfWidth b ^ 2 * s ^ 2

/-- The inversion formula solved for one value. -/
theorem phiAt_eq_div (hb : 0 < b) {r s : ℝ} (hs : |s| < 1) :
    phiAt b r s = faddeevPhi b 0 ^ 2 * exp (invExp b r s) / phiAt b (-r) (-s) :=
  eq_div_of_mul_eq (phiAt_ne_zero hb (by rwa [abs_neg])) (phiAt_mul_neg hb hs)

/-- A negative factor is a multiple of the reciprocal of the reflected value. -/
theorem phiNum_eq_inv (hb : 0 < b) {A : ℝ} (hA : |A| < 1) (C k u : ℝ) :
    phiNum b A C k u =
      faddeevPhi b 0 ^ 2 * (exp (numExp b C k u + invExp b u A) / phiAt b (-u) (-A)) := by
  rw [phiNum, phiAt_eq_div hb hA, exp_add]
  ring

/-- A positive factor is a multiple of the reflected value. -/
theorem phiDen_eq_inv (hb : 0 < b) {A : ℝ} (hA : |A| < 1) (C k u : ℝ) :
    phiDen b A C k u =
      (faddeevPhi b 0 ^ 2)⁻¹ * (exp (denExp b C k u - invExp b u (-A)) * phiAt b (-u) A) := by
  rw [phiDen, phiAt_eq_div hb (r := u) (s := -A) (by rwa [abs_neg]), neg_neg, exp_sub]
  field_simp

/-- The case of the edge `03`. -/
theorem fiveTerm_zero_three (hb : 0 < b) {A₁ A₂ A₄ C₂ C₄ : ℝ} (hA₁ : A₁ < 1)
    (hA₂ : A₂ < 1) (hA₄ : A₄ < 1) (hsum : 2 < A₁ + A₂ + A₄) :
    ∀ y02 y04 y13 y23 y34 : ℝ,
      ∫ t : ℝ, phiDen b A₁ (C₄ - C₂ + A₁ + A₂ - 2) (y02 - y13 + y23) (y04 + t - y13) *
          phiNum b A₂ C₂ y02 (t - y23) * phiNum b A₄ C₄ y04 (y34 - t) =
        exp (I * (-(π / 4) : ℝ)) * (faddeevPhi b 0 ^ 2)⁻¹ ^ 1 *

          exp (I * ((π * phiHalfWidth b ^ 2 *
            (A₁ ^ 2 - A₂ ^ 2 + 3 - 2 * A₁ - 2 * A₄ - (A₄ - A₁) ^ 2 + (A₂ + A₄ - 1) ^ 2)) : ℝ)) *
          (phiDen b (A₁ + A₂ - 1) (C₄ - C₂ + A₁ + A₂ - A₄ - 1) (y02 - y13 + y23)
            (y04 - y13 + y23) *
          phiNum b (A₂ + A₄ - 1) (C₄ + A₁ + A₂ - 2) (y13 - y23) (y34 - y23)) := by
  have key := @integral_triple_eq b hb
  intro y02 y04 y13 y23 y34
  have i₁ : |A₁| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i₂ : |A₂| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i₃ : |A₂ + A₄ - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hγ : faddeevPhi b 0 ≠ 0 := 
    faddeevPhi_ne_zero' hb (by simpa using phiHalfWidth_pos hb)
  rw [← integral_neg_eq_self]
  rw [key A₁ A₄ A₂ (y13 - y04) y34 y23 hA₁ hA₄ hA₂ (by linarith)
    (fun t => denExp b (C₄ - C₂ + A₁ + A₂ - 2) (y02 - y13 + y23) (y04 + -t - y13) -
      invExp b (y04 + -t - y13) (-A₁) + (numExp b C₂ y02 (-t - y23) + invExp b (-t - y23) A₂) +
      numExp b C₄ y04 (y34 - -t)) _ 1
    (I * (π * phiHalfWidth b ^ 2 *
      (A₁ ^ 2 - A₂ ^ 2 + 3 - 2 * A₁ - 2 * A₄ - (A₄ - A₁) ^ 2 + (A₂ + A₄ - 1) ^ 2) : ℝ) +
      denExp b (C₄ - C₂ + A₁ + A₂ - A₄ - 1) (y02 - y13 + y23) (y04 - y13 + y23) +
      (numExp b (C₄ + A₁ + A₂ - 2) (y13 - y23) (y34 - y23) +
        invExp b (y34 - y23) (A₂ + A₄ - 1)))
    (fun t => by simp only [numExp, denExp, invExp]; push_cast; ring)
    (fun t => by
      rw [phiDen_eq_inv hb i₁, phiNum_eq_inv hb i₂]
      simp only [phiNum,
        show -(y04 + -t - y13) = t + (y13 - y04) by ring,
        show -(-t - y23) = t + y23 by ring, show y34 - -t = t + y34 by ring, exp_add, exp_sub]
      field_simp)
    (by simp only [numExp, denExp, invExp]; push_cast; ring)]
  rw [phiNum_eq_inv hb i₃, show y23 - (y13 - y04) = y04 - y13 + y23 by ring,
    show -(y34 - y23) = y23 - y34 by ring, show -(A₂ + A₄ - 1) = 1 - A₂ - A₄ by ring,
    show 1 - A₂ - A₁ = -(A₁ + A₂ - 1) by ring]
  simp only [phiDen, exp_add]
  field_simp

/-- The case of the edge `04`. -/
theorem fiveTerm_zero_four (hb : 0 < b) {A₁ A₂ A₃ C₂ C₃ : ℝ} (hA₁ : A₁ < 1)
    (hA₂ : A₂ < 1) (hA₃ : A₃ < 1) (hsum : 2 < A₁ + A₂ + A₃) :
    ∀ y02 y03 y14 y24 y34 : ℝ,
      ∫ t : ℝ, phiNum b A₁ (2 - C₂ - C₃) (y02 - y03) (y14 - y03 - t) *
          phiDen b A₂ C₂ y02 (y24 - t) * phiNum b A₃ C₃ y03 (y34 - t) =
        exp (I * (-(π / 4) : ℝ)) * (faddeevPhi b 0 ^ 2)⁻¹ ^ 2 *

          exp (I * ((π * phiHalfWidth b ^ 2 *
            (3 - 2 * A₁ - 2 * A₃ - (A₃ - A₁) ^ 2 + (A₁ + A₂ - 1) ^ 2 + (A₂ + A₃ - 1) ^ 2)) : ℝ)) *
          (phiNum b (A₁ + A₂ - 1) (A₂ + A₃ - C₂ - C₃) (y02 - y03) (y14 - y24 - y03) *
          phiNum b (A₂ + A₃ - 1) (C₃ + A₁ + A₂ - 2) (y14 - y24) (y34 - y24)) := by
  have key := @integral_triple_eq b hb
  intro y02 y03 y14 y24 y34
  have i₀ : |A₁ + A₂ - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i₄ : |A₂ + A₃ - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hγ : faddeevPhi b 0 ≠ 0 := 
    faddeevPhi_ne_zero' hb (by simpa using phiHalfWidth_pos hb)
  rw [← integral_neg_eq_self]
  rw [key A₁ A₃ A₂ (y14 - y03) y34 y24 hA₁ hA₃ hA₂ (by linarith)
    (fun t => numExp b (2 - C₂ - C₃) (y02 - y03) (y14 - y03 - -t) +
      denExp b C₂ y02 (y24 - -t) + numExp b C₃ y03 (y34 - -t)) _ 1
    (I * (π * phiHalfWidth b ^ 2 *
      (3 - 2 * A₁ - 2 * A₃ - (A₃ - A₁) ^ 2 + (A₁ + A₂ - 1) ^ 2 + (A₂ + A₃ - 1) ^ 2) : ℝ) +
      (numExp b (A₂ + A₃ - C₂ - C₃) (y02 - y03) (y14 - y24 - y03) +
        invExp b (y14 - y24 - y03) (A₁ + A₂ - 1)) +
      (numExp b (C₃ + A₁ + A₂ - 2) (y14 - y24) (y34 - y24) +
        invExp b (y34 - y24) (A₂ + A₃ - 1)))
    (fun t => by simp only [numExp, denExp]; push_cast; ring)
    (fun t => by
      simp only [phiDen, phiNum,
        show y14 - y03 - -t = t + (y14 - y03) by ring,
        show y24 - -t = t + y24 by ring, show y34 - -t = t + y34 by ring, exp_add]
      ring)
    (by simp only [numExp, denExp, invExp]; push_cast; ring)]
  rw [phiNum_eq_inv hb i₀, phiNum_eq_inv hb i₄,
    show -(y14 - y24 - y03) = y24 - (y14 - y03) by ring,
    show -(y34 - y24) = y24 - y34 by ring, show -(A₁ + A₂ - 1) = 1 - A₂ - A₁ by ring,
    show -(A₂ + A₃ - 1) = 1 - A₂ - A₃ by ring]
  simp only [exp_add]
  field_simp

/-- The case of the edge `13`. -/
theorem fiveTerm_one_three (hb : 0 < b) {A₀ A₂ A₄ C₂ C₄ : ℝ} (hA₀ : A₀ < 1)
    (hA₂ : A₂ < 1) (hA₄ : A₄ < 1) (hsum : 2 < A₀ + A₂ + A₄) :
    ∀ y03 y12 y14 y23 y34 : ℝ,
      ∫ t : ℝ, phiDen b A₀ (C₂ - C₄ + A₀ + A₄ - 2) (y12 - y03 - y23) (y14 - t - y03) *
          phiDen b A₂ C₂ (y12 - y23) (t - y23) * phiDen b A₄ C₄ (y14 - t) (y34 - t) =
        exp (I * (-(π / 4) : ℝ)) * (faddeevPhi b 0 ^ 2)⁻¹ ^ 2 *

          exp (I * ((π * phiHalfWidth b ^ 2 *
            (A₀ ^ 2 + A₄ ^ 2 + 3 - 2 * A₀ - 2 * A₄ - (A₄ - A₀) ^ 2)) : ℝ)) *
          (phiDen b (A₀ + A₂ - 1) (C₂ - C₄ + A₀ - 1) (y12 - y03 - y23) (y14 - y03 - y23) *
          phiDen b (A₂ + A₄ - 1) (C₄ - A₀ + 1) y03 (y34 - y23)) := by
  have key := @integral_triple_eq b hb
  intro y03 y12 y14 y23 y34
  have i₀ : |A₀| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i₄ : |A₄| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hγ : faddeevPhi b 0 ≠ 0 := 
    faddeevPhi_ne_zero' hb (by simpa using phiHalfWidth_pos hb)
  rw [key A₀ A₄ A₂ (y03 - y14) (-y34) (-y23) hA₀ hA₄ hA₂ (by linarith)
    (fun t => denExp b (C₂ - C₄ + A₀ + A₄ - 2) (y12 - y03 - y23) (y14 - t - y03) -
      invExp b (y14 - t - y03) (-A₀) + denExp b C₂ (y12 - y23) (t - y23) +
      (denExp b C₄ (y14 - t) (y34 - t) - invExp b (y34 - t) (-A₄))) _
    ((faddeevPhi b 0 ^ 2)⁻¹ ^ 2)
    (I * (π * phiHalfWidth b ^ 2 *
      (A₀ ^ 2 + A₄ ^ 2 + 3 - 2 * A₀ - 2 * A₄ - (A₄ - A₀) ^ 2) : ℝ) +
      denExp b (C₂ - C₄ + A₀ - 1) (y12 - y03 - y23) (y14 - y03 - y23) +
      denExp b (C₄ - A₀ + 1) y03 (y34 - y23))
    (fun t => by simp only [denExp, invExp]; push_cast; ring)
    (fun t => by
      rw [phiDen_eq_inv hb i₀, phiDen_eq_inv hb i₄]
      simp only [phiDen,
        show -(y14 - t - y03) = t + (y03 - y14) by ring,
        show -(y34 - t) = t + -y34 by ring, show t - y23 = t + -y23 by ring, exp_add, exp_sub]
      field_simp)
    (by simp only [denExp, invExp]; push_cast; ring)]
  rw [show -y23 - (y03 - y14) = y14 - y03 - y23 by ring,
    show -y23 - -y34 = y34 - y23 by ring,
    show 1 - A₂ - A₀ = -(A₀ + A₂ - 1) by ring, show 1 - A₂ - A₄ = -(A₂ + A₄ - 1) by ring]
  simp only [phiDen, exp_add]
  field_simp

/-- The case of the edge `14`. -/
theorem fiveTerm_one_four (hb : 0 < b) {A₀ A₂ A₃ C₂ C₃ : ℝ} (hA₀ : A₀ < 1)
    (hA₂ : A₂ < 1) (hA₃ : A₃ < 1) (hsum : 2 < A₀ + A₂ + A₃) :
    ∀ y04 y12 y13 y24 y34 : ℝ,
      ∫ t : ℝ, phiNum b A₀ (C₂ + C₃ - A₂ - A₃ + 2) (y12 - y13) (y04 - y13 + t) *
          phiNum b A₂ C₂ (y12 - t) (y24 - t) * phiDen b A₃ C₃ (y13 - t) (y34 - t) =
        exp (I * (-(π / 4) : ℝ)) * (faddeevPhi b 0 ^ 2)⁻¹ ^ 1 *

          exp (I * ((π * phiHalfWidth b ^ 2 *
            (A₃ ^ 2 - A₂ ^ 2 + 3 - 2 * A₀ - 2 * A₃ - (A₃ - A₀) ^ 2 + (A₀ + A₂ - 1) ^ 2)) : ℝ)) *
          (phiNum b (A₀ + A₂ - 1) (C₂ + C₃) (y12 - y13) (y04 + y24 - y13) *
          phiDen b (A₂ + A₃ - 1) (C₃ - A₀ + 1) y04 (y34 - y24)) := by
  have key := @integral_triple_eq b hb
  intro y04 y12 y13 y24 y34
  have i₁ : |A₀ + A₂ - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i₂ : |A₂| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i₃ : |A₃| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hγ : faddeevPhi b 0 ≠ 0 := 
    faddeevPhi_ne_zero' hb (by simpa using phiHalfWidth_pos hb)
  rw [key A₀ A₃ A₂ (y04 - y13) (-y34) (-y24) hA₀ hA₃ hA₂ (by linarith)
    (fun t => numExp b (C₂ + C₃ - A₂ - A₃ + 2) (y12 - y13) (y04 - y13 + t) +
      (numExp b C₂ (y12 - t) (y24 - t) + invExp b (y24 - t) A₂) +
      (denExp b C₃ (y13 - t) (y34 - t) - invExp b (y34 - t) (-A₃))) _ 1
    (I * (π * phiHalfWidth b ^ 2 *
      (A₃ ^ 2 - A₂ ^ 2 + 3 - 2 * A₀ - 2 * A₃ - (A₃ - A₀) ^ 2 + (A₀ + A₂ - 1) ^ 2) : ℝ) +
      (numExp b (C₂ + C₃) (y12 - y13) (y04 + y24 - y13) +
        invExp b (y04 + y24 - y13) (A₀ + A₂ - 1)) +
      denExp b (C₃ - A₀ + 1) y04 (y34 - y24))
    (fun t => by simp only [numExp, denExp, invExp]; push_cast; ring)
    (fun t => by
      rw [phiNum_eq_inv hb i₂, phiDen_eq_inv hb i₃]
      simp only [phiNum,
        show y04 - y13 + t = t + (y04 - y13) by ring,
        show -(y24 - t) = t + -y24 by ring, show -(y34 - t) = t + -y34 by ring, exp_add, exp_sub]
      field_simp)
    (by simp only [numExp, denExp, invExp]; push_cast; ring)]
  rw [phiNum_eq_inv hb i₁, show -(y04 + y24 - y13) = -y24 - (y04 - y13) by ring,
    show -y24 - -y34 = y34 - y24 by ring, show -(A₀ + A₂ - 1) = 1 - A₂ - A₀ by ring,
    show 1 - A₂ - A₃ = -(A₂ + A₃ - 1) by ring]
  simp only [phiDen, exp_add]
  field_simp

end QuantumTeichmuller
