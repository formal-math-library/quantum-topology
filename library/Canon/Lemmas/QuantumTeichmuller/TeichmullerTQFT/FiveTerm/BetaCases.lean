/-
The five cases of the local five-term identity which are beta integrals.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.Cores

/-!
# The local five-term identity: the beta integral cases

In the cases `01`, `02`, `12`, `23`, `24` of the edge of the shaped 3-2 move one factor of the
three does not depend on the free variable, up to an exponential, and the other two give a beta
integral.  Each case is stated with the angles and face variables that are left free by the
relations of the move.

## Main results

* `QuantumTeichmuller.fiveTerm_zero_one`, `QuantumTeichmuller.fiveTerm_zero_two`,
  `QuantumTeichmuller.fiveTerm_one_two`, `QuantumTeichmuller.fiveTerm_two_three`,
  `QuantumTeichmuller.fiveTerm_two_four`: the five cases.
-/

open MeasureTheory Complex StateIntegral
open scoped Real

noncomputable section

namespace QuantumTeichmuller

variable {b : ℝ}

/-- The case of the edge `01`. -/
theorem fiveTerm_zero_one (hb : 0 < b) {A₃ A₄ C₂ C₃ C₄ : ℝ} (hA₃ : 0 < A₃) (hA₃' : A₃ < 1)
    (hA₄ : 0 < A₄) (hA₄' : A₄ < 1) (hC : 0 < C₃ + C₄) (hC' : C₃ + C₄ < A₃ + A₄) :
    ∀ y03 y04 y12 y13 y14 : ℝ,
      ∫ t : ℝ, phiNum b (1 - A₃ - A₄) C₂ (y03 + y12 - y13) (y14 + y03 - y04 - y13) *
          phiDen b A₃ C₃ y03 (t + (y03 - y13)) * phiNum b A₄ C₄ y04 (t + (y04 - y14)) =
        exp (I * (betaPhase b : ℝ)) *
          exp (I * ((2 * π * phiHalfWidth b ^ 2 * (C₃ + C₄) * (1 - A₄)) : ℝ)) *
          (phiDen b (1 - C₃ - C₄) (1 - C₂ - C₃ - A₄) (y12 - y13) (y04 - y03) *
          phiNum b (1 + C₃ + C₄ - A₃ - A₄) (C₂ + C₃) (y12 - y13) (y14 - y13)) := by
  have key := @integral_pair_eq b hb
  intro y03 y04 y12 y13 y14
  rw [key A₄ A₃ (C₃ + C₄) (y04 - y14) (y03 - y13) (y03 - y04) hA₄ hA₄' hA₃ hA₃' hC
    (by linarith)
    (fun t => numExp b C₂ (y03 + y12 - y13) (y14 + y03 - y04 - y13) +
      denExp b C₃ y03 (t + (y03 - y13)) + numExp b C₄ y04 (t + (y04 - y14))) _
    (phiAt b (y14 + y03 - y04 - y13) (1 - A₃ - A₄))
    (I * (2 * π * phiHalfWidth b ^ 2 * (C₃ + C₄) * (1 - A₄) : ℝ) +
      denExp b (1 - C₂ - C₃ - A₄) (y12 - y13) (y04 - y03) +
      numExp b (C₂ + C₃) (y12 - y13) (y14 - y13))
    (fun t => by simp only [numExp, denExp]; push_cast; ring)
    (fun t => by simp only [phiNum, phiDen, exp_add]; ring)
    (by simp only [numExp, denExp]; push_cast; ring)]
  have hp : phiAt b (y14 + y03 - y04 - y13) (1 - A₃ - A₄) ≠ 0 :=
    phiAt_ne_zero hb (by rw [abs_lt]; constructor <;> linarith)
  rw [show y03 - y13 - (y04 - y14) - (y03 - y04) = y14 - y13 by ring,
    show y03 - y13 - (y04 - y14) = y14 + y03 - y04 - y13 by ring,
    show -(y03 - y04) = y04 - y03 by ring, show 1 - A₄ - A₃ = 1 - A₃ - A₄ by ring,
    show C₃ + C₄ - 1 = -(1 - C₃ - C₄) by ring,
    show 1 - A₃ - A₄ + (C₃ + C₄) = 1 + C₃ + C₄ - A₃ - A₄ by ring]
  simp only [phiNum, phiDen, exp_add]
  field_simp

/-- The case of the edge `02`. -/
theorem fiveTerm_zero_two (hb : 0 < b) {A₃ A₄ C₁ C₃ C₄ : ℝ} (hA₃ : 0 < A₃) (hA₃' : A₃ < 1)
    (hA₄ : 0 < A₄) (hA₄' : A₄ < 1) (hC : 0 < C₃ + C₄) (hC' : C₃ + C₄ < A₃ + A₄) :
    ∀ y03 y04 y12 y23 y24 : ℝ,
      ∫ t : ℝ, phiDen b (A₃ + A₄ - 1 - C₃ - C₄) C₁ (y12 - y03 - y23) (y04 + y24 - y03 - y23) *
          phiDen b A₃ C₃ y03 (t + -y23) * phiNum b A₄ C₄ y04 (t + -y24) =
        exp (I * (betaPhase b : ℝ)) *
          exp (I * ((2 * π * phiHalfWidth b ^ 2 * (C₃ + C₄) * (1 - A₄)) : ℝ)) *
          (phiDen b (1 - C₃ - C₄) (C₁ - A₄ + 1) (y12 - y03 - y23) (y04 - y03) *
          phiDen b (A₃ + A₄ - 1) (C₁ + C₃) (y12 - y23) (y24 - y23)) := by
  have key := @integral_pair_eq b hb
  intro y03 y04 y12 y23 y24
  rw [key A₄ A₃ (C₃ + C₄) (-y24) (-y23) (y03 - y04) hA₄ hA₄' hA₃ hA₃' hC
    (by linarith)
    (fun t => denExp b C₁ (y12 - y03 - y23) (y04 + y24 - y03 - y23) +
      denExp b C₃ y03 (t + -y23) + numExp b C₄ y04 (t + -y24)) _
    (phiAt b (y04 + y24 - y03 - y23) (-(A₃ + A₄ - 1 - C₃ - C₄)))⁻¹
    (I * (2 * π * phiHalfWidth b ^ 2 * (C₃ + C₄) * (1 - A₄) : ℝ) +
      denExp b (C₁ - A₄ + 1) (y12 - y03 - y23) (y04 - y03) +
      denExp b (C₁ + C₃) (y12 - y23) (y24 - y23))
    (fun t => by simp only [numExp, denExp]; push_cast; ring)
    (fun t => by simp only [phiNum, phiDen, exp_add]; ring)
    (by simp only [numExp, denExp]; push_cast; ring)]
  have hp : phiAt b (y04 + y24 - y03 - y23) (-(A₃ + A₄ - 1 - C₃ - C₄)) ≠ 0 :=
    phiAt_ne_zero hb (by rw [abs_lt]; constructor <;> linarith)
  rw [show -y23 - -y24 - (y03 - y04) = y04 + y24 - y03 - y23 by ring,
    show -y23 - -y24 = y24 - y23 by ring, show -(y03 - y04) = y04 - y03 by ring,
    show 1 - A₄ - A₃ + (C₃ + C₄) = -(A₃ + A₄ - 1 - C₃ - C₄) by ring,
    show 1 - A₄ - A₃ = -(A₃ + A₄ - 1) by ring,
    show C₃ + C₄ - 1 = -(1 - C₃ - C₄) by ring]
  simp only [phiDen, exp_add]
  field_simp

/-- The case of the edge `12`. -/
theorem fiveTerm_one_two (hb : 0 < b) {A₃ A₄ C₀ C₃ C₄ : ℝ} (hA₃ : 0 < A₃) (hA₃' : A₃ < 1)
    (hA₄ : 0 < A₄) (hA₄' : A₄ < 1) (hC : 0 < C₃ + C₄) (hC' : C₃ + C₄ < A₃ + A₄) :
    ∀ y02 y13 y14 y23 y24 : ℝ,
      ∫ t : ℝ, phiNum b (C₃ + C₄ - 1) C₀ (y02 - y13 + y23) (y14 - y24 - y13 + y23) *
          phiDen b A₃ C₃ (y13 - y23) (t + -y23) *
          phiNum b A₄ C₄ (y14 - y24) (t + -y24) =
        exp (I * (betaPhase b : ℝ)) *
          exp (I * ((2 * π * phiHalfWidth b ^ 2 * (C₃ + C₄) * (1 - A₄)) : ℝ)) *
          (phiNum b (1 + C₃ + C₄ - A₃ - A₄) (C₀ - A₄ + 1) (y02 - y13 + y23) (y14 - y13) *
          phiDen b (A₃ + A₄ - 1) (C₃ + A₄ - C₀ - 1) y02 (y24 - y23)) := by
  have key := @integral_pair_eq b hb
  intro y02 y13 y14 y23 y24
  rw [key A₄ A₃ (C₃ + C₄) (-y24) (-y23) (y13 - y23 - y14 + y24) hA₄ hA₄' hA₃ hA₃' hC
    (by linarith)
    (fun t => numExp b C₀ (y02 - y13 + y23) (y14 - y24 - y13 + y23) +
      denExp b C₃ (y13 - y23) (t + -y23) + numExp b C₄ (y14 - y24) (t + -y24)) _
    (phiAt b (y14 - y24 - y13 + y23) (C₃ + C₄ - 1))
    (I * (2 * π * phiHalfWidth b ^ 2 * (C₃ + C₄) * (1 - A₄) : ℝ) +
      numExp b (C₀ - A₄ + 1) (y02 - y13 + y23) (y14 - y13) +
      denExp b (C₃ + A₄ - C₀ - 1) y02 (y24 - y23))
    (fun t => by simp only [numExp, denExp]; push_cast; ring)
    (fun t => by simp only [phiNum, phiDen, exp_add]; ring)
    (by simp only [numExp, denExp]; push_cast; ring)]
  have hp : phiAt b (y14 - y24 - y13 + y23) (C₃ + C₄ - 1) ≠ 0 :=
    phiAt_ne_zero hb (by rw [abs_lt]; constructor <;> linarith)
  rw [show -y23 - -y24 - (y13 - y23 - y14 + y24) = y14 - y13 by ring,
    show -y23 - -y24 = y24 - y23 by ring,
    show -(y13 - y23 - y14 + y24) = y14 - y24 - y13 + y23 by ring,
    show 1 - A₄ - A₃ + (C₃ + C₄) = 1 + C₃ + C₄ - A₃ - A₄ by ring,
    show 1 - A₄ - A₃ = -(A₃ + A₄ - 1) by ring]
  simp only [phiNum, phiDen, exp_add]
  field_simp

/-- The case of the edge `23`. -/
theorem fiveTerm_two_three (hb : 0 < b) {A₀ A₁ C₀ C₁ C₄ : ℝ} (hA₀ : 0 < A₀)
    (hA₀' : A₀ < 1) (hA₁ : 0 < A₁) (hA₁' : A₁ < 1) (hC : 0 < C₀ + C₁)
    (hC' : C₀ + C₁ < A₀ + A₁) :
    ∀ y03 y12 y13 y24 y34 : ℝ,
      ∫ t : ℝ, phiNum b A₀ C₀ (y12 - y13) (t + (-y24 - y03)) *
          phiDen b A₁ C₁ (y12 - y13) (t + -y13) *
          phiNum b (C₀ + C₁ - 1) C₄ (t - y24) (y34 - y24) =
        exp (I * (betaPhase b : ℝ)) *
          exp (I * ((2 * π * phiHalfWidth b ^ 2 * (C₀ + C₁) * (1 - A₀)) : ℝ)) *
          (phiDen b (A₀ + A₁ - 1) (C₁ - C₄ + A₀ - 1) (y03 + y12 - y13) (y24 + y03 - y13) *
          phiNum b (1 + C₀ + C₁ - A₀ - A₁) (C₄ - A₀ + 1) y03 (y34 + y03 - y13)) := by
  have key := @integral_pair_eq b hb
  intro y03 y12 y13 y24 y34
  rw [key A₀ A₁ (C₀ + C₁) (-y24 - y03) (-y13) (y24 - y34) hA₀ hA₀' hA₁ hA₁' hC hC'
    (fun t => numExp b C₀ (y12 - y13) (t + (-y24 - y03)) +
      denExp b C₁ (y12 - y13) (t + -y13) + numExp b C₄ (t - y24) (y34 - y24)) _
    (phiAt b (y34 - y24) (C₀ + C₁ - 1))
    (I * (2 * π * phiHalfWidth b ^ 2 * (C₀ + C₁) * (1 - A₀) : ℝ) +
      denExp b (C₁ - C₄ + A₀ - 1) (y03 + y12 - y13) (y24 + y03 - y13) +
      numExp b (C₄ - A₀ + 1) y03 (y34 + y03 - y13))
    (fun t => by simp only [numExp, denExp]; push_cast; ring)
    (fun t => by simp only [phiNum, phiDen, exp_add]; ring)
    (by simp only [numExp, denExp]; push_cast; ring)]
  have hp : phiAt b (y34 - y24) (C₀ + C₁ - 1) ≠ 0 :=
    phiAt_ne_zero hb (by rw [abs_lt]; constructor <;> linarith)
  rw [show -y13 - (-y24 - y03) - (y24 - y34) = y34 + y03 - y13 by ring,
    show -y13 - (-y24 - y03) = y24 + y03 - y13 by ring,
    show -(y24 - y34) = y34 - y24 by ring,
    show 1 - A₀ - A₁ + (C₀ + C₁) = 1 + C₀ + C₁ - A₀ - A₁ by ring,
    show 1 - A₀ - A₁ = -(A₀ + A₁ - 1) by ring]
  simp only [phiNum, phiDen, exp_add]
  field_simp

/-- The case of the edge `24`. -/
theorem fiveTerm_two_four (hb : 0 < b) {A₀ A₁ C₀ C₁ C₃ : ℝ} (hA₀ : 0 < A₀)
    (hA₀' : A₀ < 1) (hA₁ : 0 < A₁) (hA₁' : A₁ < 1) (hC : 0 < C₀ + C₁)
    (hC' : C₀ + C₁ < A₀ + A₁) :
    ∀ y04 y12 y14 y23 y34 : ℝ,
      ∫ t : ℝ, phiNum b A₀ C₀ (y12 - t) (y04 + y23 - t) * phiDen b A₁ C₁ (y12 - t) (y14 - t) *
          phiDen b (A₀ + A₁ - 1 - C₀ - C₁) C₃ (t - y23) (y34 - y23) =
        exp (I * (betaPhase b : ℝ)) *
          exp (I * ((2 * π * phiHalfWidth b ^ 2 * (C₀ + C₁) * (1 - A₀)) : ℝ)) *
          (phiDen b (A₀ + A₁ - 1) (C₁ + C₃) (y12 - y23) (y14 - y04 - y23) *
          phiDen b (1 - C₀ - C₁) (C₃ - A₀ + 1) y04 (y34 + y04 - y14)) := by
  have key := @integral_pair_eq b hb
  intro y04 y12 y14 y23 y34
  rw [← integral_neg_eq_self (f := fun t : ℝ => phiNum b A₀ C₀ (y12 - t) (y04 + y23 - t) * _ * _)]
  rw [key A₀ A₁ (C₀ + C₁) (y04 + y23) y14 (y14 - y04 - y34) hA₀ hA₀' hA₁ hA₁' hC hC'
    (fun t => numExp b C₀ (y12 - -t) (y04 + y23 - -t) +
      denExp b C₁ (y12 - -t) (y14 - -t) + denExp b C₃ (-t - y23) (y34 - y23)) _
    (phiAt b (y34 - y23) (-(A₀ + A₁ - 1 - C₀ - C₁)))⁻¹
    (I * (2 * π * phiHalfWidth b ^ 2 * (C₀ + C₁) * (1 - A₀) : ℝ) +
      denExp b (C₁ + C₃) (y12 - y23) (y14 - y04 - y23) +
      denExp b (C₃ - A₀ + 1) y04 (y34 + y04 - y14))
    (fun t => by simp only [numExp, denExp]; push_cast; ring)
    (fun t => by simp only [phiNum, phiDen, exp_add, sub_neg_eq_add, add_comm t]; ring)
    (by simp only [numExp, denExp]; push_cast; ring)]
  have hp : phiAt b (y34 - y23) (-(A₀ + A₁ - 1 - C₀ - C₁)) ≠ 0 :=
    phiAt_ne_zero hb (by rw [abs_lt]; constructor <;> linarith)
  rw [show y14 - (y04 + y23) - (y14 - y04 - y34) = y34 - y23 by ring,
    show y14 - (y04 + y23) = y14 - y04 - y23 by ring,
    show -(y14 - y04 - y34) = y34 + y04 - y14 by ring,
    show 1 - A₀ - A₁ + (C₀ + C₁) = -(A₀ + A₁ - 1 - C₀ - C₁) by ring,
    show 1 - A₀ - A₁ = -(A₀ + A₁ - 1) by ring,
    show C₀ + C₁ - 1 = -(1 - C₀ - C₁) by ring]
  simp only [phiDen, exp_add]
  field_simp

end QuantumTeichmuller
