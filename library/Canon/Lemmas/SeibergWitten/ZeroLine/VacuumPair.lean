/-
Vacua of a perturbation with a line of zeros across it, in flat coordinates.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.SeibergWitten.ZeroLine.FlatLine

/-!
# Vacua near a line of zeros

In a flat frame a spinor has two parts. A perturbation with the component `c` along a line and the
component `W` across it has a vacuum with the parts `W̄ b / β` and `b β`, where `b` is a unit and
`β² = (√(c² + 4 |W|²) - c) / 2`. It depends continuously on `W`.

## Main definition

* `SeibergWitten.ZeroLine.partsSpinor`: the spinor with given parts.

## Main results

* `SeibergWitten.ZeroLine.parts_of_field`: the parts of a constant spinor in the two line bundles of
  the perturbation.
* `SeibergWitten.ZeroLine.norm_vacuum_sub_le`: the vacua of two perturbations.
* `SeibergWitten.ZeroLine.exists_flatPair_of_le`: fields near a pair of a connection and a spinor.
-/

open Complex MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface
open scoped ComplexConjugate Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The spinor with the parts `α` and `β` in a flat frame. -/
def partsSpinor (m n : Fin 3 → ℝ) (w : ℍ[ℝ]) (α β : ℂ) : ℍ[ℝ] :=
  w * lineValue n α - imQ m * (w * lineValue n β)

variable {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]}

theorem partsSpinor_add (α β α' β' : ℂ) :
    partsSpinor m n w (α + α') (β + β') = partsSpinor m n w α β + partsSpinor m n w α' β' := by
  simp only [partsSpinor, lineValue_add, mul_add]
  abel

theorem partsSpinor_smul (c : ℝ) (α β : ℂ) :
    partsSpinor m n w (c * α) (c * β) = c • partsSpinor m n w α β := by
  simp only [partsSpinor, ← real_smul, lineValue_smul, mul_smul_comm, smul_sub]

theorem partsSpinor_neg (α β : ℂ) : partsSpinor m n w (-α) (-β) = -partsSpinor m n w α β := by
  simp only [partsSpinor, lineValue_neg, mul_neg]
  abel

theorem partsSpinor_sub (α β α' β' : ℂ) :
    partsSpinor m n w (α - α') (β - β') = partsSpinor m n w α β - partsSpinor m n w α' β' := by
  simp only [sub_eq_add_neg, partsSpinor_add, partsSpinor_neg]

section Frame

variable (hw : IsFlatFrame v n 1 (imQ m) w)
include hw

/-- The length of a spinor. -/
theorem norm_partsSpinor_sq (α β : ℂ) : ‖partsSpinor m n w α β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  have h := hw.norm_flatPair_sq !₂[0, α] !₂[0, β]
  have h0 : lineValue v 0 = 0 := by simp [lineValue]
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simpa [flatPair, h0, partsSpinor] using h

theorem norm_partsSpinor_le (α β : ℂ) : ‖partsSpinor m n w α β‖ ≤ ‖α‖ + ‖β‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_partsSpinor_sq hw]
  nlinarith [norm_nonneg α, norm_nonneg β]

/-- The products of a spinor with a vector. -/
theorem imQ_mul_partsSpinor (hvm : v ⬝ᵥ m = 0) (c : ℝ) (x α β : ℂ) :
    imQ (c • v + x.re • m + x.im • (v ⨯₃ m)) * partsSpinor m n w α β * imQ n =
      partsSpinor m n w (-(c * α + I * conj x * β)) (c * β + I * x * α) := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, -⟩ := hw.rules
  obtain ⟨h9, h10, -, -, h13⟩ := hw.rules'
  simp only [star_one, mul_one] at h3 h4 h9
  have h8 : imQ (v ⨯₃ m) = imQ v * imQ m := by
    rw [imQ_mul_imQ_eq, hvm]
    simp
  have h11 : imQ (c • v + x.re • m + x.im • (v ⨯₃ m)) = c • imQ v + imQ m * lineValue v x := by
    have h12 := h4 1
    simp only [mul_one] at h12
    have h14 (a b : Fin 3 → ℝ) : imQ (a + b) = imQ a + imQ b := map_add imQCLM a b
    have h15 (r : ℝ) (a : Fin 3 → ℝ) : imQ (r • a) = r • imQ a := map_smul imQCLM r a
    rw [h14, h14, h15, h15, h15, h8, h12, lineValue_eq]
    simp only [mul_sub, mul_smul_comm, mul_one]
    module
  have h12 (a : ℂ) : lineValue n a * imQ n = lineValue n (-(I * a)) := by
    rw [lineValue_mul_imQ, h7]
  simp only [h11, partsSpinor, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_assoc, h12, h4, h5,
    h9, h10, h13, h7, h3, mul_neg, neg_mul, neg_neg]
  have h14 (a : ℂ) : lineValue n (I * (I * a)) = -lineValue n a := by
    rw [← mul_assoc, I_mul_I, neg_one_mul, lineValue_neg]
  simp only [h14, lineValue_neg, lineValue_add, ← real_smul, lineValue_smul, mul_neg, mul_add,
    mul_smul_comm]
  module

omit hw in
/-- The length of a vector. -/
theorem dotProduct_field (hv : v ⬝ᵥ v = 1) (hm : m ⬝ᵥ m = 1) (hvm : v ⬝ᵥ m = 0) (c : ℝ) (x : ℂ) :
    (c • v + x.re • m + x.im • (v ⨯₃ m)) ⬝ᵥ (c • v + x.re • m + x.im • (v ⨯₃ m)) =
      c ^ 2 + ‖x‖ ^ 2 := by
  have h1 : m ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvm]
  have h2 : (v ⨯₃ m) ⬝ᵥ (v ⨯₃ m) = 1 := by
    rw [cross_dot_cross, hv, hm, hvm, h1]
    norm_num
  have h3 : v ⬝ᵥ (v ⨯₃ m) = 0 := dot_self_cross v m
  have h4 : m ⬝ᵥ (v ⨯₃ m) = 0 := dot_cross_self v m
  have h5 : (v ⨯₃ m) ⬝ᵥ v = 0 := by rw [dotProduct_comm, h3]
  have h6 : (v ⨯₃ m) ⬝ᵥ m = 0 := by rw [dotProduct_comm, h4]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hv, hm, hvm, h1, h2,
    h3, h4, h5, h6, smul_eq_mul, ← normSq_eq_norm_sq, normSq_apply]
  ring

/-- **The parts of the vacuum.** -/
theorem parts_of_field (hm : m ⬝ᵥ m = 1) (hvm : v ⬝ᵥ m = 0) {c l : ℝ} {x b : ℂ} {v' : Fin 3 → ℝ}
    (hl : 0 < l) (hF : c • v + x.re • m + x.im • (v ⨯₃ m) = l • v') (hv' : v' ⬝ᵥ v' = 1) :
    l = √(c ^ 2 + ‖x‖ ^ 2) ∧
      alphaPart v' n (-(imQ m * w * lineValue n b)) =
        partsSpinor m n w (I * conj x * b / (2 * l)) ((l - c) * b / (2 * l)) ∧
      betaPart v' n (-(imQ m * w * lineValue n b)) =
        partsSpinor m n w (-(I * conj x * b / (2 * l))) ((l + c) * b / (2 * l)) := by
  have hl0 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have h1 : l ^ 2 = c ^ 2 + ‖x‖ ^ 2 := by
    rw [← dotProduct_field hw.direction hm hvm, hF, smul_dotProduct, dotProduct_smul, hv']
    simp [sq]
  have h2 : -(imQ m * w * lineValue n b) = partsSpinor m n w 0 b := by
    simp [partsSpinor, lineValue, mul_assoc]
  have h3 : imQ v' * partsSpinor m n w 0 b * imQ n =
      partsSpinor m n w (-(I * conj x * b / l)) (c * b / l) := by
    have h4 := imQ_mul_partsSpinor hw hvm c x 0 b
    have h5 : imQ (l • v') = l • imQ v' := map_smul imQCLM l v'
    rw [hF, h5, smul_mul_assoc, smul_mul_assoc, mul_zero, zero_add, mul_zero, add_zero] at h4
    rw [← inv_smul_smul₀ hl.ne' (imQ v' * _ * _), h4, ← partsSpinor_smul]
    congr 1 <;> push_cast <;> field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, Real.sqrt_sq hl.le]
  · rw [h2, alphaPart, h3, ← partsSpinor_sub, ← partsSpinor_smul]
    congr 1 <;> push_cast <;> field_simp
    ring
  · rw [h2, betaPart, h3, ← partsSpinor_add, ← partsSpinor_smul]
    congr 1 <;> push_cast <;> field_simp
    ring

end Frame

/-- Fields near a pair of a connection and a spinor. -/
theorem exists_flatPair_of_le (hw : IsFlatFrame v n 1 (imQ m) w) {a φ : ℍ[ℝ]} {q α β : ℂ} {r : ℝ}
    (h1 : ‖a + imQ m * lineValue v q‖ ≤ r / 2) (h2 : ‖φ - partsSpinor m n w α β‖ ≤ r / 2) :
    ∃ x y : EuclideanSpace ℂ (Fin 2), WithLp.toLp 2 (a, φ) = flatPair v n 1 (imQ m) w x y ∧
      ‖x - !₂[q, α]‖ ≤ r ∧ ‖y - !₂[0, β]‖ ≤ r := by
  obtain ⟨V, hV⟩ : ∃ V : SpinorPair, V = WithLp.toLp 2 (a, φ) -
      flatPair v n 1 (imQ m) w !₂[q, α] !₂[0, β] := ⟨_, rfl⟩
  have h3 : flatPair v n 1 (imQ m) w (hw.pairIsometry.symm V).fst
      (hw.pairIsometry.symm V).snd = V := hw.pairIsometry.apply_symm_apply V
  have h0 : lineValue v 0 = 0 := by simp [lineValue]
  have h4 : ‖V‖ ≤ r := by
    have h5 : ‖V‖ ^ 2 = ‖a + imQ m * lineValue v q‖ ^ 2 + ‖φ - partsSpinor m n w α β‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, hV]
      simp [flatPair, h0, partsSpinor]
    have h6 := norm_nonneg (a + imQ m * lineValue v q)
    have h7 := norm_nonneg (φ - partsSpinor m n w α β)
    exact abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
  have h5 := hw.norm_flatPair_sq (hw.pairIsometry.symm V).fst (hw.pairIsometry.symm V).snd
  rw [h3] at h5
  refine ⟨!₂[q, α] + (hw.pairIsometry.symm V).fst, !₂[0, β] + (hw.pairIsometry.symm V).snd, ?_, ?_,
    ?_⟩
  · rw [flatPair_add, h3, hV]
    abel
  · rw [add_sub_cancel_left]
    exact (abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg _)).2.trans h4
  · rw [add_sub_cancel_left]
    exact (abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg _)).2.trans h4

section Numbers

/-- Real and imaginary part of a square root. -/
theorem root_parts {c W L : ℝ} (hW : 0 ≤ W) (hL : L = √(c ^ 2 + 4 * W ^ 2)) :
    √((L + c) / 2) ^ 2 - √((L - c) / 2) ^ 2 = c ∧ √((L + c) / 2) * √((L - c) / 2) = W ∧
      √((L - c) / 2) ^ 2 = (L - c) / 2 ∧ |c| ≤ L := by
  have h1 : |c| ≤ L := by
    rw [hL]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg W])
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have h4 : L ^ 2 = c ^ 2 + 4 * W ^ 2 := by rw [hL, Real.sq_sqrt (by positivity)]
  refine ⟨?_, ?_, Real.sq_sqrt (by linarith), h1⟩
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  · rw [← Real.sqrt_mul (by linarith), show (L + c) / 2 * ((L - c) / 2) = W ^ 2 by linarith,
      Real.sqrt_sq hW]

/-- **The vacuum depends continuously on the perturbation.** -/
theorem norm_vacuum_sub_le {c ε L L' : ℝ} {W Z b : ℂ} (hb : ‖b‖ = 1) (hε : ε ≤ 1 / 8)
    (hL : L = √(c ^ 2 + 4 * ‖W‖ ^ 2)) (hL' : L' = √(c ^ 2 + 4 * ‖Z‖ ^ 2)) (hc : c < L')
    (h : ‖W - Z‖ ≤ ε * (L' - c)) : c < L ∧
      ‖conj W * b / √((L - c) / 2) - conj Z * b / √((L' - c) / 2)‖ ≤ 6 * ε * √((L' - c) / 2) ∧
        |√((L - c) / 2) - √((L' - c) / 2)| ≤ 6 * ε * √((L' - c) / 2) := by
  obtain ⟨h1, h2, h3, -⟩ := root_parts (norm_nonneg W) hL
  obtain ⟨h4, h5, h6, -⟩ := root_parts (norm_nonneg Z) hL'
  have h7 : 0 < √((L' - c) / 2) := Real.sqrt_pos.2 (by linarith)
  have h8 := (abs_norm_sub_norm_le W Z).trans h
  have h9 : L' - c = 2 * √((L' - c) / 2) ^ 2 := by rw [h6]; ring
  have h10 := Real.sqrt_nonneg ((L + c) / 2)
  have h11 := Real.sqrt_nonneg ((L - c) / 2)
  have h12 := Real.sqrt_nonneg ((L' + c) / 2)
  have h13 : L ≤ c → √((L - c) / 2) = 0 := fun h => Real.sqrt_eq_zero_of_nonpos (by linarith)
  rw [h9] at h h8
  generalize √((L + c) / 2) = a at *
  generalize √((L' + c) / 2) = a' at *
  generalize √((L - c) / 2) = β at *
  generalize √((L' - c) / 2) = β' at *
  have hε0 : 0 ≤ ε := by
    have := (norm_nonneg _).trans h
    by_contra h0
    nlinarith [pow_pos h7 2]
  have h14 : ((a - a') ^ 2 + (β - β') ^ 2) * ((a + a') ^ 2 + (β + β') ^ 2) =
      4 * (‖W‖ - ‖Z‖) ^ 2 := by
    rw [← h2, ← h5]
    have h15 : a ^ 2 - β ^ 2 - (a' ^ 2 - β' ^ 2) = 0 := by linarith
    linear_combination (a ^ 2 - β ^ 2 - (a' ^ 2 - β' ^ 2)) * h15
  have h16 (x : ℝ) (hx : 0 ≤ x) (hx' : x ^ 2 ≤ (a + a') ^ 2 + (β + β') ^ 2) :
      x * |β - β'| ≤ 4 * ε * β' ^ 2 := by
    have h17 : |x * (β - β')| ≤ 2 * |‖W‖ - ‖Z‖| := by
      rw [← abs_two, ← abs_mul]
      refine sq_le_sq.1 ?_
      nlinarith [mul_le_mul_of_nonneg_left hx' (sq_nonneg (β - β')),
        mul_nonneg (sq_nonneg (a - a')) (add_nonneg (sq_nonneg (a + a')) (sq_nonneg (β + β')))]
    rw [abs_mul, abs_of_nonneg hx] at h17
    linarith
  have h18 : |β - β'| ≤ 4 * ε * β' := by
    have h19 := h16 β' h7.le (by
      linarith [pow_le_pow_left₀ h7.le (le_add_of_nonneg_left h11) 2, sq_nonneg (a + a')])
    refine le_of_mul_le_mul_left (h19.trans_eq ?_) h7
    ring
  have h19 := h16 a h10 (by
    linarith [pow_le_pow_left₀ h10 (le_add_of_nonneg_right h12) 2, sq_nonneg (β + β')])
  have h20 : 0 < β := by
    linarith [(abs_le.1 h18).1, mul_le_mul_of_nonneg_right hε h7.le]
  refine ⟨?_, ?_, h18.trans (by linarith [mul_nonneg hε0 h7.le])⟩
  · by_contra h0
    exact h20.ne' (h13 (by linarith))
  · have h21 : conj W * b / β - conj Z * b / β' =
        b * conj ((W - Z) / β' + W * ((β' - β) / (β * β'))) := by
      have h22 : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 h20.ne'
      have h23 : (β' : ℂ) ≠ 0 := ofReal_ne_zero.2 h7.ne'
      simp only [map_add, map_sub, map_mul, map_div₀, conj_ofReal]
      field_simp
      ring
    have h24 : ‖(W - Z) / β'‖ ≤ 2 * ε * β' := by
      rw [norm_div, norm_real, Real.norm_of_nonneg h7.le, div_le_iff₀ h7]
      linarith
    have h25 : ‖W * ((β' - β) / (β * β'))‖ ≤ 4 * ε * β' := by
      rw [← ofReal_sub, ← ofReal_mul, norm_mul, norm_div, norm_real, norm_real,
        Real.norm_of_nonneg (mul_pos h20 h7).le, Real.norm_eq_abs, abs_sub_comm, ← h2,
        ← mul_div_assoc, div_le_iff₀ (mul_pos h20 h7)]
      linarith [mul_le_mul_of_nonneg_left h19 h20.le]
    rw [h21, norm_mul, hb, one_mul, norm_conj]
    linarith [norm_add_le ((W - Z) / β') (W * ((β' - β) / (β * β')))]

/-- If the component along the line changes slowly, then the component across it is near `μ z̄`. -/
theorem norm_acrossField_sub_le {c : ℝ → ℝ} {μ : ℂ} {δ : ℝ} {p : ℝ × ℂ} (hδ : 0 ≤ δ)
    (h1 : |deriv c p.1| ≤ δ * ‖μ‖) (h2 : c p.1 * |deriv c p.1| ≤ δ * (‖μ‖ ^ 2 * ‖p.2‖)) :
    ‖acrossField c μ p - μ * conj p.2‖ ≤
      δ / 2 * (√(c p.1 ^ 2 + 4 * ‖μ * conj p.2‖ ^ 2) - c p.1) := by
  have h3 : ‖acrossField c μ p - μ * conj p.2‖ ≤ |deriv c p.1| * ‖p.2‖ / 2 := by
    have h4 : ‖I / 2‖ = 1 / 2 := by simp
    rw [acrossField, add_sub_cancel_left, norm_mul, norm_real, h4, Real.norm_eq_abs, abs_mul]
    linarith [mul_le_mul_of_nonneg_left (abs_re_le_norm p.2) (abs_nonneg (deriv c p.1))]
  refine h3.trans ?_
  rw [norm_mul, norm_conj]
  generalize |deriv c p.1| = d at *
  generalize c p.1 = a at *
  have h4 : 0 ≤ ‖μ‖ * ‖p.2‖ := by positivity
  have h5 : d * ‖p.2‖ ≤ δ * (‖μ‖ * ‖p.2‖) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h6 : a * d * ‖p.2‖ ≤ δ * (‖μ‖ * ‖p.2‖) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq ?_
    ring
  set x := ‖μ‖ * ‖p.2‖
  have h7 := Real.sqrt_nonneg (a ^ 2 + 4 * x ^ 2)
  have h8 := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 * x ^ 2 by positivity)
  set L := √(a ^ 2 + 4 * x ^ 2)
  rcases le_or_gt a 0 with ha | ha
  · have h9 : 2 * x ≤ L := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith
  · have h9 : L ≤ a + 2 * x := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have h10 : a ≤ L := Real.le_sqrt_of_sq_le (by nlinarith)
    have h11 : 2 * x ^ 2 ≤ (L - a) * (a + x) := by nlinarith
    refine le_of_mul_le_mul_right ?_ (show 0 < a + x by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h11 hδ, mul_le_mul_of_nonneg_right h5 h4]

end Numbers

end SeibergWitten.ZeroLine
