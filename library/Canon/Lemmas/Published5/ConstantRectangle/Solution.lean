/-
The linearised equation along a constant rectangle between lines in the order of their angles.
-/
import Canon.Lemmas.Published5.ConstantRectangle.Ends
import Canon.Lemmas.Published5.StraightRectangle.Section

/-!
# The linearised equation between lines in the order of their angles

In the frame given by the edge form the solutions have to decay at the four ends.  With the weights
of the edge form the equation becomes one with coefficients below `-1/4`, for which the solver of
the strip and the one of the marked points apply.

## Main definition

* `Published5.stripWeight`: the order of the edge form at the two ends of the strip.

## Main results

* `Published5.exists_edge_section`: the linearised equation has a solution for every right-hand
  side.
-/

open scoped ContDiff Real Topology ComplexConjugate
open Set Complex
open FloerAnalysis.Orientation hiding dbar
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open Published5.StraightRectangle hiding sin_mem_slitPlane

noncomputable section

namespace Published5

variable {a l h k : ℝ}

/-- A coefficient with values between `-π/2` and `-m`, for `m` above `1/4`. -/
def negCoefficient (f : ℝ → ℝ) {m : ℝ} (hm : 1 / 4 < m) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ i, ∃ C, ∀ t, |iteratedDeriv i f t| ≤ C) (hfm : ∀ t, f t ∈ Icc (-(π / 2)) (-m)) :
    Coefficient where
  toFun := f
  bound := (m - 1 / 4)⁻¹
  bound_nonneg := inv_nonneg.2 (by linarith)
  smooth := hf
  abs_le_pi t := abs_le.2 ⟨(hfm t).1, (hfm t).2.trans (by linarith [Real.pi_pos])⟩
  bounded := hb
  exists_zeroMode g K δ hg hδ hδ' hK := by
    obtain ⟨c, hc, hcb⟩ := exists_modeSolution hf.continuous (Or.inr fun t => (hfm t).2) hδ.le
      (hδ'.trans_lt hm) hg hK
    refine ⟨c, hc, fun t => (hcb t).trans ?_⟩
    have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
    rw [div_eq_inv_mul]
    gcongr

/-- The weight at the marked points. -/
theorem exists_isWeight_exp {κ : ℝ} (h1 : 1 / 4 < κ) (h2 : κ ≤ π / 2) :
    ∃ A, IsWeight A fun t => Real.exp (-(κ * t)) := by
  refine ⟨negCoefficient (fun _ => -κ) h1 contDiff_const (fun i => ⟨κ, fun t => ?_⟩) fun _ =>
    ⟨neg_le_neg h2, le_rfl⟩, fun t => (Real.exp_pos _).ne', by fun_prop, fun t => ?_⟩
  · have h0 : 0 < κ := by linarith
    rw [iteratedDeriv_const]
    split_ifs
    · rw [abs_neg, abs_of_pos h0]
    · simpa using h0.le
  · refine (((hasDerivAt_id t).const_mul κ).neg.exp).congr_deriv ?_
    simp only [id, mul_one, negCoefficient, Pi.neg_apply]
    ring

/-- The weight of the strip: the order of the edge form at both ends. -/
def stripWeight (a l t : ℝ) : ℝ :=
  Real.exp (-(l * t) - 2 * a * Real.log (Real.cosh (π / 2 * t)))

theorem exists_isWeight_stripWeight (ha : 0 ≤ a) (h1 : 1 / 4 < l - a * π) (h2 : l + a * π ≤ π / 2) :
    ∃ A, IsWeight A (stripWeight a l) := by
  have hb : ∀ t, |bigonFun t| ≤ π / 2 := bigonCoefficient.abs_le_pi
  have hc : ∀ t, Real.cosh (π / 2 * t) ≠ 0 := fun t => (Real.cosh_pos _).ne'
  refine ⟨negCoefficient (fun t => -l + -(2 * a) * bigonFun t) h1
    (contDiff_const.add (contDiff_const.mul contDiff_bigonFun)) (fun i => ?_) fun t => ?_,
    fun t => (Real.exp_pos _).ne', ?_, fun t => ?_⟩
  · obtain ⟨C, hC⟩ := bigonCoefficient.bounded i
    refine ⟨|-l| + |-(2 * a)| * C, fun t => ?_⟩
    have h3 : |-(2 * a) * iteratedDeriv i bigonFun t| ≤ |-(2 * a)| * C := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg _)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact (abs_add_le _ _).trans (add_le_add_right h3 _)
    · rw [iteratedDeriv_const_add hi, iteratedDeriv_const_mul_field]
      exact h3.trans (le_add_of_nonneg_left (abs_nonneg _))
  · have := abs_le.1 (hb t)
    constructor <;> nlinarith
  · exact Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg.sub (contDiff_const.mul
      ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).log hc)))
  · refine (((((hasDerivAt_id t).const_mul l).neg).sub (((((hasDerivAt_id t).const_mul
      (π / 2)).cosh).log (hc t)).const_mul (2 * a))).exp).congr_deriv ?_
    simp only [id, mul_one, negCoefficient, bigonFun, Real.tanh_eq_sinh_div_cosh, stripWeight,
      Pi.sub_apply, Pi.neg_apply]
    ring

/-- At the ends of the strip the edge form has the order of the weight. -/
theorem exists_endLimit_div_stripWeight (a l h : ℝ) (σ : ℤˣ) : ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧
    (∀ s, L s ≠ 0) ∧
    EndLimit (fun p => ((stripWeight a l p.2)⁻¹ : ℝ) * edgeForm a l h p) L σ := by
  obtain ⟨c, hc0, hc⟩ := endLimit_edgeForm a l h σ
  have hφ : ContDiff ℝ ∞ fun s : ℝ => cexp (I * (l + ((σ : ℤ) : ℂ) * (a * π)) * s) :=
    (contDiff_const.mul ofRealCLM.contDiff).cexp
  have hX := (endLimit_cosh σ).comp (Φ := fun x : ℝ × ℂ => cexp (2 * a * Complex.log x.2))
    (isOpen_slitPlane.preimage continuous_snd) (fun x hx => ((contDiffAt_const.mul
      (((contDiffAt_log (n := ∞) hx.2).restrict_scalars ℝ).comp x
        contDiffAt_snd)).cexp).contDiffWithinAt) fun s _ => show (1 / 2 : ℂ) ∈ slitPlane by
          rw [mem_slitPlane_iff]
          norm_num
  refine ⟨_, (contDiff_const.mul hφ).mul (contDiff_const (c := cexp (2 * a * Complex.log (1 / 2)))),
    fun s => mul_ne_zero (mul_ne_zero hc0 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _),
    (endLimit_mul (endLimit_mul hc (EndLimit.of_fst hφ.contDiffOn σ)) hX).congr (T₀ := 0)
      fun p _ _ => ?_⟩
  have e : Complex.log ((Real.exp (-(π / 2 * (((σ : ℤ) : ℝ) * p.2))) : ℂ) *
      (Real.cosh (π / 2 * p.2) : ℂ)) =
        ((-(π / 2 * (((σ : ℤ) : ℝ) * p.2)) + Real.log (Real.cosh (π / 2 * p.2)) : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← ofReal_log (by positivity), Real.log_mul (Real.exp_pos _).ne'
      (Real.cosh_pos _).ne', Real.log_exp]
  simp only [e]
  rw [stripWeight, ← Real.exp_neg, ofReal_exp, mul_right_comm _ (edgeForm a l h p),
    mul_right_comm _ (edgeForm a l h p), ← Complex.exp_add, ← Complex.exp_add, pt_eq]
  congr 2
  push_cast
  linear_combination ((l + ((σ : ℤ) : ℂ) * (a * π)) * p.2) * I_sq

/-- At the marked points it has the order of their weight. -/
theorem exists_endLimit_div_exp (a l : ℝ) (hh : 0 < h) (hk : k = 0 ∨ k = h) : ∃ L : ℝ → ℂ,
    ContDiff ℝ ∞ L ∧ (∀ s, L s ≠ 0) ∧ EndLimit (fun q => ((Real.exp (-(a * π * q.2)))⁻¹ : ℝ) *
      edgeForm a l h (cornerPoint q + (0, k))) L (-1) := by
  obtain ⟨c, hc0, hc⟩ := endLimit_edgeForm_corner a l hh hk
  have hφ : ContDiff ℝ ∞ fun s : ℝ => cexp (I * (a * π) * s) :=
    (contDiff_const.mul ofRealCLM.contDiff).cexp
  refine ⟨_, contDiff_const.mul hφ, fun s => mul_ne_zero hc0 (Complex.exp_ne_zero _),
    (endLimit_mul hc (EndLimit.of_fst hφ.contDiffOn (-1))).congr (T₀ := 0) fun q _ _ => ?_⟩
  rw [← Real.exp_neg, ofReal_exp, mul_right_comm _ (edgeForm a l h _), ← Complex.exp_add, pt_eq]
  congr 2
  push_cast
  linear_combination (a * π * q.2 : ℂ) * I_sq

/-- **Solutions between lines in the order of their angles.**  In the frame given by the edge form
the linearised equation has a solution. -/
theorem exists_edge_section (hh : 0 < h) (h0 : 1 / 4 < a * π) (h1 : 1 / 4 < l - a * π)
    (h2 : l + a * π ≤ π / 2) {G : ℝ × ℝ → ℂ} (hG : ContDiffOn ℝ ∞ G (strip \ {(0, 0), (0, h)}))
    (hGe : ∀ σ, EndLimit G (fun _ => 0) σ)
    (hGc : ∀ k, k = 0 ∨ k = h → EndLimit (fun q => G (cornerPoint q + (0, k))) (fun _ => 0) (-1)) :
    ∃ ζ : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ ζ (strip \ {(0, 0), (0, h)}) ∧
      (∀ t, (ζ (0, t)).im = 0 ∧ (ζ (1, t)).im = 0) ∧ (∀ σ, EndLimit ζ (fun _ => 0) σ) ∧
      (∀ k, k = 0 ∨ k = h → EndLimit (fun q => ζ (cornerPoint q + (0, k))) (fun _ => 0) (-1)) ∧
      ∀ p ∈ strip \ {(0, 0), (0, h)}, ((triangleWeight (p - (0, h)) * triangleWeight p : ℝ) : ℂ) *
        ((‖edgeForm a l h p‖ / edgeForm a l h p)⁻¹ *
          dbar (fun q => ‖edgeForm a l h q‖ / edgeForm a l h q * ζ q) p) = G p := by
  have ha : 0 ≤ a := le_of_lt (pos_of_mul_pos_left (by linarith) Real.pi_pos.le)
  obtain ⟨A, hW⟩ := exists_isWeight_stripWeight ha h1 h2
  obtain ⟨B, hw⟩ := exists_isWeight_exp h0 (by linarith)
  have hWp : ∀ p : ℝ × ℝ, 0 < (stripWeight a l p.2)⁻¹ := fun p => inv_pos.2 (Real.exp_pos _)
  have hwp : ∀ q : ℝ × ℝ, 0 < (Real.exp (-(a * π * q.2)))⁻¹ := fun q => inv_pos.2 (Real.exp_pos _)
  have hK0 := edgeForm_ne_zero a l h
  have hN : ∀ p, (‖edgeForm a l h p‖ : ℂ) ≠ 0 := fun p =>
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hK0 p))
  have hNs : ContDiffOn ℝ ∞ (fun p => (‖edgeForm a l h p‖ : ℂ)) (strip \ {(0, 0), (0, h)}) :=
    ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_edgeForm a l h).norm ℝ fun p _ => hK0 p)
  have hW0 : ∀ p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)},
      ((triangleWeight (p - (0, h)) * triangleWeight p : ℝ) : ℂ) ≠ 0 := fun p hp =>
    ofReal_ne_zero.2 (weights_pos hp).ne'
  obtain ⟨η, η', ⟨hη, hηr, hη0, hηc⟩, ⟨hη', hηr', hηe'⟩, he⟩ := exists_solution_of_isWeight hh hW hw
    (g := fun p => ‖edgeForm a l h p‖ *
      ((triangleWeight (p - (0, h)) * triangleWeight p : ℝ) : ℂ)⁻¹ * G p)
    ((hNs.mul ((ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_weights h)).inv hW0)).mul hG)
    (fun σ => by
      obtain ⟨L, -, hL, hK⟩ := exists_endLimit_div_stripWeight a l h σ
      exact endLimit_datum h hWp hK hL (hGe σ)) fun k hk => by
      obtain ⟨L, -, hL, hK⟩ := exists_endLimit_div_exp a l hh hk
      exact endLimit_datum_corner hh hk hwp hK hL (hGc k hk)
  refine ⟨fun p => (η p + η' p) / ‖edgeForm a l h p‖, (hη.add (hη'.mono sdiff_subset)).mul
    (hNs.inv fun p _ => hN p), fun t => ?_, fun σ => ?_, fun k hk => ?_, fun p hp => ?_⟩
  · simp [div_im, (hηr t).1, (hηr t).2, (hηr' t).1, (hηr' t).2]
  · obtain ⟨L, -, hL, hK⟩ := exists_endLimit_div_stripWeight a l h σ
    refine endLimit_div_norm hWp hK hL ((hηe' σ).congr (T₀ := h + 2) fun p _ ht => ?_)
    rw [hη0 p, zero_add]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · linarith [le_abs_self p.2, show h + 2 ≤ p.2 by simpa using ht]
    · linarith [neg_le_abs p.2, show h + 2 ≤ -p.2 by simpa using ht]
  · obtain ⟨L, -, hL, hK⟩ := exists_endLimit_div_exp a l hh hk
    have hk' := endLimit_comp_cornerPoint (G := fun p => η' (p + (0, k)))
      (hη'.comp (contDiff_id.add contDiff_const).contDiffOn fun p hp =>
        ⟨by simpa using hp.1, mem_univ _⟩)
    refine endLimit_div_norm hwp hK hL ((((hηc k hk).add (endLimit_mul_zero hk' (endLimit_exp
      (show 0 < a * π by linarith) (-1)))).congr_limit fun _ _ => (add_zero _).symm).congr
        (T₀ := 0) fun q _ _ => ?_)
    rw [← Real.exp_neg, mul_add, mul_comm _ (η' _)]
    simp
  · have h3 := dbar_direction hK0 hp.1 (hasFDerivWithinAt_edgeForm hp)
      ((differentiableWithinAt_marked hη hp).fun_add
        ((hη' p hp.1).differentiableWithinAt (by simp)))
    have h4 := hN p
    have h5 := hK0 p
    have h6 := hW0 p hp
    rw [h3, he p hp]
    field_simp

end Published5

end
