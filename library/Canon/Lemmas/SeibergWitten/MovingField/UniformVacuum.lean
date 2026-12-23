/-
Fields with bounded derivatives are squares of spinors with bounded derivatives.
-/
import Canon.Lemmas.SeibergWitten.MovingField.VacuumFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Vacua with uniform bounds

A field on `ℂ × ℂ` with bounded derivatives, whose length is bounded below and whose direction stays
away from one direction of the axis, is the square of a spinor, the derivatives of which have bounds
that depend on those of the field only.

## Main result

* `SeibergWitten.MovingField.exists_isVacuumOn_of_bounds`: **the vacuum.**
-/

open Complex Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

/-- A function which is smooth on the positive numbers agrees away from zero with a smooth one. -/
theorem exists_contDiff_eqOn_Ici {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ EqOn φ g (Ici ε) := by
  refine ⟨fun x => Real.smoothTransition (2 * x / ε - 1) * g x,
    contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · rcases lt_or_ge x (ε / 2) with h | h
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact sub_nonpos.2 ((div_le_one hε).2 (by linarith [mem_Iio.1 hy]))
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp x (by fun_prop)).mul
        (hg.contDiffAt (Ioi_mem_nhds (by linarith)))
  · simp only
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    exact le_sub_iff_add_le.2 ((le_div_iff₀ hε).2 (by linarith [mem_Ici.1 hx]))

/-- The case of a field that stays away from the negative direction. -/
private theorem exists_isVacuumOn_of_add (D : ℝ) : ∃ D' : ℝ, ∀ {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ}
    {w : ℂ × ℂ → ℂ}, IsOpen U → ContDiffOn ℝ ∞ c U → ContDiffOn ℝ ∞ w U →
      (∀ p ∈ U, 1 ≤ D * (c p ^ 2 + 4 * ‖w p‖ ^ 2) ∧ ∀ n ≤ 3,
        ‖iteratedFDeriv ℝ n c p‖ ≤ D ∧ ‖iteratedFDeriv ℝ n w p‖ ≤ D) →
      (∀ p ∈ U, 1 ≤ D * (√(c p ^ 2 + 4 * ‖w p‖ ^ 2) + c p)) →
      ∃ s t : ℂ × ℂ → ℂ, IsVacuumOn D' U s t ∧
        ∀ p ∈ U, ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = c p ∧ conj (s p) * t p = w p := by
  set E : ℝ := max D 1
  have hE : 0 < E := lt_max_of_lt_right one_pos
  have hroot : ContDiffOn ℝ ∞ (fun x : ℝ => √(x / 2)) (Ioi 0) :=
    (contDiffOn_id.div_const 2).sqrt fun x hx => (half_pos hx).ne'
  obtain ⟨φ, hφ, hφ'⟩ := exists_contDiff_eqOn_Ici hroot (inv_pos.2 hE)
  obtain ⟨χ, hχ, hχ'⟩ := exists_contDiff_eqOn_Ici
    (hroot.inv fun x hx => (Real.sqrt_pos.2 (half_pos hx)).ne') (inv_pos.2 hE)
  let m : ℂ × ℂ → ℝ := fun z => √(‖z.1‖ ^ 2 + 4 * ‖z.2‖ ^ 2) + z.1.re
  have hsq : ContDiff ℝ ∞ fun z : ℂ × ℂ => ‖z.1‖ ^ 2 + 4 * ‖z.2‖ ^ 2 :=
    (contDiff_fst.norm_sq ℝ).add (contDiff_const.mul (contDiff_snd.norm_sq ℝ))
  have hsqrt : ContDiffOn ℝ ∞ (fun z : ℂ × ℂ => √(‖z.1‖ ^ 2 + 4 * ‖z.2‖ ^ 2)) {0}ᶜ :=
    hsq.contDiffOn.sqrt fun z hz h0 => hz <| Prod.ext
      (norm_eq_zero.1 (by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]))
      (norm_eq_zero.1 (by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]))
  have hm : ContDiffOn ℝ ∞ m {0}ᶜ :=
    hsqrt.add (reCLM.contDiff.comp contDiff_fst).contDiffOn
  obtain ⟨C₁, h₁⟩ := exists_norm_iteratedFDeriv_le (ψ := fun z => (φ (m z) : ℂ))
    (ofRealCLM.contDiff.comp_contDiffOn (hφ.comp_contDiffOn hm)) (4 * E)
  obtain ⟨C₂, h₂⟩ := exists_norm_iteratedFDeriv_le (ψ := fun z => z.2 * (χ (m z) : ℂ))
    (contDiff_snd.contDiffOn.mul
      (ofRealCLM.contDiff.comp_contDiffOn (hχ.comp_contDiffOn hm))) (4 * E)
  refine ⟨max (2 * E) (max C₁ C₂), fun {U c w} hU hc hw hb h => ?_⟩
  have hv : IsVacuumOn (4 * E) U (fun p => (c p : ℂ)) w :=
    { isOpen := hU
      contDiffOn_fst := ofRealCLM.contDiff.comp_contDiffOn hc
      contDiffOn_snd := hw
      one_le := fun p hp => by
        have h1 := (hb p hp).1
        have h2 : D * (c p ^ 2 + 4 * ‖w p‖ ^ 2) ≤ E * (c p ^ 2 + 4 * ‖w p‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        rw [norm_real, Real.norm_eq_abs, sq_abs]
        nlinarith [mul_nonneg hE.le (sq_nonneg (c p))]
      norm_iteratedFDeriv_le := fun p hp n hn => by
        have h1 := (hb p hp).2 n hn
        have h2 : D ≤ 4 * E := (le_max_left _ _).trans (by linarith)
        refine ⟨?_, h1.2.trans h2⟩
        rw [show (fun p => (c p : ℂ)) = ofRealLI ∘ c from rfl,
          ofRealLI.norm_iteratedFDeriv_comp_left (hc.contDiffAt (hU.mem_nhds hp))
            (by exact_mod_cast le_top)]
        exact h1.1.trans h2 }
  have hx (p) (hp : p ∈ U) : E⁻¹ ≤ m (c p, w p) ∧
      (m (c p, w p) - c p) ^ 2 = c p ^ 2 + 4 * ‖w p‖ ^ 2 ∧ |c p| ≤ m (c p, w p) - c p := by
    have h1 : m (c p, w p) = √(c p ^ 2 + 4 * ‖w p‖ ^ 2) + c p := by
      simp only [m, norm_real, Real.norm_eq_abs, sq_abs, ofReal_re]
    have h2 : |c p| ≤ √(c p ^ 2 + 4 * ‖w p‖ ^ 2) :=
      Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
    rw [h1, add_sub_cancel_right, Real.sq_sqrt (by positivity)]
    refine ⟨(inv_le_iff_one_le_mul₀' hE).2 ((h p hp).trans ?_), rfl, h2⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [neg_abs_le (c p)])
  have hst (p) (hp : p ∈ U) : ‖(φ (m (c p, w p)) : ℂ)‖ ^ 2 = m (c p, w p) / 2 ∧
      ‖w p * (χ (m (c p, w p)) : ℂ)‖ ^ 2 = m (c p, w p) / 2 - c p ∧
      conj (φ (m (c p, w p)) : ℂ) * (w p * (χ (m (c p, w p)) : ℂ)) = w p := by
    obtain ⟨h1, h2, -⟩ := hx p hp
    set x := m (c p, w p)
    have h0 : 0 < x / 2 := half_pos ((inv_pos.2 hE).trans_le h1)
    have h3 : (√(x / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 h0).ne'
    rw [show φ x = √(x / 2) from hφ' h1, show χ x = (√(x / 2))⁻¹ from hχ' h1, norm_mul, mul_pow,
      norm_real, norm_real, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt h0.le, conj_ofReal, ofReal_inv]
    refine ⟨rfl, ?_, by field_simp⟩
    rw [← div_eq_mul_inv, div_eq_iff h0.ne']
    linear_combination -h2 / 4
  refine ⟨fun p => φ (m (c p, w p)), fun p => w p * χ (m (c p, w p)),
    ⟨hU, (h₁ hv).1, (h₂ hv).1, fun p hp => ?_, fun p hp n hn => ⟨((h₁ hv).2 p hp n hn).trans ?_,
      ((h₂ hv).2 p hp n hn).trans ?_⟩⟩, fun p hp => ⟨?_, (hst p hp).2.2⟩⟩
  · obtain ⟨h1, -, h2⟩ := hx p hp
    rw [(hst p hp).1, (hst p hp).2.1]
    set x := m (c p, w p)
    have h3 : 1 ≤ E * x := (inv_le_iff_one_le_mul₀' hE).1 h1
    have h4 : E * x ≤ 2 * E * (x / 2 + (x / 2 - c p)) := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_of_abs_le h2) hE.le, le_abs_self (c p)]
    exact (h3.trans h4).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [abs_nonneg (c p)]))
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [(hst p hp).1, (hst p hp).2.1, sub_sub_cancel]

/-- **A vacuum with uniform bounds** for a field whose direction stays away from one direction of
the axis. -/
theorem exists_isVacuumOn_of_bounds (D : ℝ) : ∃ D' : ℝ, ∀ {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ}
    {w : ℂ × ℂ → ℂ}, IsOpen U → ContDiffOn ℝ ∞ c U → ContDiffOn ℝ ∞ w U →
      (∀ p ∈ U, 1 ≤ D * (c p ^ 2 + 4 * ‖w p‖ ^ 2) ∧ ∀ n ≤ 3,
        ‖iteratedFDeriv ℝ n c p‖ ≤ D ∧ ‖iteratedFDeriv ℝ n w p‖ ≤ D) →
      (∀ p ∈ U, 1 ≤ D * (√(c p ^ 2 + 4 * ‖w p‖ ^ 2) + c p)) ∨
        (∀ p ∈ U, 1 ≤ D * (√(c p ^ 2 + 4 * ‖w p‖ ^ 2) - c p)) →
      ∃ s t : ℂ × ℂ → ℂ, IsVacuumOn D' U s t ∧
        ∀ p ∈ U, ‖s p‖ ^ 2 - ‖t p‖ ^ 2 = c p ∧ conj (s p) * t p = w p := by
  obtain ⟨D', hD'⟩ := exists_isVacuumOn_of_add D
  refine ⟨D', fun {U c w} hU hc hw hb h => h.elim (hD' hU hc hw hb) fun h => ?_⟩
  obtain ⟨s, t, hv, hst⟩ := hD' (c := fun p => -c p) (w := fun p => conj (w p)) hU hc.neg
    (conjCLE.contDiff.comp_contDiffOn hw) (fun p hp => ⟨by simpa using (hb p hp).1, fun n hn => by
      rw [show (fun p => -c p) = LinearIsometryEquiv.neg ℝ ∘ c from rfl,
        show (fun p => conj (w p)) = conjLIE ∘ w from rfl,
        LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
        LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
      exact (hb p hp).2 n hn⟩) fun p hp => by simpa [sub_eq_add_neg] using h p hp
  refine ⟨t, s, ⟨hU, hv.contDiffOn_snd, hv.contDiffOn_fst, fun p hp => ?_, fun p hp n hn =>
    (hv.norm_iteratedFDeriv_le p hp n hn).symm⟩, fun p hp => ⟨?_, ?_⟩⟩
  · exact (hv.one_le p hp).trans_eq (by rw [add_comm])
  · linarith [(hst p hp).1]
  · simpa [mul_comm] using congrArg conj (hst p hp).2

end SeibergWitten.MovingField
