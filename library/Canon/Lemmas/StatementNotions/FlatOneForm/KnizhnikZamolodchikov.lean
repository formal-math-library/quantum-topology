import Canon.Lemmas.KZ.MalcevIsoFlat
import Canon.Lemmas.StatementNotions.FlatOneForm.Coordinates
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Knizhnik–Zamolodchikov form is flat

## Main results

* `StatementNotions.isFlatOneForm_knizhnikZamolodchikov`
-/

open ChordDiagram.DrinfeldKohnoLieAlgebra
open scoped ContDiff

noncomputable section

namespace StatementNotions

variable {n : ℕ}

/-- The tuples of distinct complex numbers are open. -/
theorem isOpen_distinct (n : ℕ) : IsOpen {q : Fin n → ℂ | ∀ i j, i ≠ j → q i ≠ q j} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- The form `c d log (z i - z j)` on all of `ℂⁿ`, where it vanishes for `z i = z j`. -/
def logForm (c : ℂ) (i j : Fin n) (w : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  (c * (w i - w j)⁻¹) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i -
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j)

/-- The form `c d log (z i - z j)` is smooth where `z i ≠ z j`. -/
theorem contDiffOn_logForm (c : ℂ) {i j : Fin n} (h : i ≠ j) :
    ContDiffOn ℂ ∞ (logForm c i j) {q | ∀ i j, i ≠ j → q i ≠ q j} := by
  have h1 : ContDiffOn ℂ ∞ (fun w : Fin n → ℂ => c * (w i - w j)⁻¹)
      {q | ∀ i j, i ≠ j → q i ≠ q j} :=
    contDiffOn_const.mul (((contDiff_apply ℂ ℂ i).sub (contDiff_apply ℂ ℂ j)).contDiffOn.inv
      fun q hq => sub_ne_zero.2 (hq i j h))
  exact h1.smul contDiffOn_const

/-- The form `c d log (z i - z j)` is closed. -/
theorem fderiv_logForm_comm (c : ℂ) {i j : Fin n} {z : Fin n → ℂ} (h : z i ≠ z j)
    (u v : Fin n → ℂ) :
    fderiv ℂ (logForm c i j) z u v = fderiv ℂ (logForm c i j) z v u := by
  have h1 : HasFDerivAt (fun w : Fin n → ℂ => w i - w j)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i -
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) z :=
    (hasFDerivAt_apply i z).sub (hasFDerivAt_apply j z)
  have h2 := (((hasDerivAt_inv (sub_ne_zero.2 h)).comp_hasFDerivAt z h1).const_mul c).smul_const
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j)
  have h3 : fderiv ℂ (logForm c i j) z = _ := h2.fderiv
  rw [h3]
  simp
  ring

/-- **The Knizhnik–Zamolodchikov form is flat.** -/
theorem isFlatOneForm_knizhnikZamolodchikov
    {Ω : {q : Fin n → ℂ // ∀ i j, i ≠ j → q i ≠ q j} → (Fin n → ℂ) →
      ChordDiagram.DrinfeldKohnoLieAlgebra ℂ n}
    (hΩ : ∀ z u, Ω z u = ∑ a : {a : Fin n × Fin n // a.1 < a.2},
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        KnizhnikZamolodchikov.oneForm a.1.1 a.1.2 a.2.ne z u) • gen ℂ a.1.1 a.1.2 a.2.ne) :
    IsFlatOneForm ℂ Ω := by
  refine (isFlatOneForm_iff (isOpen_distinct n) (ι := {a : Fin n × Fin n // a.1 < a.2})
    (T := fun a => gen ℂ a.1.1 a.1.2 a.2.ne)
    (f := fun a => logForm (2 * (Real.pi : ℂ) * Complex.I)⁻¹ a.1.1 a.1.2)
    (fun a => contDiffOn_logForm _ a.2.ne) fun z u => ?_).2 fun z u v => ?_
  · refine (hΩ z u).trans (Finset.sum_congr rfl fun a _ => congrArg (· • _) ?_)
    simp [logForm, KnizhnikZamolodchikov.oneForm, mul_assoc]
  · rw [Finset.sum_eq_zero fun a _ => by
      rw [fderiv_logForm_comm _ (z.2 _ _ a.2.ne) u v, sub_self, zero_smul], zero_add, hΩ, hΩ]
    exact KZ.lie_form_eq_zero z u v

end StatementNotions

end
