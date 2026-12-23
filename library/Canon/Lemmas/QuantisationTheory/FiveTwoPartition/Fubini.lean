import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Canon.Lemmas.StateIntegral.Kernel

/-!
# Iterated integrals over coordinate spaces of small dimension

## Main results

* `QuantisationTheory.FiveTwo.integral_fin_three`
* `QuantisationTheory.FiveTwo.integral_fin_succ`
-/

noncomputable section

open MeasureTheory

namespace QuantisationTheory.FiveTwo

/-- The first coordinate can be integrated last. -/
theorem integral_fin_succ {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℂ} (hf : Integrable f) :
    Integrable (fun x : ℝ => ∫ q : Fin n → ℝ, f (Fin.cons x q)) ∧
      (∀ᵐ x : ℝ, Integrable fun q : Fin n → ℝ => f (Fin.cons x q)) ∧
      ∫ p, f p = ∫ x : ℝ, ∫ q : Fin n → ℝ, f (Fin.cons x q) := by
  set E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hE : MeasurePreserving E (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
  have hi : Integrable (f ∘ E) (volume.prod volume) :=
    (hE.integrable_comp_emb E.measurableEmbedding).2 hf
  have he : ∀ p : ℝ × (Fin n → ℝ), E p = Fin.cons p.1 p.2 := fun p => by
    simp [E, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
  simp only [Function.comp_def, he] at hi
  refine ⟨hi.integral_prod_left, hi.prod_right_ae, ?_⟩
  rw [← hE.integral_comp' f]
  simp only [he]
  exact integral_prod _ hi

/-- An integral over three coordinates as an iterated one. -/
theorem integral_fin_three {f : (Fin 3 → ℝ) → ℂ} (hf : Integrable f) :
    Integrable (fun p : ℝ × ℝ => ∫ z : ℝ, f ![p.1, p.2, z]) (volume.prod volume) ∧
      ∫ p, f p = ∫ p : ℝ × ℝ, (∫ z : ℝ, f ![p.1, p.2, z]) ∂(volume.prod volume) := by
  let E : (ℝ × ℝ) × ℝ ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := fun p => ![p.1.1, p.1.2, p.2]
      invFun := fun q => ((q 0, q 1), q 2)
      left_inv := fun p => by simp
      right_inv := fun q => by funext i; fin_cases i <;> rfl
      measurable_toFun := by
        refine measurable_pi_iff.2 fun i => ?_
        fin_cases i <;> simp <;> fun_prop
      measurable_invFun :=
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 2) }
  have hE : MeasurePreserving E ((volume.prod volume).prod volume) volume := by
    refine ⟨E.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [E.map_apply]
    have : E ⁻¹' Set.univ.pi s = ((s 0 ×ˢ s 1) ×ˢ s 2) := by
      ext p
      simp [E, Fin.forall_fin_succ, and_assoc]
    rw [this, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three]
  have hi : Integrable (f ∘ E) ((volume.prod volume).prod volume) :=
    (hE.integrable_comp_emb E.measurableEmbedding).2 hf
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← hE.integral_comp' f]
  exact integral_prod _ hi

/-- The exponentials of negative multiples of the sum of the moduli of the coordinates are
integrable. -/
theorem integrable_exp_neg_sum_abs {n : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    Integrable fun p : Fin n → ℝ => Real.exp (-κ * ∑ i, |p i|) := by
  simp only [Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (f := fun _ : Fin n => fun t : ℝ => Real.exp (-κ * |t|))
    fun _ => StateIntegral.integrable_exp_neg_mul_abs hκ

end QuantisationTheory.FiveTwo

end
