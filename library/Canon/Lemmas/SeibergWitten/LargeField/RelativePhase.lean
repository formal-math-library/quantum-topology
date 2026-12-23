/-
The phases of spinors relative to each other.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingQuotient

/-!
# Relative phases

The parts `α` of two pairs are sections of one complex line bundle, so they have a quotient where
they are not zero. We take it up to a positive factor.

## Main definition

* `SeibergWitten.LargeField.phase v n z w`: the phase of the pair `z` relative to `w`.
-/

open Complex Filter Manifold MonopoleFloer Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} {v n : Y → Fin 3 → ℝ} {y : Y}

/-- The quotient of the parts `α` of the pairs `z` and `w`, up to a positive factor. -/
def phase (v n : Y → Fin 3 → ℝ) (z w : MonopoleFloer.Field Y) (y : Y) : ℂ :=
  spinorInner (n y) (alphaPart (v y) (n y) (z.2 y)) (alphaPart (v y) (n y) (w.2 y))

section Algebra

variable (hv : v y ⬝ᵥ v y = 1) (hn : n y ⬝ᵥ n y = 1) {z w x : MonopoleFloer.Field Y}
include hv hn

theorem norm_phase : ‖phase v n z w y‖ =
    ‖alphaPart (v y) (n y) (z.2 y)‖ * ‖alphaPart (v y) (n y) (w.2 y)‖ :=
  SpinorFlow.norm_spinorInner_eq hn (imQ_mul_alphaPart hv hn) (imQ_mul_alphaPart hv hn)

theorem phase_ne_zero (hz : alphaPart (v y) (n y) (z.2 y) ≠ 0)
    (hw : alphaPart (v y) (n y) (w.2 y) ≠ 0) : phase v n z w y ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_phase hv hn]
  exact mul_ne_zero (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hw)

theorem phase_self : phase v n w w y = (‖alphaPart (v y) (n y) (w.2 y)‖ ^ 2 : ℝ) := by
  obtain ⟨q, h1, hq⟩ := SpinorFlow.exists_unit_spinor hv hn
  rw [phase, spinorInner_eq_mul hn h1 hq (imQ_mul_alphaPart hv hn) (imQ_mul_alphaPart hv hn),
    mul_conj, normSq_eq_norm_sq, spinorInner_eq_spinorQuotient,
    norm_spinorQuotient hn hq (imQ_mul_alphaPart hv hn) h1]

theorem phase_mul_phase :
    phase v n z w y * phase v n w x y = phase v n w w y * phase v n z x y := by
  obtain ⟨q, h1, hq⟩ := SpinorFlow.exists_unit_spinor hv hn
  have h (z w : MonopoleFloer.Field Y) := spinorInner_eq_mul hn h1 hq
    (imQ_mul_alphaPart hv hn (φ := z.2 y)) (imQ_mul_alphaPart hv hn (φ := w.2 y))
  rw [phase, phase, phase, phase, h, h, h, h]
  ring

end Algebra

/-- The phases of continuous families are continuous. -/
theorem continuous_phase {X : Type*} [TopologicalSpace X] [TopologicalSpace Y] (hv : Continuous v)
    (hn : Continuous n) {f : X → Y} (hf : Continuous f) {z w : X → MonopoleFloer.Field Y}
    (hz : Continuous fun x => (z x).2 (f x)) (hw : Continuous fun x => (w x).2 (f x)) :
    Continuous fun x => phase v n (z x) (w x) (f x) := by
  have h1 : Continuous fun x => imQ (v (f x)) := imQCLM.continuous.comp (hv.comp hf)
  have h2 : Continuous fun x => imQ (n (f x)) := imQCLM.continuous.comp (hn.comp hf)
  have h (φ : X → ℍ[ℝ]) (hφ : Continuous φ) :
      Continuous fun x => alphaPart (v (f x)) (n (f x)) (φ x) :=
    (hφ.sub ((h1.mul hφ).mul h2)).const_smul (1 / 2 : ℝ)
  have h3 : Continuous fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] => spinorInner p.1 p.2.1 p.2.2 :=
    Continuous.spinorInner continuous_fst (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)
  exact h3.comp ((hn.comp hf).prodMk ((h _ hz).prodMk (h _ hw)))

end SeibergWitten.LargeField
