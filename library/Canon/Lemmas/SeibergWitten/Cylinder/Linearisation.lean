/-
The coordinate frame and periods of the flat cylinder.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ModelAlgebra
import Canon.Lemmas.SeibergWitten.LinearizationSymbol
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The coordinate frame of flat three-space

The coordinate frame of flat three-space has no structure functions, and the direction of its
first field is constant.  A derivative of a function which is periodic in two coordinates and
vanishes at both ends of the third integrates to zero over a period: this removes the divergence
terms in the estimates of operators on necks.

## Main definitions

* `SeibergWitten.Cylinder.tripleSq`: the square of the norm of a triple.

## Main results

* `SeibergWitten.Cylinder.setIntegral_fderiv_eq_zero`: the integral over a period.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

/-- The square of the norm of a triple of a spinor, a one-form and a function. -/
def tripleSq (h : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ℝ :=
  h.1.re ^ 2 + h.1.imI ^ 2 + h.1.imJ ^ 2 + h.1.imK ^ 2 + ∑ k, h.2.1 k ^ 2 + h.2.2 ^ 2

/-- The direction of the first coordinate field. -/
theorem direction_stdFrame :
    direction isLocalFrameOn_stdFrame (stdFrame 0) = fun _ => Pi.single 0 1 := by
  funext y k
  have hc : ∀ j, isLocalFrameOn_stdFrame.coeff j y (stdFrame 0 y) =
      (Pi.single 0 1 : Fin 3 → ℝ) j := fun j => by
    refine (coeff_stdFrame j y _).trans ?_
    simp [stdFrame, diagFrame]
  simp [direction, hc, Fin.sum_univ_three]

/-- The coordinate frame has no structure functions and no spin connection. -/
theorem stdFrame_flat (x : Fin 3 → ℝ) :
    (∀ i j k, structureFunction isLocalFrameOn_stdFrame i j k x = 0) ∧
      (∀ i, spinCoeff isLocalFrameOn_stdFrame i x = 0) ∧
      ∀ (i : Fin 3) (w : ℍ[ℝ]), frameDeriv stdFrame i (fun _ : Fin 3 → ℝ => w) x = 0 := by
  have hc : ∀ i j k, structureFunction isLocalFrameOn_stdFrame i j k x = 0 := fun i j k => by
    simp [structureFunction, mlieBracket_stdFrame]
  exact ⟨hc, fun i => by ext <;> simp [spinCoeff, frameLeviCivitaCoeff, hc],
    fun i w => by simp [frameDeriv_stdFrame_apply]⟩

/-- The square of the norm of triples is continuous. -/
theorem continuous_tripleSq : Continuous tripleSq := by
  have h0 := Quaternion.continuous_re
  have h1 := Quaternion.continuous_imI
  have h2 := Quaternion.continuous_imJ
  have h3 := Quaternion.continuous_imK
  unfold tripleSq
  fun_prop

/-- A derivative integrates to zero over a period of a function with two periods which vanishes
at both ends of the third coordinate. -/
theorem setIntegral_fderiv_eq_zero {G : (Fin 3 → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) {R : ℝ}
    (hR : 0 ≤ R) (hper : ∀ i : Fin 3, i ≠ 2 → ∀ y, G (y + Pi.single i 1) = G y)
    (hend : ∀ y, R ≤ |y 2| → G y = 0) (w : Fin 3 → ℝ) :
    ∫ y in Icc ![0, 0, -R] ![1, 1, R], fderiv ℝ G y w = 0 := by
  have hc : ∀ v, Continuous fun y => fderiv ℝ G y v := fun v =>
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hle : (![0, 0, -R] : Fin 3 → ℝ) ≤ ![1, 1, R] := fun i => by fin_cases i <;> simp [hR]
  have h0 : ∀ i : Fin 3,
      ∫ y in Icc ![0, 0, -R] ![1, 1, R], fderiv ℝ G y (Pi.single i 1) = 0 := fun i => by
    let f : Fin 3 → (Fin 3 → ℝ) → ℝ := Pi.single i G
    let f' : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := Pi.single i (fderiv ℝ G)
    have hsum : ∀ y, ∑ j, f' j y (Pi.single j 1) = fderiv ℝ G y (Pi.single i 1) := fun y => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [f', Pi.single_eq_of_ne hj]) (by simp)]
      simp [f']
    have h := integral_divergence_of_hasFDerivAt_off_countable' _ _ hle f f' ∅ countable_empty
      (fun j => by
        by_cases hj : j = i
        · simpa [f, hj] using hG.continuous.continuousOn
        · simpa [f, Pi.single_eq_of_ne hj, Pi.zero_def] using continuousOn_const)
      (fun y _ j => by
        by_cases hj : j = i
        · simpa [f, f', hj] using (hG.differentiable one_ne_zero y).hasFDerivAt
        · simpa [f, f', Pi.single_eq_of_ne hj, Pi.zero_def] using hasFDerivAt_const (0 : ℝ) y)
      (by simpa only [hsum] using (hc _).continuousOn.integrableOn_compact isCompact_Icc)
    simp only [hsum] at h
    rw [h]
    refine Finset.sum_eq_zero fun j _ => sub_eq_zero.2 (integral_congr_ae (ae_of_all _ fun z => ?_))
    by_cases hj : j = i
    · subst hj
      simp only [f, Pi.single_eq_same]
      by_cases h2 : j = 2
      · subst h2
        rw [hend _ (by simp [le_abs_self]), hend _ (by simp [le_abs_self])]
      · have hval : (![1, 1, R] : Fin 3 → ℝ) j = 1 ∧ (![0, 0, -R] : Fin 3 → ℝ) j = 0 := by
          fin_cases j <;> simp_all
        rw [hval.1, hval.2, ← hper j h2 (j.insertNth 0 z)]
        congr 1
        funext l
        rcases eq_or_ne l j with rfl | hl
        · simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
          simp [hl]
    · simp [f, Pi.single_eq_of_ne hj]
  calc ∫ y in Icc ![0, 0, -R] ![1, 1, R], fderiv ℝ G y w =
        ∫ y in Icc ![0, 0, -R] ![1, 1, R], ∑ i, w i * fderiv ℝ G y (Pi.single i 1) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        conv_lhs => rw [pi_eq_sum_univ' w]
        simp [map_sum]
    _ = ∑ i, w i * ∫ y in Icc ![0, 0, -R] ![1, 1, R], fderiv ℝ G y (Pi.single i 1) := by
        rw [integral_finsetSum _ fun i _ =>
          ((hc _).const_mul (w i)).continuousOn.integrableOn_compact isCompact_Icc]
        simp [integral_const_mul]
    _ = 0 := by simp [h0]


end SeibergWitten.Cylinder
