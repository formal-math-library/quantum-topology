/-
The change of the Pontryagin number through the rotation factor of the change of framing.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.FramingNumber
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingVariation.Rows

/-!
# The rotation factor and the Pontryagin number

A change of frame is a lower triangular one times the rotation factor, and the triangular one
does not move the Pontryagin number.  So the numbers of two framings standard at infinity differ
by the integral of `tr (a ∧ a ∧ a)` for the rotation factor alone.

## Main results

* `Manifold3.KKT.sub_eq_integral_turningFactor`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

noncomputable section

namespace Manifold3.KKT

/-- The triangular factor has no entries above the diagonal. -/
theorem triangularEntry_eq_zero {r : Fin 3 → R3} (hr : 0 < tripleDet (r 0) (r 1) (r 2))
    {i j : Fin 3} (hij : i < j) : triangularEntry r i j = 0 := by
  have hh := orthonormal_iff_ite.1 (isFrame_rowFrame hr).1
  have e0 : r 0 = ‖r 0‖ • rowFrame r 0 := by
    simp [rowFrame, smul_smul, norm_ne_zero_iff.2 (firstRow_ne_zero hr)]
  have e1 : r 1 = ⟪‖r 0‖⁻¹ • r 0, r 1⟫ • rowFrame r 0 + ‖secondRest r‖ • rowFrame r 1 := by
    simp only [rowFrame, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul ‖secondRest r‖,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (secondRest_ne_zero hr)), one_smul]
    simp [secondRest]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  · exact (congrArg (⟪·, rowFrame r 1⟫) e0).trans (by simp [real_inner_smul_left, hh])
  · exact (congrArg (⟪·, rowFrame r 2⟫) e0).trans (by simp [real_inner_smul_left, hh])
  · exact (congrArg (⟪·, rowFrame r 2⟫) e1).trans
      (by simp [inner_add_left, real_inner_smul_left, hh])

/-- The endomorphism with orthonormal rows takes them to the standard vectors. -/
theorem rowEnd_frame {h : Fin 3 → R3} (hh : IsFrame h) (j : Fin 3) :
    rowEnd h (h j) = EuclideanSpace.single j 1 := by
  ext i
  rw [rowEnd_apply, orthonormal_iff_ite.1 hh.1, PiLp.single_apply]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {τ τ' : (x : M) → R3 ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {e : R3 → M} {r p p' : ℝ}

/-- **The difference of the numbers through the rotation factor.** -/
theorem sub_eq_integral_turningFactor
    (huniq : ∀ σ p₁ p₂, IsAsymptoticFramingNumber o e r σ p₁ →
      IsAsymptoticFramingNumber o e r σ p₂ → p₁ = p₂)
    (hp : IsAsymptoticFramingNumber o e r τ p) (hp' : IsAsymptoticFramingNumber o e r τ' p') :
    p' - p = -(1 / (24 * Real.pi ^ 2)) * Manifold.integral (𝓡 3) o
      (cubeTraceForm (turningFactor fun x => endRows (endRatio e τ τ' x))) := by
  have hs := hp.1
  have hs' := hp'.1
  set g := endRatio e τ τ' with hg_def
  set rows : M → Fin 3 → R3 := fun x => endRows (g x) with hrows_def
  have hdg := det_endRatio_pos (e := e) hs hs'
  have hdet : ∀ x, 0 < tripleDet (rows x 0) (rows x 1) (rows x 2) := fun x => by
    simp only [hrows_def, tripleDet_endRows]
    exact hdg x
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g := contMDiff_endRatio hs hs'
  set R := turningFactor rows with hR_def
  have hR : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ R :=
    contMDiff_turningFactor hdet (endRows.contDiff.comp_contMDiff hg)
  have hdR : ∀ x, 0 < (R x).det := fun x => by
    simp only [hR_def, det_turningFactor (hdet x), zero_lt_one]
  have hbR : ∀ x, IsUnit (R x) := fun x => isUnit_of_bijective (bijective_of_det_pos (hdR x))
  set T : M → EndThree := fun x => g x * Ring.inverse (R x) with hT_def
  have hTR : (fun x => T x * R x) = g := funext fun x => by
    simp only [hT_def, mul_assoc, Ring.inverse_mul_cancel _ (hbR x), mul_one]
  have hT : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ T := fun x => by
    obtain ⟨u, hu⟩ := hbR x
    exact (hg x).clm_comp
      ((hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (R x)).comp_contMDiffAt
        (hR x))
  have hdT : ∀ x, 0 < (T x).det := fun x => by
    have h : (T x).det * (R x).det = (g x).det := by
      rw [← congrFun hTR x]
      exact (map_mul LinearMap.det (T x : R3 →ₗ[ℝ] R3) (R x : R3 →ₗ[ℝ] R3)).symm
    rw [show (R x).det = 1 from det_turningFactor (hdet x), mul_one] at h
    rw [h]
    exact hdg x
  have hR1 : ∀ w, ‖w‖ < r → R (e w) = 1 := fun w hw => by
    have hg1 : g (e w) = 1 := endRatio_eq_one hs hs' hw
    show rowEnd (rowFrame (endRows (g (e w)))) = 1
    rw [hg1, endRows_one, rowFrame_standard, ← endRows_one, rowEnd_endRows]
  have hT1 : ∀ w, ‖w‖ < r → T (e w) = 1 := fun w hw => by
    simp only [hT_def, hR1 w hw, Ring.inverse_one, mul_one]
    exact endRatio_eq_one hs hs' hw
  have htri : ∀ x, (endMatrix (T x)).BlockTriangular OrderDual.toDual := fun x i j hij => by
    rw [endMatrix_apply]
    have hinv : Ring.inverse (R x) (EuclideanSpace.single j 1) = rowFrame (rows x) j := by
      rw [← rowEnd_frame (isFrame_rowFrame (hdet x)) j]
      exact ringInverse_apply (hbR x) _
    show g x (Ring.inverse (R x) (EuclideanSpace.single j 1)) i = 0
    rw [hinv, ← rowEnd_endRows (g x), rowEnd_apply]
    exact triangularEntry_eq_zero (hdet x) (OrderDual.toDual_lt_toDual.1 hij)
  have hzero : Manifold.integral (𝓡 3) o (cubeTraceForm T) = 0 := by
    have e0 : cubeTraceForm T = 0 := funext fun x =>
      cubeTraceForm_eq_zero_of_blockTriangular ((hT x).mdifferentiableAt (by simp))
        (bijective_of_det_pos (hdT x)) OrderDual.toDual.injective htri
    rw [e0, Manifold.integral]
    split_ifs
    · exact finsum_eq_zero_of_forall_eq_zero fun c =>
        setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _
    · rfl
  rw [sub_eq_integral_endRatio (huniq τ') hp hp']
  congr 1
  have h := integral_cubeTraceForm_mul hT hdT hT1 hR hdR hR1 hp (huniq _)
  rw [hTR, hzero, zero_add] at h
  exact h

end Manifold3.KKT

end
