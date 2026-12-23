import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Acute
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.FormPairing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.StraightVolume

/-!
# The signed straight volume of null forms

The signed straight volume of the four null forms of an ideal tetrahedron is its volume, with the
sign of their determinant.

## Main results

* `Canon.UpperHalfSpace3.straightVolume_nullForms`
-/

noncomputable section

open MeasureTheory Matrix Set
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3

open Canon.IdealTetrahedron

/-- Four null forms count exactly at the points of the open tetrahedron of their vectors. -/
theorem counted_nullForms_eq_cell {v : Fin 4 → Fin 2 → ℂ} (σ : Equiv.Perm (Fin 4))
    (hv : v 0 0 * v 1 1 ≠ v 0 1 * v 1 0)
    (hdet : (Matrix.of fun k => formCoords (nullForm (v (σ k)))).det ≠ 0) :
    {p | coneSign (fun k => formCoords (nullForm (v (σ k)))) (lorentzPoint p) ≠ 0} = cell v := by
  set w := fun k => formCoords (nullForm (v (σ k)))
  have hsum : ∀ c : Fin 4 → ℝ, formCoords (nullSum (v ∘ σ) c) = ∑ k, c k • w k := fun c => by
    funext q
    fin_cases q <;>
      simp [w, formCoords, nullSum_apply, nullForm_apply, Finset.sum_apply, Complex.re_sum,
        Complex.im_sum]
  rw [← cell_comp_perm v σ]
  ext p
  constructor
  · intro hp
    obtain ⟨c, hc⟩ := exists_coords hdet (lorentzPoint p)
    have hpos : ∀ l, 0 < c l := by
      have h : coneSign w (∑ l, c l • w l) ≠ 0 := hc.symm ▸ hp
      rw [coneSign_sum hdet] at h
      exact (ite_ne_right_iff.1 h).1
    refine ⟨c, hpos, formPoint_eq_of_eq_smul one_pos ?_⟩
    rw [one_smul, ← coordForm_formCoords (isHermitian_nullSum _ _), hsum, hc, lorentzPoint,
      coordForm_formCoords]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [toHermitian, mul_comm]
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h11, hd⟩ := nullSum_pos (v := v ∘ σ) (fun k => (hc k).le) (hc (σ.symm 0))
      (hc (σ.symm 1)) (by simpa using hv)
    show coneSign w (lorentzPoint (formPoint (nullSum (v ∘ σ) c))) ≠ 0
    rw [lorentzPoint, toHermitian_formPoint (isHermitian_nullSum _ _) h11 hd]
    have e : formCoords ((√(nullSum (v ∘ σ) c).det.re)⁻¹ • nullSum (v ∘ σ) c) =
        ∑ k, ((√(nullSum (v ∘ σ) c).det.re)⁻¹ * c k) • w k := by
      rw [← hsum, nullSum_smul_weights]
    rw [e, coneSign_sum hdet, if_pos fun k => mul_pos (inv_pos.2 (Real.sqrt_pos.2 hd)) (hc k)]
    rcases lt_or_gt_of_ne hdet with h | h
    · rw [sign_neg h]; decide
    · rw [sign_pos h]; decide

/-- The signed volume of four null forms is the volume of the tetrahedron with the sign of the
determinant. -/
theorem straightVolume_nullForms {v : Fin 4 → Fin 2 → ℂ} (σ : Equiv.Perm (Fin 4))
    (hv : v 0 0 * v 1 1 ≠ v 0 1 * v 1 0)
    (hdet : (Matrix.of fun k => formCoords (nullForm (v (σ k)))).det ≠ 0) :
    straightVolume (fun k => formCoords (nullForm (v (σ k)))) =
      ((SignType.sign (Matrix.of fun k => formCoords (nullForm (v (σ k)))).det : ℤ) : ℝ) *
        (hyperbolicMeasure (cell v)).toReal := by
  have hm : MeasurableSet
      {p | coneSign (fun k => formCoords (nullForm (v (σ k)))) (lorentzPoint p) ≠ 0} := by
    have h := ((measurable_coneSign fun k => formCoords (nullForm (v (σ k))))
      (measurableSet_singleton (0 : ℝ))).compl
    convert h using 1
    ext p
    simp
  rw [straightVolume, ← counted_nullForms_eq_cell σ hv hdet, mul_comm, ← measureReal_def,
    ← smul_eq_mul, ← integral_indicator_const _ hm]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [indicator_apply, mem_ofPred_eq]
  split_ifs with h
  · unfold coneSign at h ⊢
    split_ifs at h ⊢
    · rfl
    · exact absurd rfl h
  · simp [not_not.1 h]

/-- The determinant of the forms of `∞` and of three finite points is twice the signed area. -/
theorem det_nullForms_infinity (z₁ z₂ z₃ : ℂ) :
    (Matrix.of ![(![1, 0, 0, 0] : Fin 4 → ℝ), formCoords (nullForm ![z₁, 1]),
      formCoords (nullForm ![z₂, 1]), formCoords (nullForm ![z₃, 1])]).det =
      (conj (z₂ - z₁) * (z₃ - z₁)).im := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, formCoords, nullForm_apply, Fin.succAbove]
  ring

end Canon.UpperHalfSpace3

end
