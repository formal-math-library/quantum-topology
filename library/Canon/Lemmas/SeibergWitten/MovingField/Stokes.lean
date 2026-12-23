/-
Stokes' theorem for the curvature of a connection on flat space.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureLaplacian

/-!
# Stokes' theorem for the curvature

The product of two exact forms of degree two has integral zero, if one of them is the derivative of
a form with compact support.

## Main definition

* `SeibergWitten.MovingField.wedge`: the product of two forms of degree two on `ℂ × ℂ`.

## Main result

* `SeibergWitten.MovingField.integral_wedge_curvature`
-/

open EmbeddedContact MeasureTheory
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {Λ A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)}

/-- The product of two forms of degree two, in terms of their components. -/
def wedge (P Q : Fin 4 → Fin 4 → ℝ) : ℝ :=
  P 0 1 * Q 2 3 - P 0 2 * Q 1 3 + P 0 3 * Q 1 2 + P 1 2 * Q 0 3 - P 1 3 * Q 0 2 + P 2 3 * Q 0 1

/-- **Stokes' theorem** for the product of two exact forms. -/
theorem integral_wedge_curvature (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hΛ : ContDiff ℝ ∞ Λ)
    (hc : HasCompactSupport Λ) (hs : tsupport Λ ⊆ U) :
    ∫ p, wedge (fun i j => curvature Λ i j p) (fun i j => curvature A i j p) = 0 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod volume).IsAddHaarMeasure
  let W (j k l : Fin 4) (p : ℂ × ℂ) : ℝ := Λ p (axis j) * curvature A k l p
  have hΛ' (j : Fin 4) : ContDiff ℝ ∞ fun p => Λ p (axis j) := hΛ.clm_apply contDiff_const
  have hs' (j : Fin 4) : tsupport (fun p => Λ p (axis j)) ⊆ tsupport Λ :=
    closure_mono fun p hp hp' => hp (by simp [hp'])
  have hW (j k l : Fin 4) : ContDiff ℝ 1 (W j k l) := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ tsupport fun p => Λ p (axis j)
    · exact ((hΛ' j).contDiffAt.mul (contDiffAt_curvature (hA.contDiffAt
        (hU.mem_nhds (hs (hs' j hp)))) k l)).of_le (by norm_cast)
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
      simp only [W]
      rw [hq, Pi.zero_apply, zero_mul]
  have hWc (j k l : Fin 4) : HasCompactSupport (W j k l) :=
    HasCompactSupport.mul_right (hc.of_isClosed_subset (isClosed_tsupport _) (hs' j))
  let V : Fin 4 → ℂ × ℂ → ℝ := ![W 1 2 3 - W 2 1 3 + W 3 1 2, W 2 0 3 - W 0 2 3 - W 3 0 2,
    W 0 1 3 - W 1 0 3 + W 3 0 1, W 1 0 2 - W 0 1 2 - W 2 0 1]
  have hV (i : Fin 4) : ContDiff ℝ 1 (V i) ∧ HasCompactSupport (V i) := by
    fin_cases i
    · exact ⟨((hW _ _ _).sub (hW _ _ _)).add (hW _ _ _),
        ((hWc _ _ _).sub (hWc _ _ _)).add (hWc _ _ _)⟩
    · exact ⟨((hW _ _ _).sub (hW _ _ _)).sub (hW _ _ _),
        ((hWc _ _ _).sub (hWc _ _ _)).sub (hWc _ _ _)⟩
    · exact ⟨((hW _ _ _).sub (hW _ _ _)).add (hW _ _ _),
        ((hWc _ _ _).sub (hWc _ _ _)).add (hWc _ _ _)⟩
    · exact ⟨((hW _ _ _).sub (hW _ _ _)).sub (hW _ _ _),
        ((hWc _ _ _).sub (hWc _ _ _)).sub (hWc _ _ _)⟩
  have h1 : ∫ p, ∑ i, fderiv ℝ (V i) p (axis i) = 0 := by
    rw [integral_finsetSum _ fun i _ => (((hV i).1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hV i).2.fderiv_apply ℝ (axis i))]
    exact Finset.sum_eq_zero fun i _ =>
      AngularForm.integral_fderiv_apply_eq_zero (hV i).1 (hV i).2 (axis i)
  rw [← h1]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have hd (j k l : Fin 4) := ((hW j k l).differentiable one_ne_zero p).hasFDerivAt
  have e0 := (((hd 1 2 3).sub (hd 2 1 3)).add (hd 3 1 2)).fderiv
  have e1 := (((hd 2 0 3).sub (hd 0 2 3)).sub (hd 3 0 2)).fderiv
  have e2 := (((hd 0 1 3).sub (hd 1 0 3)).add (hd 3 0 1)).fderiv
  have e3 := (((hd 1 0 2).sub (hd 0 1 2)).sub (hd 2 0 1)).fderiv
  change wedge (fun i j => curvature Λ i j p) (fun i j => curvature A i j p) =
    ∑ i, fderiv ℝ (V i) p (axis i)
  rw [Fin.sum_univ_four]
  change _ = fderiv ℝ (W 1 2 3 - W 2 1 3 + W 3 1 2) p (axis 0) +
    fderiv ℝ (W 2 0 3 - W 0 2 3 - W 3 0 2) p (axis 1) +
      fderiv ℝ (W 0 1 3 - W 1 0 3 + W 3 0 1) p (axis 2) +
        fderiv ℝ (W 1 0 2 - W 0 1 2 - W 2 0 1) p (axis 3)
  rw [e0, e1, e2, e3]
  simp only [add_apply, sub_apply]
  by_cases hp : p ∈ tsupport Λ
  · have hA' := hA.contDiffAt (hU.mem_nhds (hs hp))
    have hF (j k l : Fin 4) (x : ℂ × ℂ) : fderiv ℝ (W j k l) p x =
        fderiv ℝ Λ p x (axis j) * curvature A k l p +
          Λ p (axis j) * fderiv ℝ (curvature A k l) p x := by
      have h2 := ((hΛ.differentiable (by simp) p).hasFDerivAt.clm_apply
        (hasFDerivAt_const (axis j) p)).mul
          ((contDiffAt_curvature hA' k l).differentiableAt (by simp)).hasFDerivAt
      have h3 : fderiv ℝ (W j k l) p = _ := h2.fderiv
      rw [h3]
      simp
      ring
    simp only [hF]
    have c0 := fderiv_curvature_sub hA' 1 2 3
    have c1 := fderiv_curvature_sub hA' 0 2 3
    have c2 := fderiv_curvature_sub hA' 0 1 3
    have c3 := fderiv_curvature_sub hA' 0 1 2
    simp only [wedge, curvature.eq_def Λ, connectionCurvature]
    linear_combination Λ p (axis 0) * c0 - Λ p (axis 1) * c1 + Λ p (axis 2) * c2 - Λ p (axis 3) * c3
  · have h2 : Λ =ᶠ[nhds p] 0 := notMem_tsupport_iff_eventuallyEq.1 hp
    have hF (j k l : Fin 4) : fderiv ℝ (W j k l) p = 0 := by
      have h3 : W j k l =ᶠ[nhds p] 0 := by
        filter_upwards [h2] with q hq
        simp [W, hq]
      rw [h3.fderiv_eq, fderiv_zero, Pi.zero_apply]
    simp only [hF, wedge, curvature.eq_def Λ, connectionCurvature, h2.fderiv_eq, fderiv_zero]
    simp

end SeibergWitten.MovingField
