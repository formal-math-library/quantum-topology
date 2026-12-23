/-
Gauge transformations of smooth families of Seiberg-Witten configurations.
-/
import Canon.Lemmas.SeibergWitten.Four.SmoothFamily.Local
import Canon.Lemmas.SeibergWitten.Four.Gauge.Transform
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Gauge transformations in families

A family of maps to the circle that is jointly smooth in the parameter and the point carries a
smooth family of configurations to a smooth family: the angular form read in a chart is the
logarithmic derivative in the point of the map.

## Main results

* `Manifold.SpincStructureFour.formInChartB_angularForm`: angular forms in charts.
* `Manifold.SpincStructureFour.IsSmoothFamily.gaugeTransform`: gauge images of smooth families.
-/

open Set Filter Bundle Matrix
open scoped Manifold ContDiff Topology Matrix ComplexConjugate

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The angular form of a map to the plane, read in a chart. -/
theorem formInChartB_angularForm {F : M → ℂ} {x₀ : M} {z : E4}
    (hz : z ∈ (extChartAt (𝓡 4) x₀).target)
    (hF : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) F ((extChartAt (𝓡 4) x₀).symm z)) :
    formInChartB (𝓡 4) x₀ (angularForm (𝓡 4) F) z =
      ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ (0 : Fin 1)
        ((2 * Real.pi)⁻¹ • (Complex.imCLM ∘L
          (ContinuousLinearMap.mul ℝ ℂ (conj (F ((extChartAt (𝓡 4) x₀).symm z))) ∘L
            fderiv ℝ (F ∘ (extChartAt (𝓡 4) x₀).symm) z))) := by
  have hpc : (extChartAt (𝓡 4) x₀).symm z ∈ (chartAt E4 x₀).source := by
    rw [← extChartAt_source (I := 𝓡 4)]
    exact (extChartAt (𝓡 4) x₀).map_target hz
  have h1 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 4) hpc
  rw [(extChartAt (𝓡 4) x₀).right_inv hz, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    at h1
  have h2 : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) (extChartAt (𝓡 4) x₀).symm z := by
    rw [← mdifferentiableWithinAt_univ, ← ModelWithCorners.range_eq_univ (𝓡 4)]
    exact mdifferentiableWithinAt_extChartAt_symm hz
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hF h2, h1]
  ext v
  rfl

/-- **A jointly smooth family of gauge transformations keeps smooth families.** -/
theorem IsSmoothFamily.gaugeTransform {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {c : P → Configuration S} {W : Set P} (hc : IsSmoothFamily 𝓘(ℝ, P) c W) (hW : IsOpen W)
    {u : P → M → ℂ} (hu : ∀ p, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (u p)) (h1 : ∀ p x, ‖u p x‖ = 1)
    (hU : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ (fun q : P × M => u q.1 q.2)
      (W ×ˢ univ)) :
    IsSmoothFamily 𝓘(ℝ, P) (fun p => (c p).gaugeTransform (u p) (hu p) (h1 p)) W := by
  refine ⟨fun i x₀ => ?_, fun i => ?_⟩
  · set D := S.chartDomain i x₀
    have hDo : IsOpen D := S.isOpen_chartDomain i x₀
    have hG : ContDiffOn ℝ ∞ (fun q : P × E4 => u q.1 ((extChartAt (𝓡 4) x₀).symm q.2))
        (W ×ˢ D) := by
      refine contMDiffOn_prod_self_iff.mp ?_
      exact hU.comp (contMDiffOn_fst.prodMk
        ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd fun q hq => hq.2.1))
        fun q hq => ⟨hq.1, mem_univ _⟩
    have hL : ContDiffOn ℝ ∞ (fun q : P × E4 =>
        (fderiv ℝ (fun q : P × E4 => u q.1 ((extChartAt (𝓡 4) x₀).symm q.2)) q).comp
          (ContinuousLinearMap.inr ℝ P E4)) (W ×ˢ D) :=
      (hG.fderiv_of_isOpen (hW.prod hDo) le_rfl).clm_comp contDiffOn_const
    refine contMDiffOn_prod_self_iff.mpr ?_
    refine ((contMDiffOn_prod_self_iff.mp (hc.1 i x₀)).add
      (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
        ((contDiffOn_const (c := Complex.imCLM)).clm_comp
          ((((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn
            (Complex.conjCLE.contDiff.comp_contDiffOn hG))).clm_comp hL))).const_smul
              (4 * Real.pi * (2 * Real.pi)⁻¹))).congr fun q hq => ?_
    have hd : fderiv ℝ (u q.1 ∘ (extChartAt (𝓡 4) x₀).symm) q.2 =
        (fderiv ℝ (fun q : P × E4 => u q.1 ((extChartAt (𝓡 4) x₀).symm q.2)) q).comp
          (ContinuousLinearMap.inr ℝ P E4) :=
      (HasFDerivAt.comp (f := fun y => (q.1, y)) q.2 ((hG.differentiableOn
        (by simp)).differentiableAt ((hW.prod hDo).mem_nhds hq)).hasFDerivAt
        (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
    have h4 := formInChartB_angularForm (x₀ := x₀) hq.2.1
      ((hu q.1).mdifferentiableAt (by simp))
    rw [hd] at h4
    show formInChartB (𝓡 4) x₀ (((c q.1).connection.form i) +
      (4 * Real.pi) • angularForm (𝓡 4) (u q.1)) q.2 = _
    rw [formInChart_add, formInChart_smul, Pi.add_apply, Pi.smul_apply, h4]
    ext v
    simp [mul_assoc]
  · have hsm : ContDiff ℝ ∞ fun w : ℂ × (Fin 2 → ℂ) => conj w.1 • w.2 :=
      (Complex.conjCLE.contDiff.comp contDiff_fst).smul contDiff_snd
    refine (hsm.contMDiff.comp_contMDiffOn ((hU.mono (prod_mono Subset.rfl
      (subset_univ _))).prodMk_space (hc.2 i))).congr fun q _ => ?_
    simp [plusCoord, Configuration.gaugeTransform_spinor_apply, mulVec_smul]

end Manifold.SpincStructureFour
