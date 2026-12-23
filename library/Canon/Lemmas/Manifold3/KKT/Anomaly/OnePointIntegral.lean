/-
The integral of a three-form over the configurations of one point.
-/
import Canon.Jacobi.ConfigurationIntegral
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Integrand
import Canon.Manifold.Integral

/-!
# Configurations of one point

The configurations of one point are the points of the manifold, and the integral over them of a
three-form continuous in charts is its integral over the manifold.

## Main results

* `Manifold3.KKT.isIntegralOverConfigurations_onePoint`.
-/

open MeasureTheory Module Set Manifold Jacobi
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT

open Jacobi.Diagram (IsIntegralOverConfigurations configurationChartFrame configurationSign
  configurationChartDomain weightedIntegrand)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **One point.**  A three-form continuous in charts has over the configurations of one point
its integral over the manifold. -/
theorem isIntegralOverConfigurations_onePoint (o : Manifold.Orientation (𝓡 3) M)
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hβ : ContinuousInCharts (𝓡 3) β) :
    IsIntegralOverConfigurations o (fun (x : Fin 1 → M) u => β (x 0) fun i => u (0, i))
      (Manifold.integral (𝓡 3) o β) := by
  intro ρ hρ
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have hb : ∀ j, spaceBasis j =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin j) (1 : ℝ) := fun j => by
    simp [spaceBasis]
  have hvol : spaceBasis.addHaar = (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
    rw [spaceBasis, Basis.addHaar_reindex, OrthonormalBasis.addHaar_eq_volume]
  let e := MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 3))
  have he : MeasurePreserving e volume volume :=
    volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin 3))
  set D := formDensity (𝓡 3) o β h3 spaceBasis
  let G : M → EuclideanSpace ℝ (Fin 3) → ℝ := fun c y =>
    (ρ c ((extChartAt (𝓡 3) c).symm y) * chartJac (𝓡 3) c ((extChartAt (𝓡 3) c).symm y)) •
      D ((extChartAt (𝓡 3) c).symm y)
  have hdom : ∀ c : Fin 1 → M,
      configurationChartDomain c = e ⁻¹' (extChartAt (𝓡 3) (c 0)).target := fun c => by
    ext y
    exact ⟨fun h => h.1 0, fun h => ⟨fun v => by rw [Subsingleton.elim v 0]; exact h,
      Function.injective_of_subsingleton _⟩⟩
  have hval : ∀ (c : Fin 1 → M) (y : Fin 1 → EuclideanSpace ℝ (Fin 3)),
      weightedIntegrand o (fun (x : Fin 1 → M) u => β (x 0) fun i => u (0, i))
        (fun a b => ρ a b) c y = G (c 0) (e y) := fun c y => by
    have h := frameSign_smul_apply_comp (𝓡 3) o β h3 spaceBasis
      ((extChartAt (𝓡 3) (c 0)).symm (y 0))
      ((tangentCoordChange (𝓡 3) (c 0) ((extChartAt (𝓡 3) (c 0)).symm (y 0))
        ((extChartAt (𝓡 3) (c 0)).symm (y 0)) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    refine Eq.trans ?_ (mul_smul _ _ _).symm
    refine Eq.trans ?_ (congrArg (ρ (c 0) _ • ·) h)
    simp only [weightedIntegrand, configurationSign, configurationChartFrame, Fin.prod_univ_one,
      smul_eq_mul, mul_assoc, ContinuousLinearMap.coe_coe, hb]
    congr 3
  have hsub : ∀ c, tsupport (ρ c) ⊆ (extChartAt (𝓡 3) c).source := fun c => by
    rw [extChartAt_source]
    exact hρ c
  have hc : IsCompact (closure {x | β x ≠ 0}) := isClosed_closure.isCompact
  refine ⟨fun c => ?_, ?_⟩
  · rw [hdom, funext (hval c)]
    refine (he.integrableOn_comp_preimage (f := G (c 0)) e.measurableEmbedding).2 ?_
    exact integrableOn_chart (𝓡 3) volume (hasCompactSupport_formDensity (𝓡 3) o hc h3 spaceBasis)
      (isContinuousDensity_formDensity (𝓡 3) o hβ h3 spaceBasis) (c 0)
      (ρ (c 0)).contMDiff.continuous (hsub (c 0))
  · have hsum : ∀ c : Fin 1 → M, (∫ y in configurationChartDomain c, weightedIntegrand o
        (fun (x : Fin 1 → M) u => β (x 0) fun i => u (0, i)) (fun a b => ρ a b) c y) =
        ∫ z in (extChartAt (𝓡 3) (c 0)).target, G (c 0) z := fun c => by
      rw [hdom, funext (hval c)]
      exact he.setIntegral_preimage_emb e.measurableEmbedding _ _
    rw [finsum_congr hsum]
    refine (finsum_eq_of_bijective (g := fun c => ∫ z in (extChartAt (𝓡 3) c).target, G c z)
      (Equiv.funUnique (Fin 1) M) (Equiv.bijective _) fun _ => rfl).trans ?_
    rw [Manifold.integral, dif_pos h3]
    refine Eq.trans ?_ (chartSum_basis (𝓡 3) o β h3 spaceBasis (finBasis ℝ _)
      (fun c => ⇑((chartPartition (𝓡 3) M).1 c)) id).symm
    refine Eq.trans ?_ (chartSum_eq_of_partition (𝓡 3) o hβ hc h3 spaceBasis ρ.toPartitionOfUnity
      id hsub (chartPartition (𝓡 3) M).1.toPartitionOfUnity id (chartPartition_isSubordinate (𝓡 3)))
    rw [chartSum_eq_finsum_chartIntegral, hvol]
    rfl

end Manifold3.KKT

end
