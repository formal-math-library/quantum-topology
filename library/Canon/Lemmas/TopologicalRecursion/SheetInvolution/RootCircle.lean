/-
The forms of the topological recursion as integrals over small circles.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.Supplements.RamifiedRoot.Bidifferential
import Canon.Lemmas.TopologicalRecursion.Symmetry.RootCoordinate

/-!
# Small circles about a ramification point

The forms of the topological recursion are Taylor coefficients of the Bergman kernel at the
ramification points.  By Cauchy's formula they are integrals of the kernel over small circles.

## Main definition

* `TopologicalRecursion.rootCircle`: these circles.

## Main result

* `TopologicalRecursion.eventually_evenForm_eq_integral`
-/

noncomputable section

open Filter Set Metric
open FurtherTheory.RiemannRelations StableMappingClass.Moduli
open scoped Topology Manifold ContDiff Real

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g d : ℕ} {A B : Fin g → ℝ → X}

/-- The circle of radius `r` in the square root coordinate at a ramification point. -/
def rootCircle (S : EynardOrantin.SpectralCurve x ℓ A B d) (a : S.ramification) (r θ : ℝ) : X :=
  (extChartAt 𝓘(ℂ) a.1).symm (Symmetry.rootParam S a (circleMap 0 r θ))

/-- **Cauchy's formula.**  Away from a ramification point the even forms there are integrals of the
Bergman kernel over small circles about it. -/
theorem eventually_evenForm_eq_integral (S : EynardOrantin.SpectralCurve x ℓ A B d)
    (i : S.ramification × ℕ) {C : Set X} (hC : IsClosed C) (hi : i.1.1 ∉ C) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (rootCircle S i.1 r) ∧
      (∀ θ, rootCircle S i.1 r θ ∉ C) ∧
      ∀ p ∈ C, Symmetry.evenForm S i p = (2 * π * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * π, formAlong (S.bergman p) (rootCircle S i.1 r) θ /
          circleMap 0 r θ ^ (2 * i.2 + 1) := by
  set ψ := Symmetry.rootParam S i.1 with hψ
  have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), AnalyticAt ℂ ψ ζ ∧ ψ ζ ∈ (extChartAt 𝓘(ℂ) i.1.1).target ∧
      (extChartAt 𝓘(ℂ) i.1.1).symm (ψ ζ) ∉ C := by
    have h2 := Symmetry.tendsto_rootParam S i.1
    refine (Symmetry.analyticAt_rootParam S i.1).eventually_analyticAt.and
      ((h2.eventually (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) i.1.1)).and ?_)
    refine ((continuousAt_extChartAt_symm (I := 𝓘(ℂ)) i.1.1).tendsto.comp h2).eventually
      (hC.isOpen_compl.mem_nhds ?_)
    rwa [extChartAt_to_inv]
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hb : ∀ θ, circleMap 0 r θ ∈ ball (0 : ℂ) ρ := fun θ => by
    simpa [abs_of_pos hr.1] using hr.2
  have hT : ∀ θ, AnalyticAt ℂ (extChartAt 𝓘(ℂ) (rootCircle S i.1 r θ) ∘
      (extChartAt 𝓘(ℂ) i.1.1).symm) (ψ (circleMap 0 r θ)) := fun θ =>
    analyticAt_transition (h2 _ (hb θ)).2.1 (mem_extChartAt_source _)
  refine ⟨fun θ => contMDiffAt_iff_target.2 ⟨?_, ?_⟩, fun θ => (h2 _ (hb θ)).2.2, fun p hp => ?_⟩
  · exact (continuousAt_extChartAt_symm'' (h2 _ (hb θ)).2.1).comp
      (f := fun θ => ψ (circleMap 0 r θ)) ((h2 _ (hb θ)).1.continuousAt.comp
        (f := circleMap 0 r) (continuous_circleMap 0 r).continuousAt)
  · exact (((hT θ).contDiffAt.restrict_scalars ℝ).comp (f := fun θ => ψ (circleMap 0 r θ)) θ
      (((h2 _ (hb θ)).1.contDiffAt.restrict_scalars ℝ).comp (f := circleMap 0 r) θ
        (contDiff_circleMap 0 r).contDiffAt)).contMDiffAt
  have h3 : DifferentiableOn ℂ (Symmetry.rootCoeff S i.1 (S.bergman p)) (closedBall 0 r) :=
    fun ζ hζ => by
      obtain ⟨e1, e2, e3⟩ := h2 ζ (closedBall_subset_ball hr.2 hζ)
      have e4 : DifferentiableAt ℂ (chartCoeff (S.bergman p) i.1.1) (ψ ζ) :=
        (Supplements.RamifiedRoot.differentiableAt_formOf (chartMem i.1.1) (by simpa using e2)
          (S.isNormalised.analyticAt _ p fun h => e3 ((show _ = p from h).symm ▸ hp :
            (chartAt ℂ i.1.1).symm (ψ ζ) ∈ C))).congr_of_eventuallyEq (by
            filter_upwards [(chartAt ℂ i.1.1).open_target.mem_nhds (by simpa using e2)] with z hz
            exact (formOf_eq_chartCoeff _ hz).symm)
      exact ((e4.comp ζ e1.differentiableAt).mul e1.deriv.differentiableAt).differentiableWithinAt
  have h4 : ∀ θ, formAlong (S.bergman p) (rootCircle S i.1 r) θ =
      deriv (circleMap 0 r) θ * Symmetry.rootCoeff S i.1 (S.bergman p) (circleMap 0 r θ) :=
    fun θ => by
      have e1 : velocity (rootCircle S i.1 r) θ = _ := ((hT θ).differentiableAt.hasDerivAt.scomp
        (h := fun θ => ψ (circleMap 0 r θ)) θ ((h2 _ (hb θ)).1.differentiableAt.hasDerivAt.scomp
          (h := circleMap 0 r) θ (hasDerivAt_circleMap 0 r θ))).deriv
      rw [formAlong, e1, (hasDerivAt_circleMap 0 r θ).deriv, Symmetry.rootCoeff, chartCoeff]
      simp only [smul_eq_mul]
      rw [rootCircle]
      ring
  have h5 := h3.circleIntegral_one_div_sub_center_pow_smul hr.1 (2 * i.2)
  rw [circleIntegral] at h5
  have h6 : Symmetry.evenForm S i p =
      iteratedDeriv (2 * i.2) (Symmetry.rootCoeff S i.1 (S.bergman p)) 0 / (2 * i.2).factorial :=
    PowerSeries.coeff_mk _ _
  have h7 : ∀ θ, formAlong (S.bergman p) (rootCircle S i.1 r) θ / circleMap 0 r θ ^ (2 * i.2 + 1) =
      deriv (circleMap 0 r) θ • (1 / (circleMap 0 r θ - 0) ^ (2 * i.2 + 1)) •
        Symmetry.rootCoeff S i.1 (S.bergman p) (circleMap 0 r θ) := fun θ => by
    rw [h4, smul_eq_mul, smul_eq_mul, sub_zero]
    ring
  simp only [h7]
  rw [h5, h6, smul_eq_mul]
  field_simp

end TopologicalRecursion

end
