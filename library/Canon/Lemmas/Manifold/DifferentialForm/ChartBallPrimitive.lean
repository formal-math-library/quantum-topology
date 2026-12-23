/-
Closed real forms on chart balls are exact.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Divergence.ChartField

/-!
# Primitives on chart balls

A closed real form of positive degree on the preimage of a ball under a chart is exact there, by
the Poincaré lemma in the ball.

## Main results

* `Gauge.exists_real_primitive_on_chartBall`.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set Metric

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- A closed real form of positive degree on the preimage of a ball in the target of a chart is
the exterior derivative of a real form there. -/
theorem exists_real_primitive_on_chartBall {x₀ : M} {c : E} {ρ : ℝ}
    (hρ : ball c ρ ⊆ (extChartAt I x₀).target) {p : ℕ}
    {σ : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (hσ : ∀ x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball c ρ,
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x σ) (range I) (extChartAt I x x))
    (hd : ∀ x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball c ρ,
      Manifold.extDeriv I σ x = 0) :
    ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ,
      (∀ x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball c ρ,
        ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x θ) (range I) (extChartAt I x x)) ∧
      ∀ x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball c ρ,
        Manifold.extDeriv I θ x = σ x := by
  set φ := extChartAt I x₀ with hφ
  have hmemB : ∀ z ∈ ball c ρ, φ.symm z ∈ φ.source ∩ φ ⁻¹' ball c ρ := fun z hz =>
    ⟨φ.map_target (hρ hz), by
      show φ (φ.symm z) ∈ ball c ρ
      rwa [φ.right_inv (hρ hz)]⟩
  have hψs : ∀ z ∈ ball c ρ, ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm z' := fun z hz => by
    filter_upwards [(Manifold.isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds (hρ hz)] with z' hz'
    exact (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((Manifold.isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hz')
  have hφs : ∀ x ∈ φ.source, ∀ᶠ x' in 𝓝 x, ContMDiffAt I 𝓘(ℝ, E) ∞ φ x' := fun x hx => by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with x' hx'
    exact contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])
  set β : E → E [⋀^Fin (p + 1)]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, E) I φ.symm σ with hβ
  have hchart : ∀ (k : ℕ) (θ : E → E [⋀^Fin k]→L[ℝ] ℝ) (z : E), ContDiffWithinAt ℝ ∞ θ univ z →
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB 𝓘(ℝ, E) z θ) (range 𝓘(ℝ, E))
        (extChartAt 𝓘(ℝ, E) z z) := fun k θ z hθ => by
    have h := Manifold.formInChart_modelSpace 𝓘(ℝ, E) (V := ℝ) (k := k) z θ
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_
      (Filter.Eventually.of_forall fun y => congrFun h y) (congrFun h _)
    simpa [chartAt_self_eq] using hθ
  have hβs : ContDiffOn ℝ ∞ β (ball c ρ) := fun z hz => by
    have h1 := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, E)) (hψs z hz)
      (hσ _ (hmemB z hz))
    rw [Manifold.formInChart_modelSpace] at h1
    simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe_symm] at h1
    exact h1.mono (subset_univ _)
  have hβd : ∀ z ∈ ball c ρ, _root_.extDeriv β z = 0 := fun z hz => by
    rw [← Manifold.extDeriv_self β]
    refine (Manifold.extDeriv_pullback_apply (hψs z hz)
      ((hσ _ (hmemB z hz)).differentiableWithinAt (by simp))).trans ?_
    ext v
    rw [Manifold.pullback_apply, hd _ (hmemB z hz)]
    rfl
  rcases (ball c ρ).eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun x hx => ?_, fun x hx => ?_⟩ <;> exact absurd hx.2 (by simp [he])
  have hc : c ∈ ball c ρ := mem_ball_self (nonempty_ball.1 hne)
  obtain ⟨θ₁, hθ₁, hθ₁d⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex isOpen_ball
    ((convex_ball c ρ).starConvex hc) hβs hβd
  have hθ₁at : ∀ z ∈ ball c ρ, ContDiffWithinAt ℝ ∞ θ₁ univ z := fun z hz =>
    (hθ₁.contDiffAt (isOpen_ball.mem_nhds hz)).contDiffWithinAt
  refine ⟨Manifold.pullback I 𝓘(ℝ, E) φ θ₁, fun x hx => ?_, fun x hx => ?_⟩
  · exact Manifold.contDiffWithinAt_formInChart_pullback (I' := 𝓘(ℝ, E)) (hφs x hx.1)
      (hchart p θ₁ _ (hθ₁at _ hx.2))
  · rw [Manifold.extDeriv_pullback_apply (I' := 𝓘(ℝ, E)) (hφs x hx.1)
      ((hchart p θ₁ _ (hθ₁at _ hx.2)).differentiableWithinAt (by simp))]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply, Manifold.extDeriv_self θ₁, hθ₁d _ hx.2, hβ]
    refine (Manifold.pullback_apply φ.symm σ _ _).trans ?_
    have hid : φ.symm ∘ φ =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx.1] with y hy
      exact φ.left_inv hy
    have hcomp : mfderiv I I (φ.symm ∘ φ) x =
        (mfderiv 𝓘(ℝ, E) I φ.symm (φ x)).comp (mfderiv I 𝓘(ℝ, E) φ x) :=
      mfderiv_comp x ((hψs _ hx.2).self_of_nhds.mdifferentiableAt (by simp))
        ((hφs x hx.1).self_of_nhds.mdifferentiableAt (by simp))
    rw [hid.mfderiv_eq, mfderiv_id] at hcomp
    have key : ∀ y : M, y = x → ∀ w : Fin (p + 1) → E, σ y w = σ x w := by
      rintro y rfl w
      rfl
    refine (key _ (φ.left_inv hx.1) _).trans
      (congrArg (fun w : Fin (p + 1) → E => σ x w) (funext fun l => ?_))
    exact (congrArg (fun L : TangentSpace I x →L[ℝ] E => L (v l)) hcomp).symm

end

end Gauge
