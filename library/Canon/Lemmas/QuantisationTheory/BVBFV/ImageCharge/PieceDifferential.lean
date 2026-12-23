/-
The differential of a form on pairs in coordinates of the points.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.PieceCoordinates

/-!
# The differential in coordinates

In coordinates of two points whose heights are not negative, a smooth form which agrees there with
a form on pairs of two pieces has as differential, on the boundary of the quadrant too, the
differential of that form in the same coordinates.

## Main results

* `QuantisationTheory.BVBFV.piecePairForm_eq_formInChart`: the form in the charts.
* `QuantisationTheory.BVBFV.extDeriv_eq_piecePairForm`: the differential.
-/

open Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k : ℕ} {Q₁ Q₂ : PolarisedManifold n}
  {η : (z : Q₁.M × Q₂.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin k]→L[ℝ] ℝ}
  {x₀ : Q₁.M} {y₀ : Q₂.M} {Φ Ψ : PointVector n → PointVector n}

/-- The form in coordinates is that in the charts, pulled back. -/
theorem piecePairForm_eq_formInChart {q : PointVector n × PointVector n}
    (h₁ : Φ q.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (h₂ : Ψ q.2 ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target) :
    piecePairForm η x₀ Φ y₀ Ψ q =
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀) η
        (Φ q.1, Ψ q.2)).compContinuousLinearMap
          ((fderiv ℝ Φ q.1).prodMap (fderiv ℝ Ψ q.2)) := by
  rw [piecePairForm, Manifold.formInChartB, extChartAt_prod]
  refine ContinuousAlternatingMap.ext fun v => congrArg (η _) (funext fun i => ?_)
  rw [tangentCoordChange_prod (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (p := (x₀, y₀))
    ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_target h₁, mem_extChartAt_source _⟩
    ⟨(extChartAt (𝓡∂ (n + 1)) y₀).map_target h₂, mem_extChartAt_source _⟩]
  rfl

/-- **The differential in coordinates**, on the boundary of the quadrant too. -/
theorem extDeriv_eq_piecePairForm {T T' : Set (PointVector n)} (hT : IsOpen T) (hT' : IsOpen T')
    (hΦ : ContDiffOn ℝ ∞ Φ T) (hΨ : ContDiffOn ℝ ∞ Ψ T')
    (hmem : ∀ u ∈ T, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hmem' : ∀ u ∈ T', 0 ≤ u 0 → Ψ u ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target)
    {g : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ}
    {q : PointVector n × PointVector n} (hq : q ∈ pairQuadrant) (h₁ : q.1 ∈ T) (h₂ : q.2 ∈ T')
    (hg : DifferentiableAt ℝ g q)
    (he : g =ᶠ[𝓝[pairQuadrant] q] piecePairForm η x₀ Φ y₀ Ψ)
    (hη : ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ q.1), (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ q.2)) η)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ q.1), (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ q.2))
        ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ q.1),
          (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ q.2)))) :
    extDeriv g q = piecePairForm
      (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η) x₀ Φ y₀ Ψ q := by
  set s := pairQuadrant ∩ T ×ˢ T'
  set Θ : PointVector n × PointVector n → PointVector n × PointVector n :=
    fun r => (Φ r.1, Ψ r.2)
  have hqs : q ∈ s := ⟨hq, h₁, h₂⟩
  have hpi : ∀ r : PointVector n × PointVector n, r ∈ T ×ˢ T' →
      HasFDerivAt Θ ((fderiv ℝ Φ r.1).prodMap (fderiv ℝ Ψ r.2)) r := fun r hr =>
    (((hΦ.contDiffAt (hT.mem_nhds hr.1)).differentiableAt (by simp)).hasFDerivAt.comp r
      hasFDerivAt_fst).prodMk
    (((hΨ.contDiffAt (hT'.mem_nhds hr.2)).differentiableAt (by simp)).hasFDerivAt.comp r
      hasFDerivAt_snd)
  have hh : Convex ℝ {u : PointVector n | 0 ≤ u 0} :=
    convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin (n + 1))).toLinearMap.isLinear 0
  have hconv : Convex ℝ (pairQuadrant : Set (PointVector n × PointVector n)) := hh.prod hh
  have hint : (interior (pairQuadrant : Set (PointVector n × PointVector n))).Nonempty := by
    refine ⟨(EuclideanSpace.single 0 1, EuclideanSpace.single 0 1),
      interior_maximal (show {r : PointVector n × PointVector n | 0 < r.1 0 ∧ 0 < r.2 0} ⊆
          pairQuadrant from fun r hr => ⟨hr.1.le, hr.2.le⟩)
        ((isOpen_lt continuous_const (g := fun r : PointVector n × PointVector n => r.1 0)
          (by fun_prop)).inter (isOpen_lt continuous_const
            (g := fun r : PointVector n × PointVector n => r.2 0) (by fun_prop))) (by simp)⟩
  have hTT : IsOpen (T ×ˢ T') := hT.prod hT'
  have hus : UniqueDiffOn ℝ s := (uniqueDiffOn_convex hconv hint).inter hTT
  have hcl : q ∈ closure (interior s) := by
    rw [interior_inter, hTT.interior_eq]
    rw [inter_comm]
    refine hTT.inter_closure ⟨⟨h₁, h₂⟩, ?_⟩
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hq
  have hmaps : MapsTo Θ s (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) := fun r hr => by
    rw [ModelWithCorners.range_prod]
    exact ⟨extChartAt_target_subset_range x₀ (hmem _ hr.2.1 hr.1.1),
      extChartAt_target_subset_range y₀ (hmem' _ hr.2.2 hr.1.2)⟩
  have hz : Θ q ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀)).target := by
    rw [extChartAt_prod]; exact ⟨hmem _ h₁ hq.1, hmem' _ h₂ hq.2⟩
  have hz' : (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀)).symm (Θ q) =
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ q.1), (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ q.2)) := by
    rw [extChartAt_prod]; rfl
  rw [← hz'] at hη
  have hdw : ∀ r ∈ s, fderivWithin ℝ Θ s r = (fderiv ℝ Φ r.1).prodMap (fderiv ℝ Ψ r.2) :=
    fun r hr => (hpi r hr.2).hasFDerivWithinAt.fderivWithin (hus r hr)
  have hrew : g =ᶠ[𝓝[s] q] fun r =>
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀) η
        (Θ r)).compContinuousLinearMap (fderivWithin ℝ Θ s r) := by
    filter_upwards [he.filter_mono (nhdsWithin_mono _ inter_subset_left),
      self_mem_nhdsWithin] with r hr hrs
    rw [hr, hdw r hrs,
      piecePairForm_eq_formInChart (hmem _ hrs.2.1 hrs.1.1) (hmem' _ hrs.2.2 hrs.1.2)]
  rw [show extDeriv g q = extDerivWithin g s q from by
      rw [extDeriv, extDerivWithin, hg.fderivWithin (hus q hqs)],
    hrew.extDerivWithin_eq_of_mem hqs,
    extDerivWithin_pullback (r := ∞)
      ((Manifold.contDiffWithinAt_formInChart (x₀, y₀) hz hη).differentiableWithinAt (by simp))
      ((((hΦ.contDiffAt (hT.mem_nhds h₁)).comp q contDiffAt_fst).prodMk
        ((hΨ.contDiffAt (hT'.mem_nhds h₂)).comp q contDiffAt_snd)).contDiffWithinAt)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
      hus hcl hqs hmaps, hdw q hqs,
    ← Manifold.formInChart_extDeriv_of_differentiableWithinAt (x₀, y₀) hz
      (hη.differentiableWithinAt (by simp)),
    piecePairForm_eq_formInChart (hmem _ h₁ hq.1) (hmem' _ h₂ hq.2)]

end QuantisationTheory.BVBFV

end
