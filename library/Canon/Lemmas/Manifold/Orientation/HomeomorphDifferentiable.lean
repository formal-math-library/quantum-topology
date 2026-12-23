/-
Differentiable homeomorphisms of manifolds preserve orientation as their differentials do.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Differentiable homeomorphisms and orientations

* `Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt`: a homeomorphism with
  orientation-preserving differentials preserves orientation.
-/

namespace Manifold
namespace Orientation
open scoped Manifold Topology ContDiff
open Module Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A homeomorphism differentiable at the interior points, whose differentials carry one
orientation to the other, preserves orientation: it is deformed to its differential along
straight segments. -/
theorem homeomorphPreserves_of_mdifferentiableAt
    {o : Orientation I M} {o' : Orientation I' M'} {h : M ≃ₜ M'}
    (hd : ∀ x, I.IsInteriorPoint x → MDifferentiableAt I I' h x)
    (hp : ∀ x, I.IsInteriorPoint x → o.PreservesAt o' h x) :
    o.HomeomorphPreserves o' h := by
  refine homeomorphPreserves_iff_forall_exists_chart.2 fun x hx => ?_
  obtain ⟨A, hA, hAo⟩ := hp x hx
  let D : E →L[ℝ] E' := mfderiv I I' h x
  let A' : E ≃ₗ[ℝ] E' := A
  have hAD : ∀ v : E, A' v = D v := hA
  set p : E := extChartAt I x x with hp_def
  set q : E' := extChartAt I' (h x) (h x) with hq_def
  set F : E → E' := writtenInExtChartAt I I' x h with hF_def
  have hF : HasFDerivAt F D p :=
    (hd x hx).hasMFDerivAt.2.hasFDerivAt (range_mem_nhds_isInteriorPoint hx)
  have hFp : F p = q := by
    simp [hF_def, writtenInExtChartAt, hp_def, hq_def]
  have : FiniteDimensional ℝ E' := A'.finiteDimensional
  let B : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (A'.symm : E' →ₗ[ℝ] E)
  have hB : ∀ w : E, ‖w‖ ≤ (‖B‖ + 1) * ‖D w‖ := by
    intro w
    have h1 : B (D w) = w := by
      rw [← hAD w]
      exact A'.symm_apply_apply w
    calc ‖w‖ = ‖B (D w)‖ := by rw [h1]
      _ ≤ ‖B‖ * ‖D w‖ := B.le_opNorm _
      _ ≤ (‖B‖ + 1) * ‖D w‖ := by
        gcongr
        linarith
  have hc : (0 : ℝ) < 1 / (2 * (‖B‖ + 1)) := by positivity
  have hev : ∀ᶠ v in 𝓝 p, ‖F v - F p - D (v - p)‖ ≤ 1 / (2 * (‖B‖ + 1)) * ‖v - p‖ :=
    hF.isLittleO.def hc
  set S : Set E := (extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' (h ⁻¹' (extChartAt I' (h x)).source) with hS
  have hSn : S ∈ 𝓝 p :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx))
      (extChartAt_preimage_mem_nhds
        (h.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (h x))))
  have hFc : ContinuousOn F S := by
    have h1 : ContinuousOn (extChartAt I x).symm S :=
      (continuousOn_extChartAt_symm x).mono inter_subset_left
    have h2 : ContinuousOn (fun v => h ((extChartAt I x).symm v)) S :=
      h.continuous.comp_continuousOn h1
    exact (continuousOn_extChartAt (h x)).comp h2 (fun v hv => hv.2)
  set U : Set E := S ∩ {v | ‖F v - F p - D (v - p)‖ ≤ 1 / (2 * (‖B‖ + 1)) * ‖v - p‖} with hU
  refine ⟨A, U, fun z => (1 - z.2) • F z.1 + z.2 • (q + D (z.1 - p)),
    hAo, Filter.inter_mem hSn hev, ?_, ?_⟩
  · have h1 : ContinuousOn (fun z : E × ℝ => F z.1) (U ×ˢ Icc (0 : ℝ) 1) :=
      hFc.comp continuous_fst.continuousOn (fun z hz => hz.1.1)
    have h2 : Continuous (fun z : E × ℝ => z.2 • (q + D (z.1 - p))) := by
      fun_prop
    exact ((continuous_const.sub continuous_snd).continuousOn.smul h1).add h2.continuousOn
  · intro v hv
    refine ⟨?_, ?_, ?_⟩
    · simp [hF_def, writtenInExtChartAt]
    · simp only [sub_self, zero_smul, zero_add, one_smul, add_sub_cancel_left]
      exact (hAD _).symm
    · intro t ht
      constructor
      · intro hG
        have hv2 : ‖F v - F p - D (v - p)‖ ≤ 1 / (2 * (‖B‖ + 1)) * ‖v - p‖ := hv.2
        rw [hFp] at hv2
        set w := v - p with hw
        set d := F v - q - D w with hd'
        have h3 : D w = -((1 - t) • d) := by
          have h4 : (1 - t) • F v + t • (q + D w) - q = D w + (1 - t) • d := by
            rw [hd']
            simp only [smul_sub, smul_add, sub_smul, one_smul]
            abel
          have h5 : D w + (1 - t) • d = 0 := by
            rw [← h4]
            exact sub_eq_zero.2 hG
          exact eq_neg_of_add_eq_zero_left h5
        have h6 : ‖D w‖ ≤ ‖d‖ := by
          rw [h3, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
          calc (1 - t) * ‖d‖ ≤ 1 * ‖d‖ := by
                gcongr
                linarith [ht.1]
            _ = ‖d‖ := one_mul _
        have h7 : ‖D w‖ ≤ 1 / 2 * ‖D w‖ := by
          calc ‖D w‖ ≤ ‖d‖ := h6
            _ ≤ 1 / (2 * (‖B‖ + 1)) * ‖w‖ := hv2
            _ ≤ 1 / (2 * (‖B‖ + 1)) * ((‖B‖ + 1) * ‖D w‖) := by
              gcongr
              exact hB w
            _ = 1 / 2 * ‖D w‖ := by
              have : (‖B‖ + 1) ≠ 0 := by positivity
              field_simp
        have h8 : ‖D w‖ = 0 := by
          have := norm_nonneg (D w)
          linarith
        have h9 : ‖w‖ ≤ 0 := by
          have := hB w
          rw [h8, mul_zero] at this
          exact this
        have h10 : w = 0 := norm_le_zero_iff.1 h9
        exact sub_eq_zero.1 h10
      · intro hv'
        subst hv'
        simp only [sub_self, map_zero, add_zero]
        rw [hFp, ← add_smul]
        simp

end Orientation

end Manifold
