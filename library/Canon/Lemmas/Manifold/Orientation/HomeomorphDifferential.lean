/-
Homeomorphisms whose differential carries one orientation to the other.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Orientation-preserving differentials

* `Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt`: a homeomorphism,
  differentiable at the interior points with differentials that carry one orientation to the
  other, preserves orientation in the sense of the local degree.
-/

open scoped Manifold Topology
open Set Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'} {h : M ≃ₜ M'}

/-- A homeomorphism is orientation preserving if at every interior point it is differentiable and
its differential carries the one orientation to the other: in the charts it is within half of
the size of its differential, so the segment to the differential meets the image of the point only
at the point. -/
theorem Orientation.homeomorphPreserves_of_forall_preservesAt
    (hd : ∀ x, I.IsInteriorPoint x → MDifferentiableAt I I' h x)
    (hp : ∀ x, I.IsInteriorPoint x → o.PreservesAt o' h x) :
    o.HomeomorphPreserves o' h := by
  refine homeomorphPreserves_iff_forall_exists_chart.2 fun x hx => ?_
  obtain ⟨A, hA, hAo⟩ := hp x hx
  let A₀ : E ≃ₗ[ℝ] E' := A
  have : FiniteDimensional ℝ E' := A₀.finiteDimensional
  let D : E →L[ℝ] E' := mfderiv I I' h x
  have hAD : ∀ u, A₀ u = D u := hA
  let B : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (A₀.symm : E' →ₗ[ℝ] E)
  have hBD : ∀ u, B (D u) = u := fun u => hAD u ▸ A₀.symm_apply_apply u
  set p := extChartAt I x x with hpdef
  set q := extChartAt I' (h x) (h x) with hq
  set F : E → E' := fun v => extChartAt I' (h x) (h ((extChartAt I x).symm v)) with hF
  have hFp : F p = q := by simp [hF, hpdef, hq]
  have hder : HasFDerivAt F D p := (hd x hx).hasMFDerivAt.2.hasFDerivAt
    (mem_interior_iff_mem_nhds.1 (interior_mono (extChartAt_target_subset_range x)
      (ModelWithCorners.isInteriorPoint_iff.1 hx)))
  have hc : (0 : ℝ) < (2 * (‖B‖ + 1))⁻¹ := by positivity
  obtain ⟨U, hU, hbound⟩ := (hder.isLittleO.def hc).exists_mem
  set T := (extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' (h ⁻¹' (extChartAt I' (h x)).source) with hT
  have hTn : T ∈ 𝓝 p := Filter.inter_mem
    (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx))
    (extChartAt_preimage_mem_nhds (h.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (h x))))
  refine ⟨A, U ∩ T, fun z => F z.1 + z.2 • (q + D (z.1 - p) - F z.1), hAo,
    Filter.inter_mem hU hTn, ?_, fun v hv => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · have hFc : ContinuousOn (fun z : E × ℝ => F z.1) ((U ∩ T) ×ˢ Icc (0 : ℝ) 1) :=
      (continuousOn_extChartAt (h x)).comp (h.continuous.comp_continuousOn
        ((continuousOn_extChartAt_symm x).comp continuousOn_fst fun z hz => hz.1.2.1))
        fun z hz => hz.1.2.2
    exact hFc.add (continuousOn_snd.smul (((Continuous.continuousOn (by fun_prop) :
      ContinuousOn (fun z : E × ℝ => q + D (z.1 - p)) _)).sub hFc))
  · show F v + (0 : ℝ) • _ = F v
    rw [zero_smul, add_zero]
  · show F v + (1 : ℝ) • (q + D (v - p) - F v) - q = A₀ (v - p)
    rw [one_smul, hAD]
    abel
  · show F v + t • (q + D (v - p) - F v) = q ↔ v = p
    refine ⟨fun hz => ?_, fun e => by simp [e, hFp]⟩
    have hb : ‖F v - F p - D (v - p)‖ ≤ (2 * (‖B‖ + 1))⁻¹ * ‖v - p‖ := hbound v hv.1
    rw [hFp] at hb
    have hDd : D (v - p) = (t - 1) • (F v - q - D (v - p)) := by
      rw [← sub_eq_zero] at hz ⊢
      refine Eq.trans ?_ hz
      simp only [sub_smul, smul_sub, smul_add, one_smul]
      abel
    have h1 : ‖D (v - p)‖ ≤ (2 * (‖B‖ + 1))⁻¹ * ‖v - p‖ := by
      rw [hDd, norm_smul, Real.norm_eq_abs]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) hb
      rw [abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : ‖v - p‖ ≤ ‖B‖ * ((2 * (‖B‖ + 1))⁻¹ * ‖v - p‖) :=
      (congrArg (‖·‖) (hBD (v - p))).symm.le.trans
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
    have h3 : ‖B‖ * (2 * (‖B‖ + 1))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h4 : ‖v - p‖ ≤ 1 / 2 * ‖v - p‖ :=
      h2.trans ((mul_assoc _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

end Manifold
