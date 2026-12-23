/-
Smooth top forms on a manifold with boundary are detected by smooth functions.
-/
import Canon.Lemmas.Manifold.LocalCohomology.BumpForm
import Canon.Lemmas.Manifold.Integral.Continuity

/-!
# Smooth functions detect top forms in the interior

On a compact oriented manifold with corners a smooth top form `T` with `∫ g T = 0` for all smooth
functions `g` is zero at the interior points: near a point where it is not zero, every form with
small support is a multiple of it.

## Main results

* `Manifold.apply_eq_zero_of_forall_integral_fun_smul`
-/

open Module Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- **Smooth functions detect top forms in the interior.** -/
theorem apply_eq_zero_of_forall_integral_fun_smul (o : Orientation I M) {k : ℕ}
    (hk : k = finrank ℝ E) {T : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hT : IsSmoothForm I T)
    {x : M} (hx : extChartAt I x x ∈ interior (extChartAt I x).target)
    (h : ∀ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g → integral I o (fun y => g y • T y) = 0) :
    T x = 0 := by
  classical
  set b : Basis (Fin k) ℝ E := (finBasis ℝ E).reindex (finCongr hk.symm)
  set e := extChartAt I x with he
  have hsrc : IsOpen e.source := isOpen_extChartAt_source x
  -- the coefficient in the chart at the point
  set coef : ((y : M) → TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) → M → ℝ :=
    fun η y => formInChartB I x η (e y) b with hcoef
  have hcoefs : ∀ η, IsSmoothForm I η → ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (coef η) e.source := fun η hη =>
    ((ContinuousAlternatingMap.apply ℝ E ℝ ⇑b).contDiff.comp_contDiffOn (hη x)).contMDiffOn.comp
      (by simpa [e, extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := x))
      fun y hy => e.map_source hy
  -- a form is given by its coefficient
  have hdet : ∀ (η : (y : M) → TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ), ∀ y ∈ e.source, ∀ u,
      η y u = b.det (⇑(tangentCoordChange I y x y) ∘ u) * coef η y := fun η y hy u => by
    refine Eq.trans ?_ (alternatingMap_eq_det_smul b (formInChartB I x η (e y)).toAlternatingMap
      (⇑(tangentCoordChange I y x y) ∘ u))
    refine Eq.trans ?_ (formInChart_apply (I := I) x η (e y) _).symm
    rw [e.left_inv hy]
    exact congrArg (η y) (funext fun i => ((tangentCoordChange_comp (I := I)
      ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩).trans
        (tangentCoordChange_self (I := I) (mem_extChartAt_source y))).symm)
  by_contra hne
  have hTx : coef T x ≠ 0 := fun h0 => hne (ContinuousAlternatingMap.ext fun u => by
    rw [hdet T x (mem_extChartAt_source x) u, h0, mul_zero]
    rfl)
  set V : Set M := {y | y ∈ e.source ∧ coef T y ≠ 0}
  have hV : IsOpen V := (hcoefs T hT).continuousOn.isOpen_inter_preimage hsrc isOpen_ne
  obtain ⟨θ, K, hθ, hK, hKV, -, h0, hint⟩ := LocalCohomology.exists_integral_ne_zero o hk hV
    (show x ∈ V from ⟨mem_extChartAt_source x, hTx⟩) hx
  have hθ0 : ∀ y ∈ e.source, y ∉ K → coef θ y = 0 := fun y hy hyK => by
    show formInChartB I x θ (e y) b = 0
    rw [formInChart_apply, e.left_inv hy, h0 y hyK]
    rfl
  refine hint ((congrArg _ (funext fun y => ?_)).trans
    (h (fun y => if y ∈ V then coef θ y / coef T y else 0) fun y => ?_))
  · by_cases hy : y ∈ V
    · refine ContinuousAlternatingMap.ext fun u => ?_
      simp only [if_pos hy]
      show _ = coef θ y / coef T y * T y u
      rw [hdet θ y hy.1, hdet T y hy.1]
      have := hy.2
      field_simp
    · simp only [if_neg hy, zero_smul]
      exact h0 y fun hyK => hy (hKV hyK)
  · by_cases hy : y ∈ V
    · exact (((hcoefs θ hθ).contMDiffAt (hsrc.mem_nhds hy.1)).div₀
        ((hcoefs T hT).contMDiffAt (hsrc.mem_nhds hy.1)) hy.2).congr_of_eventuallyEq
          (eventually_of_mem (hV.mem_nhds hy) fun z hz => if_pos hz)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hyK => hy (hKV hyK)] with z hz
      split_ifs with hzV
      · rw [hθ0 z hzV.1 hz, zero_div]
      · rfl

end Manifold
