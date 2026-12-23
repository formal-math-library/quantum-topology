/-
Smooth forms on embedded manifolds as restrictions of forms on Euclidean space.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# Smooth forms on embedded compact manifolds

A smooth form on a compact manifold embedded in a Euclidean space is the pull-back of a smooth form
on the whole space: of its pull-back along a smooth retraction of a neighbourhood, cut off.

## Main results

* `Manifold.exists_ambientForm`
-/

open Set Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n D q : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ε : N → EuclideanSpace ℝ (Fin D)}

/-- **A smooth form on an embedded compact manifold extends to the Euclidean space.** -/
theorem exists_ambientForm (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (hinj : Injective ε) (hd : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {α : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α) :
    ∃ Θ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) [⋀^Fin q]→L[ℝ] ℝ, ContDiff ℝ ∞ Θ ∧
      ∀ (y : N) (w : Fin q → TangentSpace (𝓡 n) y), α y w = Θ (ε y) fun a =>
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y (w a) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, contDiff_const, fun y => (hN.false y).elim⟩
  obtain ⟨U, ρ, hU, hρ, hmem, hinv⟩ := exists_smooth_retraction_of_embedding hε hinj hd
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) hU.isClosed_compl
    (isCompact_range hε.continuous).isClosed
    (disjoint_compl_left_iff_subset.2 (range_subset_iff.2 hmem))
  have hχs : ContDiff ℝ ∞ (⇑χ) := χ.contMDiff.contDiff
  refine ⟨fun x => χ x • (show EuclideanSpace ℝ (Fin D) [⋀^Fin q]→L[ℝ] ℝ from
      pullback 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡 n) ρ α x),
    contDiff_iff_contDiffAt.2 fun x => ?_, fun y w => ?_⟩
  · by_cases hx : x ∈ U
    · have h1 := contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin D)))
        (f := ρ) (x := x) ((hU.eventually_mem hx).mono fun z hz =>
          (hρ z hz).contMDiffAt (hU.mem_nhds hz))
        ((hα (ρ x)).contDiffAt ((isOpen_extChartAt_target _).mem_nhds
          (mem_extChartAt_target _))).contDiffWithinAt
      rw [formInChart_modelSpace] at h1
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id, modelWithCornersSelf_coe,
        range_id] at h1
      exact hχs.contDiffAt.smul h1
    · have hz : ∀ᶠ z in 𝓝 x, χ z = 0 := hχ0.filter_mono (nhds_le_nhdsSet hx)
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin D) [⋀^Fin q]→L[ℝ] ℝ))
        ).congr_of_eventuallyEq (hz.mono fun z hz => ContinuousAlternatingMap.ext fun v =>
          mul_eq_zero_of_left hz _)
  · have hone : χ (ε y) = 1 :=
      (hχ1.filter_mono (nhds_le_nhdsSet (mem_range_self y))).self_of_nhds
    have hρd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡 n) ρ (ε y) :=
      ((hρ _ (hmem y)).contMDiffAt (hU.mem_nhds (hmem y))).mdifferentiableAt (by simp)
    have hcomp : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡 n) ρ (ε y)).comp
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y) =
          ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) y) := by
      rw [← mfderiv_comp _ hρd (hε.mdifferentiableAt (by simp)),
        show ρ ∘ ε = id from funext hinv, mfderiv_id]
    show _ = χ (ε y) * α (ρ (ε y)) fun a =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) (𝓡 n) ρ (ε y)
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y (w a))
    rw [hone, one_mul, hinv]
    exact congrArg (α y) (funext fun a => (congrArg (fun T => T (w a)) hcomp).symm)

end Manifold

end
