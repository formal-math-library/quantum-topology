/-
Functions of a chart about a tube.
-/
import Canon.Lemmas.Manifold.DomainFunction
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Manifold3.Stabilisation

/-!
# Functions of a chart about a tube

A copy of space in which a domain is the lower half-space has the height and the function of the
tube `Manifold3.stabilisationTube`.  Both extend from a large ball to the whole manifold, the first
as a function of the domain and the second as a function that is not small off the ball.

## Main results

* `Manifold3.ArcStabilisation.exists_chartFunctions`: the two functions.
-/

open Set Filter Function Metric Topology
open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.ArcStabilisation

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The function of the tube is smooth. -/
theorem contDiff_stabilisationTube : ContDiff ℝ ∞ stabilisationTube := by
  unfold stabilisationTube
  fun_prop

/-- The function of the tube is not small off a large ball. -/
theorem le_stabilisationTube {q : E3} (hq : 3 < ‖q‖) : 1 / 16 ≤ stabilisationTube q := by
  have h1 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rw [stabilisationTube]
  rcases le_total 1 (q 1 ^ 2) with h | h
  · nlinarith [sq_nonneg (q 0 ^ 2 + q 2 ^ 2 - 1)]
  · have h2 : 8 ≤ q 0 ^ 2 + q 2 ^ 2 := by nlinarith
    nlinarith [sq_nonneg (q 1)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **Functions of a chart about a tube.** -/
theorem exists_chartFunctions {φ : E3 → M} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Injective φ) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hfφ : ∀ q, f (φ q) ≤ 0 ↔ q 2 ≤ 0) :
    ∃ a b : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b ∧
      (∀ x, a x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a x ≠ 0) ∧ (∀ x, a x ≤ 0 ↔ f x ≤ 0) ∧
      (∀ q ∈ closedBall (0 : E3) 3, ∀ᶠ z in 𝓝 q, a (φ z) = z 2 ∧ b (φ z) = stabilisationTube z) ∧
      ∀ x ∉ φ '' closedBall (0 : E3) 3, 1 / 16 ≤ b x := by
  obtain ⟨e, hes, het, rfl, he, he'⟩ := exists_openPartialHomeomorph_of_injOn isOpen_univ
    hinj.injOn fun q _ => hφ q
  rw [image_univ] at het
  have hU : IsOpen (range e) := het ▸ e.open_target
  have hK : IsCompact (e '' closedBall (0 : E3) 3) :=
    (isCompact_closedBall 0 3).image hφ.contMDiff.continuous
  rw [het] at he'
  have hleft : ∀ q, e.symm (e q) = q := fun q => e.left_inv (hes ▸ mem_univ q)
  have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (e.symm x) 2) (range e) :=
    (show ContDiff ℝ ∞ fun q : E3 => q 2 by fun_prop).contMDiff.comp_contMDiffOn he'
  have hb : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => stabilisationTube (e.symm x)) (range e) :=
    contDiff_stabilisationTube.contMDiff.comp_contMDiffOn he'
  have hg0 : ∀ x ∈ range e, (e.symm x) 2 = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (e.symm x) 2) x ≠ 0 := by
    rintro _ ⟨q, rfl⟩ -
    refine mfderiv_ne_zero_iff.2 ⟨mfderiv (𝓡 3) (𝓡 3) e q (EuclideanSpace.single 2 1 : E3), ?_⟩
    rw [rate_mfderiv ((hg.contMDiffAt (hU.mem_nhds ⟨q, rfl⟩)).mdifferentiableAt (by simp))
      (hφ.contMDiff.mdifferentiableAt (by simp))]
    have h1 : (fun x => (e.symm x) 2) ∘ e = EuclideanSpace.proj (𝕜 := ℝ) 2 := funext fun z => by
      simp [hleft]
    rw [h1, ContinuousLinearMap.fderiv]
    simp
  obtain ⟨a, ha, ha0, haf, haK⟩ := exists_domainFunction_eq_nhdsSet hf hf0 hU hg hg0 (by
    rintro _ ⟨q, rfl⟩
    rw [hfφ, hleft]) hK (image_subset_range _ _)
  obtain ⟨b, χ, hbs, -, hχI, hχ0, hbχ, hbK⟩ :=
    exists_contMDiff_eq_nhdsSet (contMDiff_const (c := (1 : ℝ))) hU hb hK (image_subset_range _ _)
  refine ⟨a, b, ha, hbs, ha0, haf, fun q hq => ?_, fun x hx => ?_⟩
  · have h1 := (mem_nhdsSet_iff_forall.1 (haK.and hbK)) (e q) ⟨q, hq, rfl⟩
    filter_upwards [hφ.contMDiff.continuous.continuousAt.eventually h1] with z hz
    simpa [hleft] using hz
  · rw [hbχ]
    by_cases hxU : x ∈ range e
    · obtain ⟨q, rfl⟩ := hxU
      have h1 : 1 / 16 ≤ stabilisationTube q := le_stabilisationTube (not_le.1 fun h =>
        hx ⟨q, mem_closedBall_zero_iff.2 h, rfl⟩)
      rw [hleft]
      nlinarith [mul_nonneg (hχI (e q)).1 (sub_nonneg.2 h1), (hχI (e q)).2]
    · rw [(hχ0 x hxU).self_of_nhds]
      norm_num

end Manifold3.ArcStabilisation
