/-
Complex phases on parts of a manifold that nearly agree are near one phase.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing phases

A partition of unity makes one complex function out of phases given near each point.  When these
nearly agree, the function has no zero and can be divided by its length.

## Main result

* `Manifold.exists_contMDiff_norm_sub_le`
-/

open Metric Set
open scoped ContDiff Manifold

/-- **Local phases** that nearly agree are near a global one. -/
theorem Manifold.exists_contMDiff_norm_sub_le {E H X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]
    {η : ℝ} (hη : η < 1) {U : X → Set X} {g : X → X → ℂ} (hU : ∀ x, IsOpen (U x) ∧ x ∈ U x)
    (hg : ∀ x, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (g x) (U x)) (h1 : ∀ x, ∀ y ∈ U x, ‖g x y‖ = 1)
    (h : ∀ x x', ∀ y ∈ U x ∩ U x', ‖g x y - g x' y‖ ≤ η) :
    ∃ γ : X → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ y, ‖γ y‖ = 1) ∧
      ∀ x, ∀ y ∈ U x, ‖γ y - g x y‖ ≤ 2 * η := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U
    (fun x => (hU x).1) fun x _ => mem_iUnion.2 ⟨x, (hU x).2⟩
  let σ : X → ℂ := fun y => ∑ᶠ i, ρ i y • g i y
  have hσ : ContMDiff I 𝓘(ℝ, ℂ) ∞ σ := ρ.contMDiff_finsum_smul fun i y hy =>
    (hg i).contMDiffAt ((hU i).1.mem_nhds (hρ i hy))
  have hσg (x y) (hy : y ∈ U x) : ‖σ y - g x y‖ ≤ η := by
    rw [← dist_eq_norm]
    exact ρ.finsum_smul_mem_convex (mem_univ y) (fun i hi => mem_closedBall.2 <| by
      rw [dist_eq_norm]
      exact h i x y ⟨hρ i (subset_closure hi), hy⟩) (convex_closedBall (g x y) η)
  have habs (x y) (hy : y ∈ U x) : |‖σ y‖ - 1| ≤ η := by
    rw [← h1 x y hy]
    exact (abs_norm_sub_norm_le _ _).trans (hσg x y hy)
  have hpos (y) : 0 < ‖σ y‖ := by linarith [(abs_le.1 (habs y y (hU y).2)).1]
  refine ⟨fun y => ‖σ y‖⁻¹ • σ y, fun y => ?_, fun y => ?_, fun x y hy => ?_⟩
  · have hne : σ y ≠ 0 := norm_pos_iff.1 (hpos y)
    exact ContMDiffAt.comp y (g := fun w : ℂ => ‖w‖⁻¹ • w)
      (((contDiffAt_norm ℝ hne).inv (hpos y).ne').smul contDiffAt_id).contMDiffAt (hσ y)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos y).ne']
  · have e : ‖‖σ y‖⁻¹ • σ y - σ y‖ = |‖σ y‖ - 1| := by
      rw [show ‖σ y‖⁻¹ • σ y - σ y = (‖σ y‖⁻¹ - 1) • σ y by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, ← abs_of_pos (hpos y), ← abs_mul, abs_of_pos (hpos y), sub_mul,
        inv_mul_cancel₀ (hpos y).ne', one_mul, abs_sub_comm]
    calc ‖‖σ y‖⁻¹ • σ y - g x y‖ ≤ ‖‖σ y‖⁻¹ • σ y - σ y‖ + ‖σ y - g x y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * η := by linarith [e.trans_le (habs x y hy), hσg x y hy]
