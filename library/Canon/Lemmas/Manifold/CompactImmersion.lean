/-
Smooth maps to a Euclidean space that are immersions near a compact set.
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Immersions near compact sets

Finitely many bump functions in charts make a smooth map of a manifold to a Euclidean space whose
differentials are injective at the points of a given compact set.

## Main results

* `Manifold.exists_contMDiff_injective_mfderiv`: such a map exists.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Some smooth map to a Euclidean space has injective differentials at the points of a compact
set. -/
theorem exists_contMDiff_injective_mfderiv [T2Space M] {K : Set M} (hK : IsCompact K) :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)), ContMDiff I (𝓡 n) ∞ e ∧
      ∀ x ∈ K, Injective (mfderiv I (𝓡 n) e x) := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  let χ : ∀ y : M, SmoothBumpFunction I y := fun y => Classical.arbitrary _
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun y => {x | ∀ᶠ x' in 𝓝 x, χ y x' = 1})
    fun y _ => isOpen_setOfPred_eventually_nhds.mem_nhds (χ y).eventuallyEq_one
  let e : M → (t → E) := fun x y => χ y x • extChartAt I (y : M) x
  have he : ContMDiff I 𝓘(ℝ, t → E) ∞ e :=
    contMDiff_pi_space.2 fun y => (χ y).contMDiff_smul contMDiffOn_extChartAt
  let L : (t → E) ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (t → E))) := toEuclidean
  refine ⟨_, L ∘ e, L.contDiff.contMDiff.comp he, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  have hys : x ∈ (extChartAt I y).source := by
    rw [extChartAt_source]
    exact (χ y).support_subset_source (by
      rw [mem_support, (show ∀ᶠ x' in 𝓝 x, χ y x' = 1 from hxy).self_of_nhds]
      exact one_ne_zero)
  have h1 : HasMFDerivAt I 𝓘(ℝ, E) (fun x => e x ⟨y, hy⟩) x
      (mfderiv I 𝓘(ℝ, E) (extChartAt I y) x) := by
    rw [extChartAt_source] at hys
    refine (mdifferentiableAt_extChartAt hys).hasMFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [show ∀ᶠ x' in 𝓝 x, χ y x' = 1 from hxy] with x' hx'
    simp [e, hx']
  let P : EuclideanSpace ℝ (Fin (finrank ℝ (t → E))) →L[ℝ] E :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : t => E) ⟨y, hy⟩).comp
      (L.symm : EuclideanSpace ℝ (Fin (finrank ℝ (t → E))) →L[ℝ] (t → E))
  have h2 : HasMFDerivAt I 𝓘(ℝ, E) (fun x => e x ⟨y, hy⟩) x
      (P.comp (mfderiv I (𝓡 _) (L ∘ e) x)) := by
    have h3 := ((L.contDiff.contMDiff.comp he).mdifferentiableAt (by simp) (x := x)).hasMFDerivAt
    refine ((P.hasMFDerivAt (x := (L ∘ e) x)).comp x h3).congr_of_eventuallyEq
      (Eventually.of_forall fun x' => ?_)
    simp [P]
  have h5 := hasMFDerivAt_unique h1 h2
  intro v w hvw
  refine (isInvertible_mfderiv_extChartAt hys).injective ?_
  rw [h5]
  exact congrArg P hvw

end Manifold

end
