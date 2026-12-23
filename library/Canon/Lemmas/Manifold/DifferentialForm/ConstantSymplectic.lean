import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Constant symplectic forms

A non-degenerate alternating form on `ℝⁿ`, read as a constant two-form, is a symplectic form on
`ℝⁿ` seen as an open subset of itself.
-/

open TopologicalSpace Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A constant non-degenerate two-form on an open subset of `ℝⁿ` is symplectic. -/
theorem exists_symplecticForm_const_opens {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) (hφ : ∀ v, (∀ w, φ ![v, w] = 0) → v = 0) :
    ∃ σ : SymplecticForm (𝓡 n) U, σ.toFun = fun _ => φ := by
  have hd : ∀ (x : U), ∀ y ∈ (extChartAt (𝓡 n) x).target,
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    intro x y hy
    have hval : (extChartAt (𝓡 n) x : U → EuclideanSpace ℝ (Fin n)) = Subtype.val := rfl
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy
    rw [hval, Manifold.mfderiv_opens_subtype_val, modelWithCornersSelf_coe, Set.range_id,
      mfderivWithin_univ] at h
    exact (ContinuousLinearMap.id_comp _).symm.trans h
  have hl : ∀ x, Manifold.localTwoForm (𝓡 n) U (fun _ => φ) x
      =ᶠ[𝓝 (extChartAt (𝓡 n) x x)] fun _ => φ := by
    intro x
    filter_upwards [extChartAt_target_mem_nhds x] with y hy
    ext v
    simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id,
      mfderivWithin_univ, hd x y hy]
    rfl
  refine ⟨⟨fun _ => φ, fun x => ?_, fun x => ?_, fun _ v hv => hφ v hv⟩, rfl⟩
  · exact contDiffWithinAt_const.congr_of_eventuallyEq ((hl x).filter_mono nhdsWithin_le_nhds)
      (hl x).eq_of_nhds
  · rw [((hl x).filter_mono nhdsWithin_le_nhds).extDerivWithin_eq (hl x).eq_of_nhds]
    simp only [extDerivWithin, fderivWithin_const_apply]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

/-- A constant non-degenerate two-form on the open subset `⊤` of `ℝⁿ` is symplectic. -/
theorem exists_symplecticForm_const {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) (hφ : ∀ v, (∀ w, φ ![v, w] = 0) → v = 0) :
    ∃ σ : SymplecticForm (𝓡 n) (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
      σ.toFun = fun _ => φ :=
  exists_symplecticForm_const_opens ⊤ φ hφ

end Manifold
