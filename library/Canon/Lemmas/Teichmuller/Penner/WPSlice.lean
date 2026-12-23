/-
The form on the common zeros of the twists from countably many reflections.
-/
import Canon.Lemmas.Teichmuller.Penner.WPTwoForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# The form on the slice of vanishing twists

If countably many anti-invariant maps are such that each common zero of the twists is fixed by one
of them, then by the category theorem the fixing map can be kept near the points of a dense subset
of the zeros, where the form therefore vanishes on the common kernel; by continuity it vanishes
there at every zero.

## Main statements

* `Teichmuller.Penner.apply_eq_zero_of_countable_antiInvariant`: the vanishing.
-/

namespace Teichmuller.Penner

open Set Filter
open scoped ContDiff Topology

variable {ι κ I : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The form vanishes on the slice.** -/
theorem apply_eq_zero_of_countable_antiInvariant [Countable I]
    {P : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} {τ : κ → (ι → ℝ) → ℝ} {X : κ → (ι → ℝ) → ι → ℝ}
    (hτ : ∀ j, ContDiff ℝ ∞ (τ j)) (hX : ∀ k, Continuous (X k))
    (hdual : ∀ j k y, fderiv ℝ (τ j) y (X k y) = if j = k then 1 else 0)
    (σ : I → (ι → ℝ) → ι → ℝ) (hσ : ∀ i, ContDiff ℝ ∞ (σ i))
    (hanti : ∀ i z a b, P (fderiv ℝ (σ i) z a) (fderiv ℝ (σ i) z b) = -P a b)
    (hcover : ∀ z, (∀ j, τ j z = 0) → ∃ i, σ i z = z) {y : ι → ℝ} (hy : ∀ j, τ j y = 0)
    {a b : ι → ℝ} (ha : ∀ j, fderiv ℝ (τ j) y a = 0) (hb : ∀ j, fderiv ℝ (τ j) y b = 0) :
    P a b = 0 := by
  set V : Set (ι → ℝ) := {z | ∀ j, τ j z = 0} with hV
  have hVc : IsClosed V := by
    rw [hV, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (hτ j).continuous continuous_const
  have : CompleteSpace V := hVc.completeSpace_coe
  let A : I → Set V := fun i => {z | σ i z = z}
  have hA : ∀ i, IsClosed (A i) := fun i =>
    isClosed_eq ((hσ i).continuous.comp continuous_subtype_val) continuous_subtype_val
  have hdense := dense_iUnion_interior_of_closed hA (by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨i, hi⟩ := hcover z z.2
    exact mem_iUnion.2 ⟨i, hi⟩)
  let proj : (ι → ℝ) → (ι → ℝ) → ι → ℝ := fun z a => a - ∑ k, fderiv ℝ (τ k) z a • X k z
  have hproj : ∀ z a j, fderiv ℝ (τ j) z (proj z a) = 0 := fun z a j => by simp [proj, hdual]
  have hpc : ∀ a, Continuous fun z : V => proj z a := fun a => by
    refine continuous_const.sub (continuous_finsetSum _ fun k _ => ?_)
    exact ((((hτ k).continuous_fderiv (by simp)).clm_apply continuous_const).comp
      continuous_subtype_val).smul ((hX k).comp continuous_subtype_val)
  set f : V → ℝ := fun z => P (proj z a) (proj z b)
  have hf : Continuous f := (P.continuous.comp (hpc a)).clm_apply (hpc b)
  have hzero : ∀ z ∈ ⋃ i, interior (A i), f z = (fun _ : V => (0 : ℝ)) z := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    have hfix : ∀ᶠ w in 𝓝[V] (z : ι → ℝ), σ i w = w := by
      rw [← map_nhds_subtype_val z, eventually_map]
      exact mem_interior_iff_mem_nhds.1 hi
    have hindep : LinearIndependent ℝ fun j => fderiv ℝ (τ j) (z : ι → ℝ) := by
      refine Fintype.linearIndependent_iff.2 fun g hg k => ?_
      simpa [hdual, sum_apply] using DFunLike.congr_fun hg (X k z)
    exact apply_eq_zero_of_antiInvariant (fun j => (hτ j).contDiffAt) (hσ i).contDiffAt z.2 hindep
      hfix (hanti i z) (hproj z a) (hproj z b)
  have h := congrFun (Continuous.ext_on hdense hf continuous_const hzero) ⟨y, hy⟩
  simpa [f, proj, ha, hb] using h

end Teichmuller.Penner
