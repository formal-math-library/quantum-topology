/-
The differentials of the members of a family of functions.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The differentials of a family of functions

The differential at a point of the members of a smooth family of functions moves with the
differential of the velocity of the family.

## Main result

* `Manifold.hasDerivAt_mfderiv_family`: the derivative of the differentials.
-/

open Filter Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {G H N F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {t : ℝ}

/-- The derivatives of a family of functions move with the derivative of its velocity. -/
private theorem hasDerivAt_fderivWithin_family {Φ : ℝ × G → F} {R : Set G} {z₀ : G}
    (hR : UniqueDiffOn ℝ R) (hR' : R ⊆ closure (interior R)) (hz₀ : z₀ ∈ R)
    (hΦ : ContDiffWithinAt ℝ ∞ Φ (univ ×ˢ R) (t, z₀)) :
    HasDerivAt (fun r => fderivWithin ℝ (fun z => Φ (r, z)) R z₀)
      (fderivWithin ℝ (fun z => deriv (fun r => Φ (r, z)) t) R z₀) t := by
  let s : Set (ℝ × G) := univ ×ˢ R
  have hmem (r : ℝ) {z : G} (hz : z ∈ R) : (r, z) ∈ s := ⟨trivial, hz⟩
  have hus : UniqueDiffOn ℝ s := uniqueDiffOn_univ.prod hR
  have hcl : (t, z₀) ∈ closure (interior s) := by
    rw [interior_prod_eq, closure_prod_eq, interior_univ, closure_univ]
    exact ⟨trivial, hR' hz₀⟩
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hsymm := hΦ.isSymmSndFDerivWithinAt
    (by simpa [minSmoothness_of_isRCLikeNormedField] using h2) hus hcl (hmem t hz₀)
  set D := fderivWithin ℝ Φ s
  have hD : HasFDerivWithinAt D (fderivWithin ℝ D s (t, z₀)) s (t, z₀) :=
    ((hΦ.fderivWithin_right (m := ∞) hus (by simp) (hmem t hz₀)).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
  have hd : ∀ᶠ z in 𝓝[s] (t, z₀), HasFDerivWithinAt Φ (D z) s z := by
    have h := (hΦ.of_le (m := 1) (by simp)).eventually (by simp)
    rw [insert_eq_of_mem (hmem t hz₀)] at h
    exact h.mono fun z hz => (hz.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h3 : Tendsto (fun r => (r, z₀)) (𝓝 t) (𝓝[s] (t, z₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨(by fun_prop : Continuous fun r : ℝ => (r, z₀)).tendsto t,
      .of_forall fun r => hmem r hz₀⟩
  have h4 : Tendsto (fun z => (t, z)) (𝓝[R] z₀) (𝓝[s] (t, z₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun z : G => (t, z)).tendsto z₀).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z => hmem t⟩
  have h5 : HasFDerivWithinAt (fun z => deriv (fun r => Φ (r, z)) t)
      (((fderivWithin ℝ D s (t, z₀)).comp (.inr ℝ ℝ G)).flip (1, 0)) R z₀ := by
    have h6 := (hD.comp z₀ (hasFDerivAt_prodMk_right t z₀).hasFDerivWithinAt
      fun z => hmem t).clm_apply (hasFDerivWithinAt_const ((1, 0) : ℝ × G) z₀ R)
    have h7 (z : G) (hz : z ∈ R) (h : HasFDerivWithinAt Φ (D (t, z)) s (t, z)) :
        deriv (fun r => Φ (r, z)) t = D (t, z) (1, 0) :=
      (h.comp_hasDerivAt (f := fun r => (r, z)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
        (.of_forall fun r => hmem r hz)).deriv
    refine (h6.congr_fderiv (by simp)).congr_of_eventuallyEq ?_
      (h7 z₀ hz₀ (hd.self_of_nhdsWithin (hmem t hz₀)))
    filter_upwards [eventually_mem_nhdsWithin, h4.eventually hd] with z hz h using h7 z hz h
  have h6 := (hD.comp_hasDerivAt (f := fun r => (r, z₀)) t ((hasDerivAt_id t).prodMk
    (hasDerivAt_const t z₀)) (.of_forall fun r => hmem r hz₀)).clm_comp
      (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ G))
  have h7 : (fderivWithin ℝ D s (t, z₀) (1, 0)).comp (.inr ℝ ℝ G) =
      ((fderivWithin ℝ D s (t, z₀)).comp (.inr ℝ ℝ G)).flip (1, 0) :=
    ContinuousLinearMap.ext fun v => hsymm.eq (1, 0) (0, v)
  rw [ContinuousLinearMap.comp_zero, add_zero, h7] at h6
  rw [h5.fderivWithin (hR z₀ hz₀)]
  refine h6.congr_of_eventuallyEq ?_
  filter_upwards [h3.eventually hd] with r hr
  exact (hr.comp z₀ (hasFDerivAt_prodMk_right r z₀).hasFDerivWithinAt
    fun z => hmem r).fderivWithin (hR z₀ hz₀)

/-- The differential of a function is its derivative in the chart at the point. -/
private theorem mfderiv_eq_fderivWithin (g : N → F) (p : N) :
    (mfderiv K 𝓘(ℝ, F) g p : G →L[ℝ] F) =
      fderivWithin ℝ (fun z => g ((extChartAt K p).symm z)) (range K) (extChartAt K p p) := by
  by_cases h : DifferentiableWithinAt ℝ (fun z => g ((extChartAt K p).symm z)) (range K)
    (extChartAt K p p)
  · refine HasMFDerivAt.mfderiv ⟨?_, h.hasFDerivWithinAt⟩
    have h1 := h.continuousWithinAt.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨continuousAt_extChartAt (I := K) p, .of_forall fun q => mem_range_self _⟩)
    rw [extChartAt_to_inv] at h1
    refine h1.congr' ?_
    filter_upwards [extChartAt_source_mem_nhds (I := K) p] with q hq
    exact congrArg g ((extChartAt K p).left_inv hq)
  · rw [fderivWithin_zero_of_not_differentiableWithinAt h]
    exact mfderiv_zero_of_not_mdifferentiableAt fun h' =>
      h h'.hasMFDerivAt.2.differentiableWithinAt

/-- The differentials of a family of functions move with the differential of its velocity. -/
theorem hasDerivAt_mfderiv_family {f : ℝ → N → F} {p : N}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod K) 𝓘(ℝ, F) ∞ (fun q : ℝ × N => f q.1 q.2) (t, p)) :
    HasDerivAt (fun r => (mfderiv K 𝓘(ℝ, F) (f r) p : G →L[ℝ] F))
      (mfderiv K 𝓘(ℝ, F) (fun q => deriv (fun r => f r q) t) p : G →L[ℝ] F) t := by
  have hs : range (𝓘(ℝ, ℝ).prod K) = univ ×ˢ range K := by
    rw [modelWithCorners_prod_coe, range_prodMap, modelWithCornersSelf_coe, range_id]
  have h := hasDerivAt_fderivWithin_family K.uniqueDiffOn K.range_subset_closure_interior
    (mem_range_self _) (hs ▸ (contMDiffAt_iff.1 hf).2)
  simp only [mfderiv_eq_fderivWithin]
  exact h

end Manifold
