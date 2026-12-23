/-
The Harnack inequality of standard solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitFlow
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.HarnackBound
import Canon.Lemmas.Riemannian.Surgery.Harnack.Complete
import Canon.Lemmas.Riemannian.Surgery.Harnack.SectionalThree
import Canon.Lemmas.Riemannian.Surgery.Harnack.Trace
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.LowerBound

/-!
# The Harnack inequality of standard solutions

The slices of a standard solution are complete, non-negatively curved and have all derivatives of
the curvature bounded, so Hamilton's inequality applies from the time zero: `t R` does not
decrease. On a limit of blow-ups this is the bound of the curvature backwards in time.

* `Riemannian.IsStandardSolution.exists_isRicciFlowOn`: the flow of metrics on the manifold.
* `Riemannian.IsStandardSolution.mul_scal_le_mul_scal`: `t R` does not decrease.
-/

open scoped Manifold ContDiff Topology
open Bundle Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian.Coord

/-- A flow on all of `ℝ³` is a Ricci flow of metrics. -/
theorem IsFlowOn.exists_metric_flow {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {I : Set ℝ}
    (hG : IsFlowOn G I univ) (hI : I.OrdConnected) (hI' : I.Nontrivial) :
    ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x),
      IsRicciFlowOn g I ∧ ∀ t ∈ I, ∀ x, (g t).inner x = G t x := by
  obtain ⟨g, hg, hgG⟩ := exists_isRicciFlowOn_of_charts (κ := Unit)
    (P := fun _ => OpenPartialHomeomorph.refl (Space 3)) (I := I)
    (fun _ => by simp [chartedSpaceSelf_atlas]) (by simp [iUnion_const]) (fun _ => G) hI hI'
    (fun _ => by simpa using hG) fun t _ _ _ y _ _ =>
      Filter.Eventually.of_forall fun z u v => by simp
  refine ⟨g, hg, fun t ht x => ?_⟩
  have h1 : chartMetric (g t).inner (chartAt (Space 3) x) x = G t x := by
    simpa [chartAt_self_eq] using hgG t ht () x (mem_univ _)
  rw [← h1]
  exact ((congrArg (chartMetric (g t).inner (chartAt (Space 3) x))
    (show x = chartAt (Space 3) x x by rw [chartAt_self_eq]; rfl)).trans
      (LocalModels.chartMetric_chartAt _ _)).symm

end Riemannian.Coord

namespace Riemannian.IsStandardSolution

open Coord

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T : ℝ}

/-- A standard solution is a Ricci flow of metrics on `ℝ³`. -/
theorem exists_isRicciFlowOn (h : IsStandardSolution G T) :
    ∃ g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x),
      IsRicciFlowOn g (Ico 0 T) ∧ ∀ t ∈ Ico 0 T, ∀ x, (g t).inner x = G t x :=
  h.isFlowOn.exists_metric_flow ordConnected_Ico
    ⟨0, ⟨le_rfl, h.pos⟩, T / 2, ⟨by linarith [h.pos], by linarith [h.pos]⟩, by linarith [h.pos]⟩

/-- The curvature and its derivatives in the chart of `ℝ³`. -/
theorem global_scal_eq_and_derivSq_eq {m : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ}
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x)}
    (hg : ∀ x, g.inner x = m x) (x : Space 3) :
    Global.scal g x = scal m x ∧ ∀ k, Global.derivSq g k x = derivSq m k x := by
  obtain ⟨h1, h2⟩ := Global.chartG_eq_of_inner hg x
  exact ⟨by rw [Global.scal, h1, h2], fun k => by rw [Global.derivSq, h1, h2]⟩

/-- **The Harnack inequality**: `t R` does not decrease along a standard solution. -/
theorem mul_scal_le_mul_scal (h : IsStandardSolution G T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t < T) (y : Space 3) : s * scal (G s) y ≤ t * scal (G t) y := by
  rcases (hs.trans hst).eq_or_lt with rfl | ht0
  · rw [le_antisymm hst hs]
  obtain ⟨g, hg, hgG⟩ := h.exists_isRicciFlowOn
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht
  have hg' : IsRicciFlowOn g (Icc 0 t) :=
    hg.mono hsub ordConnected_Icc ⟨0, ⟨le_rfl, ht0.le⟩, t, ⟨ht0.le, le_rfl⟩, ht0.ne⟩
  obtain ⟨K, hK⟩ := h.bounded t ht 0
  obtain ⟨Λ, hΛ, hexh⟩ := exists_exhaustion K t
  have hc : ∀ u ∈ Icc 0 t, IsComplete (g u) := fun u hu =>
    isComplete_of_inner_eq (hgG u (hsub hu)) hΛ (hexh G T h ht hK u hu)
  obtain ⟨C₁, hC₁⟩ := h.bounded t ht 1
  obtain ⟨C₂, hC₂⟩ := h.bounded t ht 2
  have hB : ∀ u ∈ Icc 0 t, ∀ x, ∀ k ≤ 2, Global.derivSq (g u) k x ≤ max K (max C₁ C₂) := by
    intro u hu x k hk
    rw [(global_scal_eq_and_derivSq_eq (hgG u (hsub hu)) x).2 k]
    interval_cases k
    · exact (hK u hu x).trans (le_max_left _ _)
    · exact (hC₁ u hu x).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC₂ u hu x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hnn := h.hasNonnegSectionalCurvature (hsub ⟨le_rfl, ht0.le⟩) (hgG 0 (hsub ⟨le_rfl, ht0.le⟩))
  have hH : ∀ u ∈ Ioo 0 t, 0 ≤ Global.lap (g u) (Global.scal (g u)) y +
      2 * Global.ricNormSq (g u) y + Global.scal (g u) y / (u - 0) := fun u hu => by
    have hu' := Ioo_subset_Icc_self hu
    have h1 := Global.deriv_scal_add_div_nonneg hg' hu' hu.1
      (Global.isNonnegOperator_harnack_of_isComplete hg' hc hB
        (fun z => Global.isNonnegOperator_curvatureOperator_of_le_three le_rfl (hnn z)) hu' y)
    rw [(hg'.hasDerivWithinAt_scal hu' y).derivWithin (uniqueDiffOn_Icc ht0 u hu')] at h1
    simpa using h1
  have h2 := scal_mul_sub_le hg' hH ⟨hs, hst⟩
  rw [(global_scal_eq_and_derivSq_eq (hgG s (hsub ⟨hs, hst⟩)) y).1,
    (global_scal_eq_and_derivSq_eq (hgG t ⟨ht0.le, ht⟩) y).1] at h2
  linarith

end Riemannian.IsStandardSolution
