/-
The spaces of stable curves are compact.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelBase
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Final
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Compactness
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Converge
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Ultrafilter
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Contract
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Normalisation
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ForgetContinuity
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Unstable
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Compactness and local connectedness of the spaces of stable curves

A space with orbifold charts centred at all points is locally path connected, the images of small
balls being path connected.  The spaces of stable curves have charts at all curves, so they are
regular and locally path connected; they are compact, ultrafilters of smooth curves having stable
limits to which they converge; the spaces that are not stable are empty.  Forgetting a point is
continuous, the smooth curves being dense.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.locallyPathConnectedSpace`.
* `StableMappingClass.Moduli.exists_modelFamily`, `StableMappingClass.Moduli.compactSpace_moduli`,
  `StableMappingClass.Moduli.locallyPathConnectedSpace_moduli`,
  `StableMappingClass.Moduli.continuous_forgetClass_moduli`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- A space with charts centred at all points is locally path connected. -/
theorem OrbifoldChart.locallyPathConnectedSpace {d : ℕ} {X : Type u} [TopologicalSpace X]
    (h : ∀ x, ∃ c : OrbifoldChart d X, c.toFun 0 = x) : LocallyPathConnectedSpace X := by
  choose c hc using h
  have hbasis : ∀ x, (𝓝 x).HasBasis (fun r : ℝ => 0 < r ∧ ball 0 r ⊆ (c x).source)
      fun r => (c x).toFun '' ball 0 r := fun x => by
    have h := (nhds_basis_ball (x := (0 : Fin d → ℂ))).restrict_subset
      ((c x).isOpen_source.mem_nhds (c x).zero_mem)
    have h' := h.map (c x).toFun
    rwa [← (c x).nhds_eq_map (c x).zero_mem, hc] at h'
  refine LocallyPathConnectedSpace.of_bases hbasis fun x r hr => ?_
  exact ((convex_ball _ _).isPathConnected ⟨0, mem_ball_self hr.1⟩).image'
    ((c x).continuousOn.mono hr.2)

/-- Through the class of every curve passes a family of model curves. -/
theorem exists_modelFamily {g n : ℕ} (C : StableNodalCurve g n) :
    ∃ (F : CoverDiscs C) (D : Param F.crit C.nodes n → StableNodalCurve g n),
      (∀ᶠ w in 𝓝 (0 : Param F.crit C.nodes n), ∃ (hw : ‖w‖ < 1 / 8)
        (e : F.Carrier w hw ≃ₜ (D w).carrier) (ι : Fin (D w).nodes ≃ F.keptNode w),
        F.IsModelCurve w hw (D w) e ι) ∧
      StableNodalCurve.Moduli.mk (D 0) = StableNodalCurve.Moduli.mk C := by
  classical
  have := C.compactSpace
  obtain ⟨F, f, P, r, hF, -⟩ := exists_coverDiscs C 0
  let D : Param F.crit C.nodes n → StableNodalCurve g n := fun w =>
    if h : w ≠ 0 ∧ ‖w‖ < 1 / 8 then F.curve w ⟨f, P, r, hF⟩ h.2 else C
  refine ⟨F, D, ?_, by simp [D]⟩
  filter_upwards [(continuous_norm.tendsto' (0 : Param F.crit C.nodes n) 0 norm_zero
    ).eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num)] with w hw
  rcases eq_or_ne w 0 with rfl | hne
  · rw [show D 0 = C by simp [D]]
    exact ⟨hw, _, _, F.isModelCurve_base⟩
  · rw [show D w = F.curve w ⟨f, P, r, hF⟩ hw from dif_pos ⟨hne, hw⟩]
    exact ⟨hw, _, _, CoverDiscs.isModelCurve_curve ⟨f, P, r, hF⟩ hw⟩

/-- The charts of a stable type are centred at every point. -/
theorem exists_chart_centred {g n : ℕ} (hg : 2 < 2 * g + n) (x : StableNodalCurve.Moduli g n) :
    ∃ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n), c.toFun 0 = x := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  exact (exists_orbifoldChart hg C).imp fun _ hc => hc.1

/-- The spaces of stable curves of stable type are regular. -/
theorem regularSpace_moduli {g n : ℕ} (hg : 2 < 2 * g + n) :
    RegularSpace (StableNodalCurve.Moduli g n) :=
  have := t2Space g n
  OrbifoldChart.regularSpace (exists_chart_centred hg)

/-- The spaces of stable curves of stable type are locally path connected. -/
theorem locallyPathConnectedSpace_moduli {g n : ℕ} (hg : 2 < 2 * g + n) :
    LocallyPathConnectedSpace (StableNodalCurve.Moduli g n) :=
  OrbifoldChart.locallyPathConnectedSpace (exists_chart_centred hg)

/-- Forgetting a point is continuous. -/
theorem continuous_forgetClass_moduli {g n : ℕ} (h : 2 < 2 * g + n) :
    Continuous (forgetClass (g := g) (n := n) h) :=
  have := regularSpace_moduli h
  continuous_forgetClass h (dense_smooth exists_modelFamily) tendsto_mk_of_isNearlyWithin

/-- **Compactness of the spaces of stable curves.** -/
theorem compactSpace_moduli (g n : ℕ) : CompactSpace (StableNodalCurve.Moduli g n) := by
  by_cases hgn : 2 < 2 * g + n
  · have := regularSpace_moduli hgn
    exact compactSpace_of_limits (dense_smooth exists_modelFamily) exists_nodal_limit
      (fun C _ hgenus z hz l hl => exists_stable_of_nearlyWithin hgn C hgenus hz hl)
      tendsto_mk_of_isNearlyWithin
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hgn)
    exact Finite.compactSpace

end StableMappingClass.Moduli
