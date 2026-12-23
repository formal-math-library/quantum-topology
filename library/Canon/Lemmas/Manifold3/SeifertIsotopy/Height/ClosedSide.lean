/-
A closed side of a regular level has the group of the open side.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.PuncturedBand

/-!
# Closed and open sides

A closed side of a level with a band flow is pushed into the open side with any given point of the
open side fixed. So the two sides have the same groups.

## Main results

* `Manifold3.SeifertIsotopy.bijective_map_lt_le`,
  `Manifold3.SeifertIsotopy.bijective_map_gt_ge`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ}

/-- **Above a level** the open side has the group of the closed one. -/
theorem bijective_map_gt_ge (hΘ : Thin.IsBandFlow h Θ t δ) (hh : Continuous h)
    (x : {y | t < h y}) : Bijective (FundamentalGroup.map
      (ContinuousMap.inclusion (fun y (hy : t < h y) => hy.le) : C({y | t < h y}, {y | t ≤ h y})) x) := by
  have hx : t < h x := x.2
  set d := min δ (h x - t) with hd
  have hd0 : 0 < d := lt_min hΘ.pos (sub_pos.2 hx)
  let a : M → ℝ := fun y => max 0 (d - (h y - t))
  have key : ∀ y, t ≤ h y → ∀ s ∈ Icc (0 : ℝ) 1,
      h y ≤ h (Θ (s * a y) y) ∧ (s = 1 → t < h (Θ (s * a y) y)) := by
    intro y hy s hs
    rcases le_or_gt d (h y - t) with hle | hgt
    · have : a y = 0 := max_eq_left (by linarith)
      rw [this, mul_zero, hΘ.map_zero]
      exact ⟨le_rfl, fun _ => by linarith⟩
    · have ha : a y = d - (h y - t) := max_eq_right (by linarith)
      have ha0 : 0 ≤ a y := le_max_left _ _
      have hsa : s * a y ≤ a y := mul_le_of_le_one_left ha0 hs.2
      have hdδ : d ≤ δ := min_le_left _ _
      rw [hΘ.height _ _ (abs_le.2 ⟨by linarith [hΘ.pos], by linarith⟩)
        (abs_le.2 ⟨by nlinarith [hs.1, hΘ.pos], by linarith⟩)]
      refine ⟨by nlinarith [hs.1], fun h1 => ?_⟩
      rw [h1, one_mul, ha]
      linarith
  have hax : a x = 0 := max_eq_left (by linarith [min_le_right δ (h x - t)])
  have hc : Continuous fun p : ℝ × M => Θ (p.1 * a p.2) p.2 :=
    hΘ.continuous.comp ((continuous_fst.mul ((continuous_const.max (continuous_const.sub
      (hh.sub continuous_const))).comp continuous_snd)).prodMk continuous_snd)
  let i : C({y | t < h y}, {y | t ≤ h y}) :=
    ContinuousMap.inclusion fun y (hy : t < h y) => hy.le
  let r : C({y | t ≤ h y}, {y | t < h y}) :=
    ⟨fun y => ⟨Θ (1 * a y) y, (key y y.2 1 (by simp)).2 rfl⟩,
      (hc.comp ((continuous_const (y := (1 : ℝ))).prodMk continuous_subtype_val)).subtype_mk _⟩
  have hr : r (i x) = x := Subtype.ext (show Θ (1 * a x) (x : M) = x by
    rw [hax, mul_zero, hΘ.map_zero])
  have hI : Continuous fun p : I × {y | t ≤ h y} => ((p.1 : ℝ), (p.2 : M)) := by fun_prop
  have hI' : Continuous fun p : I × {y | t < h y} => ((p.1 : ℝ), (p.2 : M)) := by fun_prop
  have hb := FundamentalGroup.bijective_mapOfEq_of_homotopicRel i r (x := x) (y := i x) rfl hr
    (ContinuousMap.HomotopicRel.symm ⟨{
      toFun := fun p => ⟨Θ ((p.1 : ℝ) * a p.2) p.2,
        lt_of_lt_of_le p.2.2 (key _ (le_of_lt p.2.2) _ p.1.2).1⟩
      continuous_toFun := (hc.comp hI').subtype_mk _
      map_zero_left := fun y => Subtype.ext (by simp [hΘ.map_zero])
      map_one_left := fun y => Subtype.ext (by simp [r, i]; rfl)
      prop' := fun s y hy => by
        rw [mem_singleton_iff] at hy
        subst hy
        exact Subtype.ext (by simp [hax, hΘ.map_zero]) }⟩)
    (ContinuousMap.HomotopicRel.symm ⟨{
      toFun := fun p => ⟨Θ ((p.1 : ℝ) * a p.2) p.2,
        le_trans p.2.2 (key _ p.2.2 _ p.1.2).1⟩
      continuous_toFun := (hc.comp hI).subtype_mk _
      map_zero_left := fun y => Subtype.ext (by simp [hΘ.map_zero])
      map_one_left := fun y => Subtype.ext (by simp [r, i]; rfl)
      prop' := fun s y hy => by
        rw [mem_singleton_iff] at hy
        subst hy
        exact Subtype.ext (show Θ ((s : ℝ) * a x) (x : M) = x by rw [hax, mul_zero, hΘ.map_zero]) }⟩)
  exact (funext fun p => FundamentalGroup.mapOfEq_rfl_apply i p) ▸ hb

/-- **Below a level** the open side has the group of the closed one. -/
theorem bijective_map_lt_le (hΘ : Thin.IsBandFlow h Θ t δ) (hh : Continuous h)
    (x : {y | h y < t}) : Bijective (FundamentalGroup.map
      (ContinuousMap.inclusion (fun y (hy : h y < t) => hy.le) : C({y | h y < t}, {y | h y ≤ t})) x) := by
  have key : ∀ (S T : Set M) (hST : S ⊆ T), S = {y | -t < -h y} → T = {y | -t ≤ -h y} →
      ∀ x : S, Bijective (FundamentalGroup.map (ContinuousMap.inclusion hST) x) := by
    rintro S T hST rfl rfl x
    exact bijective_map_gt_ge hΘ.neg hh.neg x
  exact key _ _ _ (by simp) (by simp) x

end Manifold3.SeifertIsotopy

end
