/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.CirclePowers
import Canon.Lemmas.Topology.AnnulusCore
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Closed paths in a solid torus

Let a solid torus be mapped to a space whose fundamental group has no torsion. If this map is not
null-homotopic, then a closed path in the solid torus is null-homotopic there exactly when its image
is null-homotopic in the space.

## Main results

* `FundamentalGroup.nullhomotopic_comp_solidTorus_iff`
-/

open Metric

/-- **Closed paths in a solid torus.**  If a map of the solid torus `S¹ × D²` to a space without
torsion in its fundamental group is not null-homotopic, a closed path in the solid torus is
null-homotopic if and only if its image is. -/
theorem FundamentalGroup.nullhomotopic_comp_solidTorus_iff {X : Type*} [TopologicalSpace X]
    (htf : ∀ (y : X) (g : FundamentalGroup X y), IsOfFinOrder g → g = 1)
    {V : C(Circle × closedBall (0 : ℂ) 1, X)} (hV : ¬ V.Nullhomotopic)
    (c : C(Circle, Circle × closedBall (0 : ℂ) 1)) :
    (V.comp c).Nullhomotopic ↔ c.Nullhomotopic := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := contractibleSpace_closedBall zero_le_one
  obtain ⟨v, hv⟩ := id_nullhomotopic (closedBall (0 : ℂ) 1)
  let core : C(Circle, Circle × closedBall (0 : ℂ) 1) := .prodMk (.id _) (.const _ v)
  refine ⟨fun h => ?_, fun h => h.comp_right V⟩
  set n := Circle.degree (ContinuousMap.fst.comp c) with hn
  have h1 : c.Homotopic (core.comp (Circle.zpowMap n)) :=
    ContinuousMap.Homotopic.prodMk (f₀ := ContinuousMap.fst.comp c) (f₁ := Circle.zpowMap n)
      (g₀ := ContinuousMap.snd.comp c) (g₁ := .const _ v)
      (Circle.homotopic_of_degree_eq (hn.symm.trans (Circle.degree_zpow n).symm))
      (hv.comp (.refl (ContinuousMap.snd.comp c)))
  rcases eq_or_ne n 0 with h0 | h0
  · refine ⟨(1, v), h1.trans ?_⟩
    rw [h0, show core.comp (Circle.zpowMap 0) = .const _ (1, v) from ContinuousMap.ext fun z =>
      Prod.ext (zpow_zero z) rfl]
  · obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy⟩ := nullhomotopic_of_comp_zpowMap htf (γ := V.comp core) h0
      ⟨x, ((ContinuousMap.Homotopic.refl V).comp h1.symm).trans hx⟩
    have h2 : (ContinuousMap.id (Circle × closedBall (0 : ℂ) 1)).Homotopic (core.comp .fst) :=
      ContinuousMap.Homotopic.prodMk (f₀ := .fst) (f₁ := .fst) (g₀ := .snd) (g₁ := .const _ v)
        (.refl _) (hv.comp (.refl .snd))
    exact (hV ⟨y, ((ContinuousMap.Homotopic.refl V).comp h2).trans
      (hy.comp (.refl ContinuousMap.fst))⟩).elim
