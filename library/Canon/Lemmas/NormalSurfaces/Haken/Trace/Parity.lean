/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Sheets
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Data.ZMod.Basic

/-!
# A part of the zero set of a function that separates

In a simply connected space a clopen part of the zero set of a function cuts every loop evenly:
two nearby points on opposite sides of the part cannot be joined by a path that avoids it.

* `NormalSurfaces.Haken.false_of_path_avoiding_zeros`: the statement.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology

namespace NormalSurfaces.Haken

/-- **Nearby points on opposite sides of a clopen part of the zero set are not joined off it.** -/
theorem false_of_path_avoiding_zeros {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {h : X → ℝ} (hh : Continuous h) {P : X → Prop}
    (hP : ∀ x, h x = 0 → ∀ᶠ y in 𝓝 x, h y = 0 → (P y ↔ P x)) {z : X} (hz : h z = 0) (hPz : P z)
    (hjoin : ∀ V ∈ 𝓝 z, ∃ p ∈ V, ∃ q ∈ V, 0 < h p ∧ h q < 0 ∧
      JoinedIn {y | ¬ (h y = 0 ∧ P y)} p q) : False := by
  classical
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let φ : X → X → Multiplicative (ZMod 2) := fun x y => if (h x = 0 ∧ P x) ∧ h y < 0 then a else 1
  have hφ1 : ∀ x y, ¬ (h x = 0 ∧ P x) → φ x y = 1 := fun x y e => if_neg fun e' => e e'.1
  -- near every point the points of the part are those of the sheet
  have hopen : ∀ x, ∀ᶠ y in 𝓝 x, h y = 0 → P y → h x = 0 ∧ P x := fun x => by
    by_cases e : h x = 0
    · filter_upwards [hP x e] with y hy h0 hPy using ⟨e, (hy h0).1 hPy⟩
    · filter_upwards [hh.continuousAt.eventually_ne e] with y hy h0
      exact absurd h0 hy
  have hφ : IsLocalCocycle φ := by
    refine ⟨fun x => if_neg fun e => lt_irrefl _ (lt_of_lt_of_eq e.2 e.1.1.symm), fun x => ?_⟩
    by_cases e : h x = 0 ∧ P x
    · filter_upwards [hP x e.1] with y hy
      by_cases e' : h y = 0
      · have hy' : h y = 0 ∧ P y := ⟨e', (hy e').2 e.2⟩
        exact Eventually.of_forall fun w => by simp [φ, e, hy']
      · rcases lt_or_gt_of_ne e' with e'' | e''
        · filter_upwards [hh.continuousAt.eventually (Iio_mem_nhds e'')] with w hw
          rw [hφ1 y w fun d => e' d.1]
          simp [φ, e, e'', show h w < 0 from hw]
        · filter_upwards [hh.continuousAt.eventually (Ioi_mem_nhds e'')] with w hw
          rw [hφ1 y w fun d => e' d.1]
          simp [φ, e, e''.le.not_gt, (show 0 < h w from hw).le.not_gt]
    · filter_upwards [hopen x] with y hy
      refine Eventually.of_forall fun w => ?_
      rw [hφ1 x w e, hφ1 x y e, hφ1 y w fun d => e (hy d.1 d.2), one_mul]
  obtain ⟨O, hO, hOt⟩ := exists_transportValue_eq hφ z
  obtain ⟨V, ⟨hV, hVc⟩, hVO⟩ := (path_connected_basis z).mem_iff.1 hO
  obtain ⟨p, hp, q, hq, hp0, hq0, π, hπ⟩ := hjoin V hV
  obtain ⟨γ, hγ⟩ := hVc.joinedIn p hp q hq
  have h1 : transportValue hφ π = 1 := congrArg IsLocalCocycle.Total.value
    (hφ.monodromy_mk π (fun _ => 1) fun t =>
      Eventually.of_forall fun u => by rw [hφ1 _ _ (hπ t), one_mul])
  have h2 := hOt γ fun t => hVO (hγ t)
  rw [show φ z p = 1 from if_neg fun e => lt_asymm e.2 hp0,
    show φ z q = a from if_pos ⟨⟨hz, hPz⟩, hq0⟩, inv_one, one_mul,
    transportValue_homotopic hφ (SimplyConnectedSpace.paths_homotopic γ π), h1] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

end NormalSurfaces.Haken
