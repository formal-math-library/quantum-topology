/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.LoopPath
import Canon.Lemmas.Topology.CircleFamily
import Mathlib.Topology.Covering.AddCircle

/-!
# Parametrisations of a simple closed curve

Two parametrisations of period one of a simple closed curve differ by a change of parameter of
degree one or minus one.

## Main results

* `Canon.MarkedSurface.exists_reparam_of_periodic`: the change of parameter.
-/

noncomputable section

open Set Function
open scoped Real

namespace Canon.MarkedSurface

/-- A parametrisation of a simple closed curve is another one after a change of parameter of
degree one or minus one. -/
lemma exists_reparam_of_periodic {X : Type*} [TopologicalSpace X] [T2Space X] {c g : ℝ → X}
    (hc : Continuous c) (hcp : Periodic c 1) (hci : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k)
    (hg : Continuous g) (hgp : Periodic g 1) (hgi : ∀ s t, g s = g t → ∃ k : ℤ, t = s + k)
    (hr : range g ⊆ range c) :
    ∃ (φ : ℝ → ℝ) (d : ℝ), Continuous φ ∧ (d = 1 ∨ d = -1) ∧ (∀ t, φ (t + 1) = φ t + d) ∧
      ∀ t, c (φ t) = g t := by
  have hcont : Continuous hcp.lift := continuous_quot_lift _ hc
  have hinj : Injective hcp.lift := by
    intro x y h
    induction x using QuotientAddGroup.induction_on with
    | H s =>
      induction y using QuotientAddGroup.induction_on with
      | H t =>
        obtain ⟨k, hk⟩ := hci s t h
        refine (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).2 ?_
        exact ⟨k, show k • (1 : ℝ) = -s + t by rw [zsmul_one, hk]; ring⟩
  have hemb := (hcont.isClosedEmbedding hinj).isEmbedding
  have hmem : ∀ t, g t ∈ range hcp.lift := fun t => by
    obtain ⟨s, hs⟩ := hr (mem_range_self t)
    exact ⟨s, hs⟩
  let G : ℝ → AddCircle (1 : ℝ) := fun t => hemb.toHomeomorph.symm ⟨g t, hmem t⟩
  have hG : Continuous G := hemb.toHomeomorph.symm.continuous.comp (hg.subtype_mk _)
  have hcG : ∀ t, hcp.lift (G t) = g t := fun t =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨g t, hmem t⟩)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (G 0)
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨G, hG⟩ 0 a ha
  have hval : ∀ t, c (φ t) = g t := fun t => by
    rw [← hcG, show G t = (φ t : AddCircle (1 : ℝ)) from (congrFun hφ t).symm]
    rfl
  -- the lift moves by one whole period up or down
  have hint : ∀ t, ∃ k : ℤ, φ (t + 1) - φ t = k := fun t => by
    obtain ⟨k, hk⟩ := hci (φ t) (φ (t + 1)) (by rw [hval, hval, hgp t])
    exact ⟨k, by rw [hk]; ring⟩
  choose k hk using hint
  have hdisc : IsDiscrete (range (Int.cast : ℤ → ℝ)) :=
    ⟨(Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.discreteTopology)⟩
  have hconst : ∀ t, φ (t + 1) - φ t = φ (0 + 1) - φ 0 := fun t =>
    isPreconnected_univ.constant_of_mapsTo (T := range (Int.cast : ℤ → ℝ)) hdisc
      (f := fun t => φ (t + 1) - φ t)
      (by fun_prop) (fun t _ => ⟨k t, (hk t).symm⟩) (mem_univ t) (mem_univ 0)
  have hstep : ∀ t, φ (t + 1) = φ t + k 0 := fun t => by linarith [hconst t, hk 0]
  have hd : k 0 = 1 ∨ k 0 = -1 := by
    refine Circle.eq_one_or_neg_one_of_injective (F := fun x => 2 * π * φ (x / (2 * π)))
      (by fun_prop) (fun x => ?_) fun x y h => ?_
    · simp only [add_div, div_self Real.two_pi_pos.ne', hstep]
      ring
    · obtain ⟨n, hn⟩ := _root_.MarkedSurface.circleExp_eq_iff.1 h
      obtain ⟨m, hm⟩ := hgi (x / (2 * π)) (y / (2 * π)) (by
        rw [← hval, ← hval, hn]
        simpa using (hcp.int_mul n (φ (y / (2 * π)))))
      refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
      have := congrArg (· * (2 * π)) hm
      simp only [add_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
      push_cast
      linarith
  exact ⟨φ, k 0, φ.continuous, hd.imp (by intro h; simp [h]) (by intro h; simp [h]), hstep, hval⟩

end Canon.MarkedSurface

end
