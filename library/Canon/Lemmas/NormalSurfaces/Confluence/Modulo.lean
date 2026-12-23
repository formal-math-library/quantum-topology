/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Confluence modulo a second relation

A relation `Step` on the states that satisfy `Ok` decreases a measure, and a relation `Sim` keeps
it.  Suppose that two steps from one state lead to states linked by steps and similarities below
it, and that two similar states descend either to such states or to final states with the same
label.  Then every state has exactly one label of the final states below it, and steps and
similarities keep that label.

* `NormalSurfaces.Confluence.exists_invariant`: the invariant.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Confluence

open Relation

variable {X C : Type*} (Ok : X → Prop) (μ : X → ℕ) (Step Sim : X → X → Prop) (label : X → C)

/-- Two states are linked by steps and similarities among states of measure below `w`. -/
def Linked (w : ℕ) : X → X → Prop :=
  EqvGen fun x y => Ok x ∧ Ok y ∧ μ x < w ∧ μ y < w ∧ (Step x y ∨ Sim x y)

/-- A final state is one without steps. -/
def IsFinal (x : X) : Prop :=
  ∀ y, ¬ Step x y

/-- Some descent from the state ends in a final state with the label `c`. -/
def EndsWith (x : X) (c : C) : Prop :=
  ∃ y, ReflTransGen Step x y ∧ IsFinal Step y ∧ label y = c

variable {Ok μ Step Sim label}

/-- Every state has a final state below it. -/
theorem exists_endsWith (hlt : ∀ x y, Ok x → Step x y → μ y < μ x)
    (hok : ∀ x y, Ok x → Step x y → Ok y) {x : X} (hx : Ok x) :
    ∃ c, EndsWith Step label x c := by
  induction hw : μ x using Nat.strong_induction_on generalizing x with
  | _ w ih =>
    by_cases h : IsFinal Step x
    · exact ⟨_, x, ReflTransGen.refl, h, rfl⟩
    · simp only [IsFinal, not_forall, not_not] at h
      obtain ⟨y, hy⟩ := h
      obtain ⟨c, z, hz⟩ := ih _ (hw ▸ hlt x y hx hy) (hok x y hx hy) rfl
      exact ⟨c, z, ReflTransGen.head hy hz.1, hz.2⟩

/-- The label of the final states below a state is unique, and steps and similarities keep it. -/
theorem exists_invariant (hlt : ∀ x y, Ok x → Step x y → μ y < μ x)
    (hok : ∀ x y, Ok x → Step x y → Ok y)
    (hsim : ∀ x y, Ok x → Ok y → Sim x y → μ x = μ y)
    (hfork : ∀ x a b, Ok x → Step x a → Step x b → Linked Ok μ Step Sim (μ x) a b)
    (hpair : ∀ x y, Ok x → Ok y → Sim x y → ∃ a b, ReflTransGen Step x a ∧ ReflTransGen Step y b ∧
      ((μ a < μ x ∧ μ b < μ x ∧ Linked Ok μ Step Sim (μ x) a b) ∨
        (IsFinal Step a ∧ IsFinal Step b ∧ label a = label b))) :
    ∃ ν : X → C, (∀ x y, Ok x → Step x y → ν x = ν y) ∧
      (∀ x y, Ok x → Ok y → Sim x y → ν x = ν y) ∧
      ∀ x, Ok x → IsFinal Step x → ν x = label x := by
  classical
  have hok' : ∀ {x y}, Ok x → ReflTransGen Step x y → Ok y := by
    intro x y hx h
    induction h with
    | refl => exact hx
    | tail _ h ih => exact hok _ _ ih h
  let ν : X → C := fun x => if h : ∃ c, EndsWith Step label x c then h.choose else label x
  -- all final states below states of measure at most `w` carry the chosen label, and so do
  -- similar states
  have main : ∀ w, (∀ x, Ok x → μ x = w → ∀ c, EndsWith Step label x c → ν x = c) ∧
      (∀ x y, Ok x → Ok y → μ x = w → Sim x y → ν x = ν y) := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      have step : ∀ x y, Ok x → μ x < w → Step x y → ν x = ν y := by
        intro x y hx hw hxy
        obtain ⟨c, z, hz⟩ := exists_endsWith (label := label) hlt hok (hok x y hx hxy)
        rw [(ih _ hw).1 x hx rfl c ⟨z, ReflTransGen.head hxy hz.1, hz.2⟩,
          (ih _ (lt_trans (hlt x y hx hxy) hw)).1 y (hok x y hx hxy) rfl c ⟨z, hz⟩]
      have link : ∀ a b, Linked Ok μ Step Sim w a b → ν a = ν b := by
        intro a b h
        induction h with
        | rel a b h =>
          obtain ⟨ha, hb, haw, -, h | h⟩ := h
          · exact step a b ha haw h
          · exact (ih _ haw).2 a b ha hb rfl h
        | refl => rfl
        | symm _ _ _ ih' => exact ih'.symm
        | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
      have uniq : ∀ x, Ok x → μ x = w → ∀ c c', EndsWith Step label x c →
          EndsWith Step label x c' → c = c' := by
        intro x hx hw c c' hc hc'
        obtain ⟨z, hz, hzf, rfl⟩ := hc
        obtain ⟨z', hz', hzf', rfl⟩ := hc'
        rcases hz.cases_head with rfl | ⟨a, ha, haz⟩
        · rcases hz'.cases_head with rfl | ⟨b, hb, -⟩
          · rfl
          · exact absurd hb (hzf b)
        rcases hz'.cases_head with rfl | ⟨b, hb, hbz⟩
        · exact absurd ha (hzf' a)
        rw [← (ih _ (hw ▸ hlt x a hx ha)).1 a (hok x a hx ha) rfl _ ⟨z, haz, hzf, rfl⟩,
          ← (ih _ (hw ▸ hlt x b hx hb)).1 b (hok x b hx hb) rfl _ ⟨z', hbz, hzf', rfl⟩]
        exact link a b (hw ▸ hfork x a b hx ha hb)
      have hν : ∀ x, Ok x → μ x = w → ∀ c, EndsWith Step label x c → ν x = c := by
        intro x hx hw c hc
        have he : ∃ c, EndsWith Step label x c := ⟨c, hc⟩
        simp only [ν, dif_pos he]
        exact uniq x hx hw _ _ he.choose_spec hc
      refine ⟨hν, fun x y hx hy hw hxy => ?_⟩
      obtain ⟨a, b, ha, hb, h⟩ := hpair x y hx hy hxy
      obtain ⟨c, hc⟩ := exists_endsWith (label := label) hlt hok (hok' hx ha)
      obtain ⟨d, hd⟩ := exists_endsWith (label := label) hlt hok (hok' hy hb)
      rw [hν x hx hw c (by obtain ⟨z, hz⟩ := hc; exact ⟨z, ha.trans hz.1, hz.2⟩),
        hν y hy (hsim x y hx hy hxy ▸ hw) d
          (by obtain ⟨z, hz⟩ := hd; exact ⟨z, hb.trans hz.1, hz.2⟩)]
      rcases h with ⟨hax, hby, hab⟩ | ⟨hfa, hfb, hl⟩
      · rw [← (ih _ (hw ▸ hax)).1 a (hok' hx ha) rfl c hc,
          ← (ih _ (hw ▸ hby)).1 b (hok' hy hb) rfl d hd]
        exact link a b (hw ▸ hab)
      · obtain ⟨z, hz, -, rfl⟩ := hc
        obtain ⟨z', hz', -, rfl⟩ := hd
        rcases hz.cases_head with rfl | ⟨e, he, -⟩
        · rcases hz'.cases_head with rfl | ⟨e, he, -⟩
          · exact hl
          · exact absurd he (hfb e)
        · exact absurd he (hfa e)
  refine ⟨ν, fun x y hx hxy => ?_, fun x y hx hy hxy => (main _).2 x y hx hy rfl hxy,
    fun x hx hf => (main _).1 x hx rfl _ ⟨x, ReflTransGen.refl, hf, rfl⟩⟩
  obtain ⟨c, z, hz⟩ := exists_endsWith (label := label) hlt hok (hok x y hx hxy)
  rw [(main _).1 x hx rfl c ⟨z, ReflTransGen.head hxy hz.1, hz.2⟩,
    (main _).1 y (hok x y hx hxy) rfl c ⟨z, hz⟩]

end NormalSurfaces.Confluence
