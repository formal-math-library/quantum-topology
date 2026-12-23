/-
Circles made of intervals.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.UnitInterval

/-!
# Circles made of intervals

Finitely many intervals are glued end to end, in the order of a permutation of them. The result is
a circle exactly when the permutation has a single cycle.

## Main results

* `Topology.EndToEnd.nonempty_homeomorph_circle_iff`: this criterion.
-/

open Equiv unitInterval

namespace Topology

variable {J : Type*}

/-- The end of every interval is the start of the next one. -/
def EndToEnd (τ : Perm J) (a b : J × I) : Prop :=
  a.2 = 1 ∧ b = (τ a.1, 0)

namespace EndToEnd

variable [TopologicalSpace J] [DiscreteTopology J] {τ : Perm J}

/-- Intervals that make a connected space lie on one cycle. -/
theorem sameCycle [PreconnectedSpace (Quot (EndToEnd τ))] (i j : J) : τ.SameCycle i j := by
  classical
  have hc : Continuous fun a : J × I => decide (τ.SameCycle i a.1) :=
    (continuous_of_discreteTopology (f := fun a => decide (τ.SameCycle i a))).comp continuous_fst
  have h := PreconnectedSpace.constant ‹_› (continuous_quot_lift (r := EndToEnd τ) (by
    rintro a _ ⟨-, rfl⟩
    simp) hc) (x := Quot.mk _ (i, 0)) (y := Quot.mk _ (j, 0))
  exact (decide_eq_decide.1 h).1 (Perm.SameCycle.refl τ i)

/-- Finitely many intervals that lie on one cycle make a circle. -/
theorem nonempty_homeomorph_circle [Finite J] [Nonempty J] (hτ : ∀ i j, τ.SameCycle i j) :
    Nonempty (Quot (EndToEnd τ) ≃ₜ Circle) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hN : (orderOf τ : ℝ) ≠ 0 := by exact_mod_cast (orderOf_pos τ).ne'
  choose c hc using hτ j₀
  -- the number of steps from the first interval to a given one is known up to full turns
  have hstep : ∀ {a b : ℤ}, (τ ^ a) j₀ = (τ ^ b) j₀ ↔ ∃ m : ℤ, a = b + m * orderOf τ := by
    intro a b
    have h1 : (τ ^ a) j₀ = (τ ^ b) j₀ ↔ τ ^ a = τ ^ b := by
      refine ⟨fun h => Equiv.ext fun j => ?_, fun h => by rw [h]⟩
      rw [← hc j, ← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm a,
        add_comm b, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, h]
    rw [h1, zpow_eq_zpow_iff_modEq, Int.modEq_comm, Int.modEq_iff_dvd]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, by linarith⟩
  let H : J × I → Circle := fun a => Circle.exp (2 * Real.pi * ((c a.1 + a.2) / orderOf τ))
  have hH : ∀ a b : J × I, H a = H b ↔
      ∃ m : ℤ, (c a.1 + a.2 : ℝ) = c b.1 + b.2 + m * orderOf τ := fun a b => by
    rw [Circle.exp_eq_exp]
    refine exists_congr fun m => ?_
    have hpi := Real.pi_ne_zero
    constructor <;> intro h
    · field_simp at h
      linarith
    · field_simp
      linarith
  have hcont : Continuous H := by
    refine Circle.exp.continuous.comp (continuous_const.mul (Continuous.div_const ?_ _))
    exact ((continuous_of_discreteTopology (f := fun j => (c j : ℝ))).comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  have hcomp : ∀ a b, EndToEnd τ a b → H a = H b := by
    rintro ⟨j, s⟩ _ ⟨rfl, rfl⟩
    obtain ⟨m, hm⟩ := (hstep (a := c j + 1) (b := c (τ j))).1 (by
      rw [hc, add_comm, zpow_add, Perm.mul_apply, hc, zpow_one])
    refine (hH _ _).2 ⟨m, ?_⟩
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
    exact_mod_cast (by linarith : c j + 1 = c (τ j) + 0 + m * orderOf τ)
  have hinj : ∀ a b, H a = H b → (Quot.mk (EndToEnd τ) a : Quot (EndToEnd τ)) = Quot.mk _ b := by
    rintro ⟨i, s⟩ ⟨j, r⟩ h
    obtain ⟨m, hm⟩ := (hH _ _).1 h
    simp only at hm
    -- the two parameters differ by an integer
    set d : ℤ := c j + m * orderOf τ - c i with hd
    have hsr : (s : ℝ) - r = d := by
      rw [hd]
      push_cast
      linarith
    have hle : d ≤ 1 := by exact_mod_cast (by linarith [s.2.2, r.2.1] : (d : ℝ) ≤ 1)
    have hge : -1 ≤ d := by exact_mod_cast (by linarith [s.2.1, r.2.2] : (-1 : ℝ) ≤ d)
    have hnext : ∀ i, (τ ^ (c i + 1)) j₀ = τ i := fun i => by
      rw [add_comm, zpow_add, Perm.mul_apply, hc, zpow_one]
    obtain h1 | h1 | h1 : d = -1 ∨ d = 0 ∨ d = 1 := by omega
    all_goals
      rw [h1] at hsr
      push_cast at hsr
    · obtain rfl : r = 1 := le_antisymm r.2.2 (show (1 : ℝ) ≤ r by linarith [s.2.1])
      obtain rfl : s = 0 := Subtype.ext (by simpa using hsr)
      obtain rfl : i = τ j := by
        rw [← hc i, ← hnext j]
        exact hstep.2 ⟨m, by linarith⟩
      exact (Quot.sound ⟨rfl, rfl⟩).symm
    · obtain rfl : s = r := Subtype.ext (by linarith)
      obtain rfl : i = j := by
        rw [← hc i, ← hc j]
        exact hstep.2 ⟨m, by linarith⟩
      rfl
    · obtain rfl : s = 1 := le_antisymm s.2.2 (show (1 : ℝ) ≤ s by linarith [r.2.1])
      obtain rfl : r = 0 := Subtype.ext (by simpa using hsr)
      obtain rfl : τ i = j := by
        rw [← hc j, ← hnext i]
        exact hstep.2 ⟨m, by linarith⟩
      exact Quot.sound ⟨rfl, rfl⟩
  have hsurj : H.Surjective := fun z => by
    set y : ℝ := Complex.arg z / (2 * Real.pi) * orderOf τ with hy
    obtain ⟨m, hm⟩ := hstep.1 (hc ((τ ^ ⌊y⌋) j₀))
    refine ⟨((τ ^ ⌊y⌋) j₀, ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩), ?_⟩
    rw [← Circle.exp_arg z, Circle.exp_eq_exp]
    refine ⟨m, ?_⟩
    simp only [hm]
    push_cast
    have h1 := Int.floor_add_fract y
    have hpi := Real.pi_ne_zero
    field_simp at hy ⊢
    linear_combination 2 * Real.pi * h1 + hy
  let e : Quot (EndToEnd τ) ≃ Circle := Equiv.ofBijective (Quot.lift H hcomp)
    ⟨by rintro ⟨a⟩ ⟨b⟩ h; exact hinj a b h, fun z => (hsurj z).imp' (Quot.mk _) fun _ h => h⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_quot_lift _ hcont)⟩

/-- **Circles made of intervals.** Finitely many intervals glued end to end make a circle exactly
when they lie on one cycle. -/
theorem nonempty_homeomorph_circle_iff [Finite J] [Nonempty J] :
    Nonempty (Quot (EndToEnd τ) ≃ₜ Circle) ↔ ∀ i j, τ.SameCycle i j := by
  refine ⟨fun ⟨e⟩ => ?_, nonempty_homeomorph_circle⟩
  have := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  exact sameCycle

end EndToEnd

end Topology
