import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.ZMod.Defs

/-!
# Cycles in the support of a circulation

Edges with a head and a tail and integers on them whose balance at every vertex is zero: unless
all are zero, their support holds a simple cycle, walked along the signs of the integers.

## Main results

* `Canon.Sutured.exists_simple_cycle`
-/

open Finset

namespace Canon.Sutured

variable {E V : Type*} [Fintype E] [DecidableEq V]

/-- The vertex at which an edge with the integer `n` is left. -/
def leaveAt (head tail : E → V) (c : E → ℤ) (e : E) : V := if 0 < c e then tail e else head e

/-- The vertex at which an edge with the integer `n` is reached. -/
def reachAt (head tail : E → V) (c : E → ℤ) (e : E) : V := if 0 < c e then head e else tail e

/-- At a vertex reached by an edge of non-zero integer such an edge is left. -/
theorem exists_leaveAt_eq {head tail : E → V} {c : E → ℤ}
    (hbal : ∀ v, ∑ e with head e = v, c e = ∑ e with tail e = v, c e) {e : E} (he : c e ≠ 0) :
    ∃ f, c f ≠ 0 ∧ leaveAt head tail c f = reachAt head tail c e := by
  set v := reachAt head tail c e with hv
  by_contra hno
  push Not at hno
  have htail : ∀ f, tail f = v → c f ≤ 0 := fun f hf => not_lt.1 fun hpos =>
    hno f hpos.ne' (by simp [leaveAt, hpos, hf])
  have hhead : ∀ f, head f = v → 0 ≤ c f := fun f hf => not_lt.1 fun hneg =>
    hno f hneg.ne (by simp [leaveAt, hneg.le.not_gt, hf])
  have h₁ : ∑ f with head f = v, c f = 0 ∧ ∑ f with tail f = v, c f = 0 := by
    have h := hbal v
    have := sum_nonneg fun f (hf : f ∈ ({f | head f = v} : Finset E)) =>
      hhead f (mem_filter.1 hf).2
    have := sum_nonpos fun f (hf : f ∈ ({f | tail f = v} : Finset E)) =>
      htail f (mem_filter.1 hf).2
    constructor <;> omega
  by_cases hpos : 0 < c e
  · have := (sum_eq_zero_iff_of_nonneg fun f (hf : f ∈ ({f | head f = v} : Finset E)) =>
      hhead f (mem_filter.1 hf).2).1 h₁.1 e (by simp [hv, reachAt, hpos])
    exact he this
  · have := (sum_eq_zero_iff_of_nonpos fun f (hf : f ∈ ({f | tail f = v} : Finset E)) =>
      htail f (mem_filter.1 hf).2).1 h₁.2 e (by simp [hv, reachAt, hpos])
    exact he this

/-- A circulation that is not zero holds a simple cycle: edges in its support, no two leaving from
one vertex, each left where the one before it is reached. -/
theorem exists_simple_cycle [Finite V] {head tail : E → V} {c : E → ℤ}
    (hbal : ∀ v, ∑ e with head e = v, c e = ∑ e with tail e = v, c e) (hc : c ≠ 0) :
    ∃ (n : ℕ) (e : Fin (n + 1) → E), (∀ i, c (e i) ≠ 0) ∧
      Function.Injective (fun i => leaveAt head tail c (e i)) ∧
      ∀ i, leaveAt head tail c (e (i + 1)) = reachAt head tail c (e i) := by
  classical
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.1 hc
  choose next hnext hleave using fun f : {f : E // c f ≠ 0} => exists_leaveAt_eq hbal f.2
  let step : {f : E // c f ≠ 0} → {f : E // c f ≠ 0} := fun f => ⟨next f, hnext f⟩
  let w : ℕ → {f : E // c f ≠ 0} := fun k => step^[k] ⟨e₀, he₀⟩
  let v : ℕ → V := fun k => leaveAt head tail c (w k)
  have hrep : ∃ n, ∃ i, v i = v (i + n + 1) := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j - i - 1, i, by rw [show i + (j - i - 1) + 1 = j by omega, heq]⟩
    · exact ⟨i - j - 1, j, by rw [show j + (i - j - 1) + 1 = i by omega, heq]⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hrep
  refine ⟨Nat.find hrep, fun j => w (i + j), fun j => (w (i + j)).2, fun a b hab => ?_,
    fun j => ?_⟩
  · have key : ∀ a b : Fin (Nat.find hrep + 1), a.val < b.val → v (i + a) ≠ v (i + b) := by
      intro a b hlt heq
      refine Nat.find_min hrep (m := b.val - a.val - 1) (by omega) ⟨i + a.val, ?_⟩
      rw [show i + a.val + (b.val - a.val - 1) + 1 = i + b.val by omega]
      exact heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    exacts [key a b h hab, key b a h hab.symm]
  · have hsucc : v (i + j.val + 1) = reachAt head tail c (w (i + j.val)) := by
      change leaveAt head tail c (step^[i + j.val + 1] _).1 = _
      rw [Function.iterate_succ_apply']
      exact hleave _
    by_cases hj : j.val = Nat.find hrep
    · have hlast : j + 1 = 0 := by
        ext
        simp [Fin.val_add, hj]
      rw [← hsucc, show i + j.val + 1 = i + Nat.find hrep + 1 by omega, ← hi, hlast]
      simp [v]
    · have hval : (j + 1).val = j.val + 1 := Fin.val_add_one_of_lt (Fin.lt_def.2 (by
        simp only [Fin.val_last]; omega))
      rw [← hsucc]
      exact congrArg (fun m => v (i + m)) hval

end Canon.Sutured
