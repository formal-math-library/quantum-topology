/-
The first return of a permutation to a set.
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Function.Iterate

/-!
# First returns

When edges are removed from a fat graph and their ends identified, the new rotation at a dart is
the first return to the darts that stay of the rotation composed with the reversal of the removed
ones.  This file has the generalities.

* `Surface.FatGraph.IsReturn`: the first return of a point to a set.
* `Surface.FatGraph.IsReturn.unique`: it is unique.
* `Surface.FatGraph.IsReturn.refine`: returns to a smaller set are made of returns to a larger one.
-/

namespace Surface

namespace FatGraph

variable {α : Type*}

/-- `y` is the first point of `keep` among `π x, π² x, …`. -/
def IsReturn (π : α → α) (keep : Set α) (x y : α) : Prop :=
  ∃ n : ℕ, π^[n + 1] x = y ∧ y ∈ keep ∧ ∀ i < n, π^[i + 1] x ∉ keep

variable {π π' : α → α} {keep keep' : Set α} {x y z : α}

/-- The return lies in the set. -/
theorem IsReturn.mem (h : IsReturn π keep x y) : y ∈ keep :=
  h.choose_spec.2.1

/-- The return is unique. -/
theorem IsReturn.unique (h : IsReturn π keep x y) (h' : IsReturn π keep x z) : y = z := by
  obtain ⟨n, hn, hy, hlt⟩ := h
  obtain ⟨m, hm, hz, hlt'⟩ := h'
  rcases lt_trichotomy n m with hnm | hnm | hnm
  · exact absurd (hn ▸ hy) (hlt' n hnm)
  · rw [← hn, ← hm, hnm]
  · exact absurd (hm ▸ hz) (hlt m hnm)

/-- A point returns to its own cycle. -/
theorem IsReturn.sameCycle {σ : Equiv.Perm α} (h : IsReturn σ keep x y) : σ.SameCycle x y := by
  obtain ⟨n, rfl, -⟩ := h
  exact ⟨(n + 1 : ℕ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

/-- The rotation may be changed at the points which are not passed. -/
theorem IsReturn.congr (h : IsReturn π keep x y) (hx : π' x = π x)
    (heq : ∀ z ∉ keep, π' z = π z) : IsReturn π' keep x y := by
  obtain ⟨n, hn, hy, hlt⟩ := h
  have key : ∀ i, i ≤ n → π'^[i + 1] x = π^[i + 1] x := by
    intro i hi
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply' π' (i + 1), Function.iterate_succ_apply' π (i + 1),
        ih (by omega), heq _ (hlt i (by omega))]
  exact ⟨n, (key n le_rfl).trans hn, hy, fun i hi => (key i hi.le).symm ▸ hlt i hi⟩

/-- **Returns to a smaller set are made of returns to a larger one.**  If `π'` is, at the points of
`keep`, the return of `π` to `keep`, then the returns of `π'` and of `π` to a subset agree. -/
theorem IsReturn.refine (hsub : keep' ⊆ keep) (hret : ∀ z ∈ keep, IsReturn π keep z (π' z))
    (hx : x ∈ keep) (h : IsReturn π' keep' x y) : IsReturn π keep' x y := by
  obtain ⟨n, hn, hy, hlt⟩ := h
  induction n generalizing x with
  | zero =>
    obtain ⟨m, hm, -, hlt'⟩ := hret x hx
    exact ⟨m, hm.trans hn, hy, fun i hi hi' => hlt' i hi (hsub hi')⟩
  | succ n ih =>
    obtain ⟨m, hm, hmem, hlt'⟩ := hret x hx
    rw [Function.iterate_succ_apply] at hn
    obtain ⟨k, hk, -, hlt''⟩ := ih hmem hn fun i hi => by
      have := hlt (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    refine ⟨m + 1 + k, ?_, hy, fun i hi hi' => ?_⟩
    · rw [show m + 1 + k + 1 = k + 1 + (m + 1) by omega, Function.iterate_add_apply, hm, hk]
    · rcases lt_trichotomy i m with him | him | him
      · exact hlt' i him (hsub hi')
      · subst him
        rw [hm] at hi'
        exact hlt 0 (by omega) (by simpa using hi')
      · rw [show i + 1 = i - m - 1 + 1 + (m + 1) by omega, Function.iterate_add_apply, hm] at hi'
        exact hlt'' (i - m - 1) (by omega) hi'

end FatGraph

end Surface
