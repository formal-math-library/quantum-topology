/-
Degrees that occur again and again.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# A limit of degrees

The generators of embedded contact homology have an action, and only finitely many have a bounded
action. The degrees of their counterparts depend on the perturbation, but the number of generators
of one action and one degree does not. So for a sequence of perturbations the degrees of any
finitely many generators take some values again and again.

## Main results

* `MonopoleFloer.LevelComplex.exists_forall_frequently_eq`
-/

open Filter

namespace MonopoleFloer.LevelComplex

variable {G Z : Type*} {A : G → ℝ} {d : ℕ → G → Z}

/-- **A limit of degrees**: if for large `j` equally many generators of one action have a given
degree, the degrees of any finitely many generators take some values again and again. -/
theorem exists_forall_frequently_eq (hA : ∀ b, {m | A m ≤ b}.Finite)
    (hd : ∀ b, ∃ j₀, ∀ j ≥ j₀, ∀ j' ≥ j₀, ∀ k : Z,
      {m | A m = b ∧ d j m = k}.ncard = {m | A m = b ∧ d j' m = k}.ncard) :
    ∃ d₀ : G → Z, ∀ b, ∃ᶠ j in atTop, ∀ m, A m ≤ b → d j m = d₀ m := by
  have hfin (b : ℝ) (P : G → Prop) : {m | A m = b ∧ P m}.Finite :=
    (hA b).subset fun m hm => hm.1.le
  have h (m : G) : ∃ k, ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), d j m = k := by
    obtain ⟨j₀, h₀⟩ := hd (A m)
    have hT : {m' | A m' = A m}.Finite := (hA (A m)).subset fun m' hm' => le_of_eq hm'
    have h₁ : (⋃ m' ∈ {m' | A m' = A m}, {j | d j m = d j₀ m'}) ∈ hyperfilter ℕ := by
      refine Nat.hyperfilter_le_atTop (mem_of_superset (Ici_mem_atTop j₀) fun j hj => ?_)
      have h₂ : m ∈ {m' | A m' = A m ∧ d j m' = d j m} := ⟨rfl, rfl⟩
      have h₃ := (Set.ncard_pos (hfin _ _)).2 ⟨m, h₂⟩
      rw [h₀ j hj j₀ le_rfl, Set.ncard_pos (hfin _ _)] at h₃
      obtain ⟨m', hm', h₄⟩ := h₃
      exact Set.mem_biUnion hm' h₄.symm
    obtain ⟨m', -, hm'⟩ := (Ultrafilter.finite_biUnion_mem_iff hT).1 h₁
    exact ⟨_, hm'⟩
  choose d₀ hd₀ using h
  exact ⟨d₀, fun b => (((eventually_all_finite (hA b)).2 fun m _ => hd₀ m).frequently).filter_mono
    Nat.hyperfilter_le_atTop⟩

end MonopoleFloer.LevelComplex
