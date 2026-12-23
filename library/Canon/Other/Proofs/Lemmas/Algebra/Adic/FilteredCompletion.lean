import Canon.Other.Proofs.Lemmas.Algebra.Adic.Sum
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Completions of lattices along a sequence of scalars

For scalars `c k` tending to zero in the adic topology of `t` and an additive subgroup `L` stable
under them, the completion of `L` along `c` consists of the sums `∑ c k • u k` with `u k` in `L`.

## Main definitions

* `Canon.filteredCompletion`: the completion of a subgroup.
-/

namespace Canon

open Finset

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The sums `∑ c k • u k` in the `t`-adic topology with every `u k` in `L`. -/
def filteredCompletion (t : R) (c : ℕ → R) (L : AddSubgroup M) : AddSubgroup M where
  carrier := {x | ∃ u : ℕ → M, (∀ k, u k ∈ L) ∧ HasAdicSum t (fun k ↦ c k • u k) x}
  zero_mem' := ⟨0, fun _ ↦ L.zero_mem, by simpa [Pi.zero_def] using HasAdicSum.zero⟩
  add_mem' := by
    rintro x y ⟨u, hu, hx⟩ ⟨v, hv, hy⟩
    exact ⟨u + v, fun k ↦ L.add_mem (hu k) (hv k),
      by simpa [Pi.add_def, smul_add] using hx.add hy⟩
  neg_mem' := by
    rintro x ⟨u, hu, hx⟩
    refine ⟨-u, fun k ↦ L.neg_mem (hu k), ?_⟩
    simpa [Pi.smul_def, Pi.neg_def, smul_neg] using hx.smul (-1)

variable {t : R} {c : ℕ → R} {L : AddSubgroup M} {x : M}

section Subring

variable {A : Type*} [Ring A] [Algebra R A] (S : Subring A)

end Subring

end Canon
