import Canon.Other.Proofs.Braid.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The permutation of a shifted braid

A braid put among straight strands permutes its own places as before and fixes the others.

## Main results

* `Canon.BraidGroup.toPerm_shift`
* `Canon.BraidGroup.shift_mem_pureBraidGroup`
-/

namespace Canon.BraidGroup

variable {N k m : ℕ}

/-- The places from `k` on, as an embedding. -/
def shiftPlace (k : ℕ) {m N : ℕ} (h : k + m ≤ N) : Fin m ↪ Fin N :=
  ⟨fun i => ⟨k + i, by omega⟩, fun i j e => Fin.ext (by simpa using congrArg Fin.val e)⟩

@[simp]
theorem val_shiftPlace (h : k + m ≤ N) (i : Fin m) : (shiftPlace k h i : ℕ) = k + i := rfl

/-- The permutation of a shifted braid is that of the braid, moved along. -/
theorem toPerm_shift (h : k + m ≤ N) (β : BraidGroup m) :
    toPerm (shift k h β) = (toPerm β).viaEmbedding (shiftPlace k h) := by
  refine DFunLike.congr_fun (?_ : toPerm.comp (shift k h) =
    (Equiv.Perm.viaEmbeddingHom (shiftPlace k h)).comp toPerm) β
  refine hom_ext fun i => Equiv.ext fun x => ?_
  simp only [MonoidHom.comp_apply, shift_σ, toPerm_σ, Equiv.Perm.viaEmbeddingHom_apply]
  by_cases hx : x ∈ Set.range (shiftPlace k h)
  · obtain ⟨y, rfl⟩ := hx
    rw [Equiv.Perm.viaEmbedding_apply, (shiftPlace k h).injective.map_swap]
    rfl
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx,
      Equiv.swap_apply_of_ne_of_ne
        (fun e => hx ⟨left i, (Fin.ext (by simp [left])).trans e.symm⟩)
        (fun e => hx ⟨right i, (Fin.ext (by simp [right]; omega)).trans e.symm⟩)]

theorem shift_mem_pureBraidGroup (h : k + m ≤ N) {β : BraidGroup m} (hβ : β ∈ pureBraidGroup m) :
    shift k h β ∈ pureBraidGroup N := by
  rw [pureBraidGroup, MonoidHom.mem_ker, toPerm_shift, MonoidHom.mem_ker.1 hβ,
    ← Equiv.Perm.viaEmbeddingHom_apply, map_one]

end Canon.BraidGroup
