import Mathlib.GroupTheory.Perm.List

/-!
# Cyclic permutations of lists under injective maps
-/

namespace List

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- An injective map carries the cyclic successor in a list to that in its image. -/
lemma formPerm_map_apply_o {f : α → β} (hf : Function.Injective f) {l : List α}
    (hl : l.Nodup) {x : α} (hx : x ∈ l) : (l.map f).formPerm (f x) = f (l.formPerm x) := by
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx
  have := formPerm_apply_getElem (l.map f) (hl.map hf) i (by simpa using hi)
  simpa [formPerm_apply_getElem l hl i hi] using this

end List
