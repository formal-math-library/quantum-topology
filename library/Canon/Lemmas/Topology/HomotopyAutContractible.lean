import Canon.Lemmas.Topology.HomotopyAutAction
import Mathlib.Topology.Homotopy.Contractible

/-!
# Self-equivalences of a contractible space

On a contractible space every constant map is a homotopy equivalence, and in the monoid of
self-homotopy-equivalences it absorbs every element composed after it
(`ContinuousMap.HomotopyAut.exists_mul_eq_self`).
-/

universe u

namespace ContinuousMap.HomotopyAut

/-- The monoid of self-homotopy-equivalences of a contractible space has an element `z`, a
constant map, with `z * m = z` for every `m`. -/
theorem exists_mul_eq_self (T : Type u) [TopologicalSpace T] [ContractibleSpace T] :
    ∃ z : HomotopyAut T, ∀ m : HomotopyAut T, z * m = z := by
  obtain ⟨p, h⟩ := id_nullhomotopic T
  have h1 : ((ContinuousMap.id T).comp (ContinuousMap.const T p)).Homotopic
      (ContinuousMap.id T) := by
    rw [ContinuousMap.id_comp]
    exact h.symm
  have h2 : ((ContinuousMap.const T p).comp (ContinuousMap.id T)).Homotopic
      (ContinuousMap.id T) := by
    rw [ContinuousMap.comp_id]
    exact h.symm
  exact ⟨⟨ContinuousMap.const T p, ⟨⟨ContinuousMap.const T p, ContinuousMap.id T, h1, h2⟩, rfl⟩⟩,
    fun m => Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩

end ContinuousMap.HomotopyAut
