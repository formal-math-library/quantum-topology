import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup
import Canon.Lemmas.MainEquivalence.Torus.Pinning

/-!
# The dual of a torus

A torus has no roots, so the torus with the dual lattice of characters is dual to it.

## Main results

* `MainEquivalence.isDual_of_injective`: tori with dual characters are dual.
* `MainEquivalence.exists_isDual_torus`: the dual of a torus exists.
-/

noncomputable section

open HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Z : Type u} [AddCommGroup Z]
  [Module.Free ℤ Z] [Module.Finite ℤ Z]

/-- Every root datum without roots is that of a torus. -/
theorem hasBasedRootDatum_of_isEmpty {T : Pinning k (AddMonoidAlgebra k Z) Z}
    (hT : Function.Injective T.torus) {ι Y : Type u} [IsEmpty ι] [AddCommGroup Y]
    (R : RootDatum ι Z Y) (b : R.Base) : T.HasBasedRootDatum R b where
  range_root := by rw [BorelTorus.roots_eq_empty_of_injective hT, Set.range_eq_empty]
  isCoroot := isEmptyElim
  image_support := by
    rw [Set.eq_empty_of_isEmpty (b.support : Set ι), Set.image_empty, eq_comm,
      Set.eq_empty_iff_forall_notMem]
    exact fun x hx ↦ (BorelTorus.roots_eq_empty_of_injective hT).le
      (T.positiveRoots_subset (T.simpleRoots_subset hx))

/-- **Tori with dual characters are dual.** -/
theorem isDual_of_injective {T : Pinning k (AddMonoidAlgebra k Z) Z}
    {Td : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ Z)}
    (hT : Function.Injective T.torus) (hTd : Function.Injective Td.torus) : T.IsDual Td :=
  ⟨_, inferInstance, torusDatum Z, torusBase Z, fun _ _ ↦ rfl,
    hasBasedRootDatum_of_isEmpty hT _ _, hasBasedRootDatum_of_isEmpty hTd _ _⟩

/-- **The dual of a torus is a torus.** -/
theorem exists_isDual_torus {T : Pinning k (AddMonoidAlgebra k Z) Z}
    (hT : Function.Injective T.torus) :
    ∃ Td : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ Z),
      T.IsDual Td ∧ Function.Injective Td.torus := by
  obtain ⟨Td, h, -⟩ := exists_torusPinning (Module.Dual ℤ Z) k
  have hTd : Function.Injective Td.torus := h ▸ Function.injective_id
  exact ⟨Td, isDual_of_injective hT hTd, hTd⟩

end MainEquivalence

end
