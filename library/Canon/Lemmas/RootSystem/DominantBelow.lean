/-
The dominant weights below a weight, for a Cartan datum of finite type.
-/
import Canon.Lemmas.Tilting.Modular.TiltingCharacter

/-!
# The dominant weights below a weight

For a Cartan datum of finite type write `y ≤ x` for two weights when `x - y` is a sum of simple
roots.

* `QuantumGroup.CartanDatum.IsFiniteType.finite_setOf_isDominant_sub_mem_closure`: only
  finitely many dominant weights lie below a given weight.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- For a datum of finite type, only finitely many dominant weights `y` lie below a weight
`x`, in the sense that `x - y` is a sum of simple roots. -/
theorem IsFiniteType.finite_setOf_isDominant_sub_mem_closure (hC : C.IsFiniteType)
    (x : I → ℤ) :
    {y : I → ℤ | C.IsDominant y ∧
      x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)}.Finite := by
  refine ((hC.finite_setOf_isDominant_sub_toWeight x).image fun β => x - C.toWeight β).subset ?_
  rintro y ⟨hy, hxy⟩
  obtain ⟨β, hβ, hβx⟩ := exists_toWeight_eq_of_mem_closure hxy
  exact ⟨β, ⟨hβ, by rwa [hβx, sub_sub_cancel]⟩, by simp only [hβx, sub_sub_cancel]⟩

end QuantumGroup.CartanDatum
