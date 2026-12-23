import Canon.MainEquivalence.DoubledGroup
import Canon.MainEquivalence.TypeA

/-!
# Levi subgroups with two equal blocks

An adjoint group of type `A` and odd rank has a Levi subgroup with two equal blocks.  It is the dual
group of a doubled group of a simply connected group of type `A`.

## Main definitions

* `MainEquivalence.DoubledGroup.IsBlockLevi`: the two blocks of the dual group of a doubled group.
-/

noncomputable section

open HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ']
  [Module.Finite ℤ Λ'] {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd']
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {P' : Pinning k H' Λ'}
  {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')}

/-- The dual group of a doubled group of type `A` is **the Levi subgroup with two equal blocks** of
an adjoint group with the simple roots `β'`: the zeros of `μ` are all of these but the middle one,
and the first and the last ones are the simple roots `β` of the two factors. -/
structure DoubledGroup.IsBlockLevi (M : DoubledGroup Z P Pd P' Pd') {H₂ : Type u} [CommRing H₂]
    [HopfAlgebra k H₂] (P₂ : Pinning k H₂ (Module.Dual ℤ Λ')) (μ : Module.Dual ℤ Λ' →+ ℤ) {n : ℕ}
    (β : Fin n → Module.Dual ℤ Λ) (β' : Fin (2 * n + 1) → Module.Dual ℤ Λ') : Prop where
  isTypeA : IsTypeA Pd β
  closure_range : AddSubgroup.closure (Set.range β) = ⊤
  isTypeA' : IsTypeA P₂ β'
  closure_range' : AddSubgroup.closure (Set.range β') = ⊤
  apply_eq_zero_iff : ∀ i, μ (β' i) = 0 ↔ (i : ℕ) ≠ n
  apply_first : ∀ (i : Fin n) x, β' ⟨i, by omega⟩ x = β i (M.characters x).1.1
  apply_last : ∀ (i : Fin n) x, β' ⟨n + 1 + i, by omega⟩ x = β i (M.characters x).1.2

end MainEquivalence

end
