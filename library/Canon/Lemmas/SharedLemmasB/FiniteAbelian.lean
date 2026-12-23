/-
Finite and locally finite linear abelian categories.
-/
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.Lemmas.TensorCat.FiniteLength

/-!
# Finite linear abelian categories among the locally finite ones

`TensorCat.IsFiniteAbelian` reads finite length through Jordan–Hölder series,
`CategoryTheory.IsLocallyFiniteAbelian` through chain conditions on subobjects. A linear abelian
category is finite in the first sense exactly when it is locally finite in the second, has enough
projectives and has finitely many simple objects up to isomorphism.

## Main results

* `SharedLemmasB.FiniteAbelian.isLocallyFinite_iff`: the two readings of locally finite agree.
* `SharedLemmasB.FiniteAbelian.isFiniteAbelian_iff`: what finite adds to locally finite.
-/

namespace SharedLemmasB.FiniteAbelian

open CategoryTheory TensorCat

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]

/-- A linear abelian category is locally finite for Jordan–Hölder series exactly when it is
locally finite for chain conditions on subobjects. -/
theorem isLocallyFinite_iff : IsLocallyFinite k C ↔ CategoryTheory.IsLocallyFiniteAbelian k C where
  mp h :=
    { finiteDimensional_hom := h.finite_hom
      isFiniteLengthObject := fun X => by
        obtain ⟨h₁, h₂⟩ := (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
          (h.hasFiniteLength X)
        exact ⟨h₁, h₂⟩ }
  mpr h :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := h.finiteDimensional_hom
      hasFiniteLength := fun X =>
        (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).2
          ⟨(h.isFiniteLengthObject X).1, (h.isFiniteLengthObject X).2⟩ }

/-- **Finite among locally finite.** A linear abelian category is finite exactly when it is
locally finite, every object is a quotient of a projective one, and finitely many simple objects
represent all simple objects up to isomorphism. -/
theorem isFiniteAbelian_iff :
    TensorCat.IsFiniteAbelian k C ↔ CategoryTheory.IsLocallyFiniteAbelian k C ∧
      EnoughProjectives C ∧ ∃ (n : ℕ) (S : Fin n → C),
        (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i) where
  mp h := ⟨(isLocallyFinite_iff k C).1 h.toIsLocallyFinite, h.enoughProjectives, h.finite_simples⟩
  mpr h :=
    { toIsLocallyFinite := (isLocallyFinite_iff k C).2 h.1
      enoughProjectives := h.2.1
      finite_simples := h.2.2 }

end SharedLemmasB.FiniteAbelian
