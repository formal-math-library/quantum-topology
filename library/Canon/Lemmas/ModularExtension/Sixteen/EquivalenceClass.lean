import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.ModularExtension.Sixteen.InvariantTransport
import Canon.Lemmas.ModularExtension.Sixteen.StandardClass

/-!
# Classes of modular extensions of super vector spaces and equivalence of extensions

The class of a modular extension in `TensorCat.Mext` is taken up to unitary equivalences of
extensions, while `TensorCat.IsEquivalentExtension` asks for no unitarity.  For the modular
extensions of the category `sVec` of super vector spaces the two agree
(`TensorCat.ModularExtension.isEquivalentExtension_iff_mk_eq`): equivalent extensions have the
same braiding invariant (`TensorCat.Sixteen.IsInvariant.of_isEquivalentExtension`), hence the
same type (`TensorCat.IsMinimalExtension.hasType`), and two modular extensions of one type have
the same class (`TensorCat.Sixteen.HasType.mk_eq_mk`).
-/

namespace TensorCat

open CategoryTheory

/-- Two modular extensions of `sVec` that are equivalent extensions, by a braided equivalence
that need not be unitary, have the same class in `Mext(sVec)`. -/
theorem ModularExtension.mk_eq_mk_of_isEquivalentExtension_sVec {E₁ E₂ : ModularExtension SVec.1}
    (h : IsEquivalentExtension E₁.ι E₂.ι) : (Quot.mk _ E₁ : Mext SVec.1) = Quot.mk _ E₂ := by
  obtain ⟨ξ, hξ⟩ := E₁.isMinimalExtension.exists_isInvariant
  exact (E₁.isMinimalExtension.hasType hξ).mk_eq_mk
    (E₂.isMinimalExtension.hasType (hξ.of_isEquivalentExtension h))

/-- **For modular extensions of `sVec`, unitarity of the equivalence is no condition**: two
modular extensions of `sVec` are equivalent extensions exactly when they have the same class in
`Mext(sVec)`, that is, when they are related by a chain of unitary equivalences of
extensions. -/
theorem ModularExtension.isEquivalentExtension_iff_mk_eq (E₁ E₂ : ModularExtension SVec.1) :
    IsEquivalentExtension E₁.ι E₂.ι ↔ (Quot.mk _ E₁ : Mext SVec.1) = Quot.mk _ E₂ :=
  ⟨ModularExtension.mk_eq_mk_of_isEquivalentExtension_sVec,
    ModularExtension.isEquivalentExtension_of_mk_eq⟩

end TensorCat
