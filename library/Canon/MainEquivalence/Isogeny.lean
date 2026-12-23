import Canon.ClassicalLanglands.Pinning

/-!
# Isogenies of pinned groups

An isogeny of pinned groups maps the Borel subgroups and the pinning vectors to each other, and the
tori by an isogeny. It is given by an injective map of finite index between the character lattices.

## Main definitions

* `MainEquivalence.IsIsogeny`: isogenies of pinned groups.
-/

noncomputable section

open HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁]
  [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]

/-- The homomorphism of groups `Spec H₁ → Spec H₂` with pullback of functions `φ` is an isogeny of
pinned groups and induces `f : X₂ → X₁` on the characters of the tori: it maps `T₁` to `T₂`
compatibly with `f`, which is injective of finite index, `B₁` onto `B₂`, and the pinning vector of
each simple root to that of the corresponding one. -/
structure IsIsogeny (P₁ : Pinning k H₁ X₁) (P₂ : Pinning k H₂ X₂) (φ : H₂ →ₐc[k] H₁)
    (f : X₂ →+ X₁) : Prop where
  injective : Function.Injective f
  finite_quotient : Finite (X₁ ⧸ f.range)
  simpleRoots_subset : P₁.simpleRoots ⊆ Set.range f
  torus_apply : ∀ a, P₁.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P₂.torus a)
  mem_borel : ∀ a, φ a ∈ P₁.borel ↔ a ∈ P₂.borel
  rootVector_apply : ∀ α a, PointDerivation.toForm k H₁ (P₁.rootVector (f α)) (φ a) =
    PointDerivation.toForm k H₂ (P₂.rootVector α) a

end MainEquivalence

end
