import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Homomorphisms of affine groups

The homomorphisms of affine groups over a field are the maps of bialgebras of functions.

## Main results

* `StatementNotions.exists_bialgHom`
* `StatementNotions.exists_bialgEquiv`: isomorphisms.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace StatementNotions

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] (p : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k)) ⟶
    (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))) [hp : IsMonHom p]

/-- A homomorphism of affine groups comes from a map of bialgebras. -/
theorem exists_bialgHom : ∃ π : A →ₐc[k] B, algHomEquivSpec (π : A →ₐ[k] B) = p := by
  let q : (bialgSpec (CommRingCat.of k)).obj (.op (.of k B)) ⟶
    (bialgSpec (CommRingCat.of k)).obj (.op (.of k A)) := @Mon.Hom.mk _ _ _ _ _ p hp
  exact ⟨(bialgSpec.fullyFaithful.preimage q).unop.hom,
    congrArg Mon.Hom.hom (bialgSpec.fullyFaithful.map_preimage q)⟩

/-- An isomorphism of affine groups comes from one of bialgebras. -/
theorem exists_bialgEquiv [IsIso p] :
    ∃ π : A ≃ₐc[k] B, algHomEquivSpec ((π : A →ₐc[k] B) : A →ₐ[k] B) = p := by
  obtain ⟨π, rfl⟩ := exists_bialgHom p
  have h : IsIso (Spec.map (CommRingCat.ofHom (π : A →ₐ[k] B).toRingHom)) :=
    inferInstanceAs (IsIso ((Over.forget _).map (algHomEquivSpec (π : A →ₐ[k] B))))
  exact ⟨BialgEquiv.ofBijective π (isIso_SpecMap_iff.1 h), rfl⟩

end StatementNotions
