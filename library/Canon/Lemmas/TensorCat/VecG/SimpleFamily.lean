import Canon.Lemmas.TensorCat.SimpleFamily
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# The one-dimensional objects of `Vec_G^(ω,c)` as a family of simple objects

* `TensorCat.VecG.existsUnique_iso_single_of_simple`: every simple object of `Vec_G^ω` is
  isomorphic to the one-dimensional object of exactly one degree.
* `TensorCat.VecG.exists_mulEquiv_of_simple_family`: a multiplicative family of simple
  objects of `Vec_G^(ω,c)` indexed by a group, representing every class of simple objects
  once, is the family of one-dimensional objects up to an isomorphism `φ` of the groups; the
  self-braiding and the twist of its member of index `g` are the scalar `c (φ g) (φ g)`.
-/

universe u v x

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

section Simple

variable {k : Type u} [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- Every simple object of `Vec_G^ω` is isomorphic to the one-dimensional object of exactly
one degree. -/
theorem existsUnique_iso_single_of_simple (S : VecG k ω) (hS : Simple S) :
    ∃! g, Nonempty (S ≅ single k ω g) := by
  obtain ⟨i, hi⟩ := exists_iso_single_of_simple S
  refine ⟨S.deg i, ⟨(asIso (incl S i)).symm⟩, ?_⟩
  rintro g ⟨e⟩
  exact (single_iso_iff.1 ⟨asIso (incl S i) ≪≫ e⟩).symm

end Simple

section Braided

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- A multiplicative family of simple objects of `Vec_G^(ω,c)` indexed by a group, which
represents every class of simple objects once, is the family of one-dimensional objects up to
an isomorphism `φ` of the groups; the self-braiding and the twist of its member of index `g`
are the scalar `c (φ g) (φ g)`. -/
theorem exists_mulEquiv_of_simple_family {G' : Type x} [Group G']
    {X : G' → VecG k (toCocycle ζ)} (hs : ∀ g, Simple (X g))
    (hu : ∀ S : VecG k (toCocycle ζ), Simple S → ∃! g, Nonempty (S ≅ X g))
    (hm : ∀ g h, Nonempty (X g ⊗ X h ≅ X (g * h))) :
    ∃ φ : G' ≃* G, ∀ g, Nonempty (X g ≅ single k (toCocycle ζ) (φ g)) ∧
      (β_ (X g) (X g)).hom = (ζ.1.2 (φ g) (φ g) : k) • 𝟙 (X g ⊗ X g) ∧
      (twist ζ).hom.app (X g) = (ζ.1.2 (φ g) (φ g) : k) • 𝟙 (X g) := by
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_simple_families
    (X := fun g => single k (toCocycle ζ) g) (X' := X) (fun g => single_simple g)
    (fun S hS => existsUnique_iso_single_of_simple (toCocycle ζ) S hS)
    (fun g h => nonempty_single_tensor_single_iso g h) hs hu hm
  refine ⟨φ, fun g => ?_⟩
  obtain ⟨e⟩ := hφ g
  exact ⟨⟨e⟩, braiding_self_eq_smul_of_iso e.symm (braiding_single_self ζ (φ g)),
    app_eq_smul_of_iso (twist ζ) e.symm (twist_hom_app_single ζ (φ g))⟩

end Braided

end VecG

end TensorCat
