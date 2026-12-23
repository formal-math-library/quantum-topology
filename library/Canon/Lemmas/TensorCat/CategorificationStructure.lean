import Canon.Lemmas.TensorCat.CategorificationIff
import Canon.TensorCat.CategorificationEquivalence

/-!
# Categorifications of a based ring, as structures and as a property

* `TensorCat.nonempty_categorification_iff`: a based ring has a categorification exactly when some
  category with a ring isomorphism to its Grothendieck ring is one.
-/

open CategoryTheory

universe w x v u

namespace TensorCat

variable {k : Type w} [Field k] {R : BundledBasedRing.{x}}

/-- A based ring has a categorification exactly when some category with a ring isomorphism from the
ring to its Grothendieck ring is a categorification of the ring and its basis. -/
theorem nonempty_categorification_iff :
    Nonempty (Categorification.{w, x, v, u} k R) ↔ ∃ (C : Type u) (_ : Category.{v} C)
      (_ : Preadditive C) (_ : Linear k C) (_ : MonoidalCategory C)
      (i : R.carrier ≃+* GrothendieckRing C), IsCategorification k C (Set.range R.basis) i :=
  ⟨fun ⟨𝒞⟩ => ⟨_, _, _, _, _, _, 𝒞.isMultifusion.toIsMultitensor, 𝒞.isMultifusion.toIsSemisimple,
      𝒞.isMultifusion, 𝒞.map_basis⟩,
    fun ⟨C, _, _, _, _, i, h⟩ => ⟨⟨C, h.isMultifusion, i, h.image_eq⟩⟩⟩

end TensorCat
