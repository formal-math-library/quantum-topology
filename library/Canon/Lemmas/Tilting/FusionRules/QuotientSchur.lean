/-
The morphisms between the classes of two indecomposable tilting modules in the quotient of the
tilting modules by the negligible morphisms.
-/
import Canon.Tilting.Category
import Canon.TensorCat.Basic
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientPivotal
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.Tilting.General.Indecomposable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Schur's lemma in the quotient of the tilting modules by the negligible morphisms

Let `T(z)` and `T(x)` be indecomposable tilting modules of the restricted quantum group at a
complex unit `ζ`, of highest weights `z` and `x`, and let `A` be a set of weights, in the
applications the Weyl alcove at the order of a root of unity `ζ`.  In the quotient of the
tilting modules by the negligible morphisms the morphisms from the class of `T(z)`, `z` in `A`,
to the class of `T(x)` form a line if `x = z`, and are zero otherwise, as soon as the quotient
is a fusion category in which the classes of the modules with highest weights in `A` are simple
and pairwise not isomorphic, and the modules with highest weights outside `A` are negligible:

* if `x` is in `A`, both classes are simple objects, not isomorphic unless `x = z`, and
  Schur's lemma counts the morphisms;
* if `x` is not in `A`, the identity of `T(x)` is negligible, so that its class is a zero
  object.

## Main results

* `CategoryTheory.TensorIdeal.finrank_hom_quotientFunctor_obj_of_id_mem`: in the quotient by a
  tensor ideal there is no morphism but zero into the class of an object whose identity is a
  member of the ideal.
* `TensorCat.IsLocallyFinite.finrank_hom_simple_simple`: Schur's lemma in a locally finite
  linear category over an algebraically closed field.
* `Tilting.finrank_hom_quotient_eq_ite`: the count, for modules that are isomorphic if `x = z`.
* `Tilting.finrank_hom_quotient_of_isIndecomposableTilting`: the count for the Weyl alcove, for
  a Cartan datum of finite type, where indecomposable tilting modules of the same highest
  weight are isomorphic.
-/

universe w v u

namespace CategoryTheory

namespace TensorIdeal

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] (J : TensorIdeal k D)

/-- An object whose identity is a member of a tensor ideal has a zero class in the quotient by
the ideal: the morphisms of the quotient from any object into its class are zero. -/
theorem finrank_hom_quotientFunctor_obj_of_id_mem (X : J.Quotient) {Y : D}
    (h : 𝟙 Y ∈ J.hom Y Y) : Module.finrank k (X ⟶ J.quotientFunctor.obj Y) = 0 := by
  have h0 : 𝟙 (J.quotientFunctor.obj Y) = 0 := by
    rw [← J.quotientFunctor.map_id]
    exact (J.quotientFunctor_map_eq_zero_iff _).2 h
  have : Subsingleton (X ⟶ J.quotientFunctor.obj Y) :=
    ⟨fun f g => by
      rw [← Category.comp_id f, ← Category.comp_id g, h0, Limits.comp_zero, Limits.comp_zero]⟩
  exact Module.finrank_zero_of_subsingleton

end TensorIdeal

end CategoryTheory

namespace TensorCat

open CategoryTheory

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [IsLocallyFinite k D]

open scoped Classical in
/-- Schur's lemma in a locally finite linear category over an algebraically closed field: the
morphisms between two simple objects form a line when the objects are isomorphic, and are zero
otherwise. -/
theorem IsLocallyFinite.finrank_hom_simple_simple (X Y : D) [Simple X] [Simple Y] :
    Module.finrank k (X ⟶ Y) = if Nonempty (X ≅ Y) then 1 else 0 := by
  have := IsLocallyFinite.hasKernels k D
  have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
  exact CategoryTheory.finrank_hom_simple_simple k X Y

end TensorCat

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ)
  [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [(isTilting C ζ).IsMonoidal]

/-- The count of the morphisms between the classes of two indecomposable tilting modules `T(z)`
and `T(x)` in the quotient of the tilting modules by the negligible morphisms, from the
properties of the quotient.  Let `A` be a set of weights such that the quotient is a fusion
category in which the class of every indecomposable tilting module with highest weight in `A`
is simple, and two such classes are isomorphic only for equal highest weights.  If `z` is in
`A`, the identity of `T(x)` is negligible unless `x` is in `A`, and `T(z)` and `T(x)` are
isomorphic when `x = z`, then the morphisms from the class of `T(z)` to the class of `T(x)`
form a line if `x = z`, and are zero otherwise. -/
theorem finrank_hom_quotient_eq_ite {A : Set (I → ℤ)}
    (hfus : TensorCat.IsFusion ℂ
      (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient)
    (hsimple : ∀ x ∈ A, ∀ T : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj →
        Simple ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T))
    (hinj : ∀ x ∈ A, ∀ y ∈ A, ∀ T T' : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
      Nonempty ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
        (TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T') →
      x = y)
    {z x : I → ℤ} [Decidable (x = z)] (hz : z ∈ A)
    (Tz T : (isTilting C ζ).FullSubcategory) (hTz : IsIndecomposableTilting C ζ z Tz.obj)
    (hT : IsIndecomposableTilting C ζ x T.obj)
    (hneg : x ∉ A → 𝟙 T ∈ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).hom T T)
    (hiso : x = z → Nonempty (Tz.obj ≅ T.obj)) :
    Module.finrank ℂ
        ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tz ⟶
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T) =
      if x = z then 1 else 0 := by
  by_cases hx : x ∈ A
  · have := hsimple z hz Tz hTz
    have := hsimple x hx T hT
    rw [TensorCat.IsLocallyFinite.finrank_hom_simple_simple ℂ]
    by_cases hxz : x = z
    · obtain ⟨e⟩ := hiso hxz
      rw [if_pos hxz, if_pos ⟨(TensorIdeal.negligible ℂ
        (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.mapIso
          ((isTilting C ζ).isoMk e)⟩]
    · rw [if_neg hxz, if_neg fun h => hxz (hinj z hz x hx Tz T hTz hT h).symm]
  · rw [if_neg fun h : x = z => hx (h ▸ hz)]
    exact TensorIdeal.finrank_hom_quotientFunctor_obj_of_id_mem _ _ (hneg hx)

/-- The morphisms in the quotient of the tilting modules by the negligible morphisms from the
class of an indecomposable tilting module of a highest weight `z` of the Weyl alcove at `ℓ` to
the class of an indecomposable tilting module of highest weight `x`: a line if `x = z`, and
zero otherwise.  The hypotheses are the semisimplicity of the quotient (it is a fusion
category, the classes of the indecomposable tilting modules with highest weights in the alcove
are simple and pairwise not isomorphic) and Andersen's criterion (the identity of the module of
highest weight `x` is negligible when `x` is not in the alcove). -/
theorem finrank_hom_quotient_of_isIndecomposableTilting {ℓ : ℕ}
    (hfus : TensorCat.IsFusion ℂ
      (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient)
    (hsimple : ∀ x ∈ C.alcove ℓ, ∀ T : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj →
        Simple ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T))
    (hinj : ∀ x ∈ C.alcove ℓ, ∀ y ∈ C.alcove ℓ, ∀ T T' : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
      Nonempty ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
        (TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T') → x = y)
    {z x : I → ℤ} (hz : z ∈ C.alcove ℓ)
    (Tz T : (isTilting C ζ).FullSubcategory) (hTz : IsIndecomposableTilting C ζ z Tz.obj)
    (hT : IsIndecomposableTilting C ζ x T.obj)
    (hneg : x ∉ C.alcove ℓ →
      𝟙 T ∈ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).hom T T) :
    Module.finrank ℂ
        ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tz ⟶
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T) =
      if x = z then 1 else 0 :=
  finrank_hom_quotient_eq_ite C ζ hfus hsimple hinj hz Tz T hTz hT hneg fun h =>
    nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ Fact.out hTz (h ▸ hT)

end Tilting
