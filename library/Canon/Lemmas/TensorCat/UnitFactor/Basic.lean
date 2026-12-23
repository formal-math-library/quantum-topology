/-
First properties of the factors of the unit object of a monoidal category.
-/
import Canon.Lemmas.TensorCat.UnitSubobject
import Canon.TensorCat.ModularFactor

/-!
# Factors of the unit object: first properties

* `TensorCat.UnitFactor.ofMono f`: the factor given by a monomorphism `f` from a simple object
  into the unit object.
* `TensorCat.UnitFactor.scalar_eq`: the scalar of an endomorphism `f` of the unit object on a
  factor `s` is `a` as soon as `ι ≫ f = a • ι` for the inclusion `ι` of `s`.
* `TensorCat.UnitFactor.mem_simples_iff`: a class of simple objects is preserved by a factor
  exactly when every simple object of the class is.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace UnitFactor

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The inclusion of a factor into the unit object is not zero. -/
theorem arrow_ne_zero (s : UnitFactor C) : s.subobject.arrow ≠ 0 :=
  have := s.simple
  subobject_arrow_ne_zero s.subobject

/-- The factor given by a monomorphism from a simple object into the unit object. -/
noncomputable def ofMono {X : C} [Simple X] (f : X ⟶ 𝟙_ C) [Mono f] : UnitFactor C where
  subobject := Subobject.mk f
  simple := simple_subobject_mk f

/-- The underlying object of the factor of a monomorphism `f : X ⟶ 𝟙` is isomorphic to `X`,
compatibly with the inclusions. -/
noncomputable def ofMonoIso {X : C} [Simple X] (f : X ⟶ 𝟙_ C) [Mono f] :
    ((ofMono f).subobject : C) ≅ X :=
  Subobject.underlyingIso f

/-- The isomorphism `ofMonoIso f` followed by `f` is the inclusion of the factor `ofMono f` into the
unit object. -/
@[simp]
theorem ofMonoIso_hom_comp {X : C} [Simple X] (f : X ⟶ 𝟙_ C) [Mono f] :
    (ofMonoIso f).hom ≫ f = (ofMono f).subobject.arrow :=
  Subobject.underlyingIso_hom_comp_eq_mk f

/-- A factor is the factor of a monomorphism `f : X ⟶ 𝟙` as soon as its underlying object is
isomorphic to `X` compatibly with the inclusions. -/
theorem eq_ofMono (s : UnitFactor C) {X : C} [Simple X] (f : X ⟶ 𝟙_ C) [Mono f]
    (e : (s.subobject : C) ≅ X) (h : e.hom ≫ f = s.subobject.arrow) : s = ofMono f :=
  UnitFactor.ext (Subobject.eq_mk_of_comm f e h)

/-- A class of simple objects is preserved by a factor `s` exactly when `s ⊗ X ≅ X` for one,
equivalently every, simple object `X` of the class. -/
theorem mem_simples_iff (s : UnitFactor C) (X : C) [Simple X] :
    SimpleClass.mk X ∈ s.simples ↔ Nonempty ((s.subobject : C) ⊗ X ≅ X) := by
  have e : (SimpleClass.mk X).out ≅ X :=
    Classical.choice (Quotient.exact (Quotient.out_eq (SimpleClass.mk X)))
  constructor
  · rintro ⟨f⟩
    exact ⟨(whiskerLeftIso _ e).symm ≪≫ f ≪≫ e⟩
  · rintro ⟨f⟩
    exact ⟨whiskerLeftIso _ e ≪≫ f ≪≫ e.symm⟩

/-- A monoidal category whose unit object is a zero object has no factor. -/
theorem isEmpty_of_isZero_unit (h : IsZero (𝟙_ C)) : IsEmpty (UnitFactor C) :=
  ⟨fun s => not_simple_subobject_of_isZero h s.subobject s.simple⟩

end ZeroMorphisms

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The scalar of an endomorphism `f` of the unit object on a factor `s` is `a` as soon as
`ι ≫ f = a • ι` for the inclusion `ι` of `s` into the unit object. -/
theorem scalar_eq (s : UnitFactor C) {f : End (𝟙_ C)} {a : k}
    (h : s.subobject.arrow ≫ f = a • s.subobject.arrow) : s.scalar k f = a :=
  have := s.simple
  subobject_dite_choose_eq k s.subobject h

/-- The scalar on a factor of an endomorphism of the unit object that does not act on the
factor by a scalar is `0`. -/
theorem scalar_eq_zero_of_not_exists (s : UnitFactor C) {f : End (𝟙_ C)}
    (h : ¬ ∃ a : k, s.subobject.arrow ≫ f = a • s.subobject.arrow) : s.scalar k f = 0 := by
  unfold scalar
  rw [dif_neg h]

/-- The scalar of `a • 𝟙` on every factor is `a`. -/
theorem scalar_smul_id (s : UnitFactor C) (a : k) : s.scalar k (a • 𝟙 (𝟙_ C)) = a :=
  s.scalar_eq k (by rw [Linear.comp_smul, Category.comp_id])

/-- The scalar of the identity on every factor is `1`. -/
theorem scalar_id (s : UnitFactor C) : s.scalar k (𝟙 (𝟙_ C)) = 1 := by
  simpa using s.scalar_smul_id k 1

/-- The scalar of the zero endomorphism on every factor is `0`. -/
theorem scalar_zero (s : UnitFactor C) : s.scalar k (0 : End (𝟙_ C)) = 0 :=
  s.scalar_eq k (by rw [zero_smul]; exact comp_zero)

end Linear

end UnitFactor

end TensorCat
