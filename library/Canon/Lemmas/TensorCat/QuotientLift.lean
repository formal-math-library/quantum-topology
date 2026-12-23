/-
Functors out of the quotient of a linear monoidal category by a tensor ideal.
-/
import Canon.TensorCat.QuotientBraided

/-!
# Functors out of the quotient by a tensor ideal

An additive functor `G : C ⥤ D` that vanishes on a tensor ideal `I` of `C` factors through the
quotient of `C` by `I`.  The induced functor `I.lift G hG` is linear, monoidal or braided when
`G` is, faithful when `G` vanishes on the members of `I` only, full when `G` is full, and
essentially surjective when `G` is.

## Main definitions

* `CategoryTheory.TensorIdeal.lift`: the functor induced on the quotient.
* `CategoryTheory.TensorIdeal.liftMonoidal`, `CategoryTheory.TensorIdeal.liftBraided`: its
  monoidal and braided structures.

## Main results

* `CategoryTheory.TensorIdeal.lift_faithful`, `CategoryTheory.TensorIdeal.lift_full`,
  `CategoryTheory.TensorIdeal.lift_essSurj`: the criteria for the induced functor to be faithful,
  full and essentially surjective.
* `CategoryTheory.TensorIdeal.lift_isEquivalence`: the induced functor is an equivalence when `G`
  is full and essentially surjective and vanishes exactly on the ideal.
-/

universe w v u v' u'

namespace CategoryTheory

open MonoidalCategory

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C) {D : Type u'} [Category.{v'} D] [Preadditive D]
  (G : C ⥤ D) [G.Additive] (hG : ∀ {X Y : C} (f : X ⟶ Y), f ∈ I.hom X Y → G.map f = 0)

/-- The functor induced on the quotient by a tensor ideal by an additive functor that vanishes
on the members of the ideal. -/
def lift : I.Quotient ⥤ D :=
  CategoryTheory.Quotient.lift I.homRel G fun X Y f g h => by
    have h0 := hG (f - g) ((I.homRel_iff f g).1 h)
    rwa [G.map_sub, sub_eq_zero] at h0

/-- The induced functor takes the class of an object to its image. -/
@[simp]
theorem lift_obj (X : C) : (I.lift G hG).obj (I.quotientFunctor.obj X) = G.obj X :=
  rfl

/-- The induced functor takes the class of a morphism to its image. -/
@[simp]
theorem lift_map {X Y : C} (f : X ⟶ Y) :
    (I.lift G hG).map (I.quotientFunctor.map f) = G.map f :=
  rfl

/-- The quotient functor followed by the induced functor is the original functor. -/
theorem quotientFunctor_comp_lift : I.quotientFunctor ⋙ I.lift G hG = G :=
  CategoryTheory.Quotient.lift_spec _ _ _

/-- The induced functor is additive. -/
instance lift_additive : (I.lift G hG).Additive where
  map_add := by
    rintro ⟨X⟩ ⟨Y⟩ f g
    obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X Y f
    obtain ⟨g, rfl⟩ := I.quotientFunctor_map_surjective X Y g
    rw [← Functor.map_add]
    exact (G.map_add : G.map (f + g) = G.map f + G.map g)

/-- The induced functor is linear when the original functor is. -/
instance lift_linear [Linear k D] [G.Linear k] : (I.lift G hG).Linear k where
  map_smul := by
    rintro ⟨X⟩ ⟨Y⟩ f c
    obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X Y f
    rw [← Functor.map_smul]
    exact (Functor.map_smul G c f : G.map (c • f) = c • G.map f)

/-- The induced functor is faithful when the original functor vanishes on the members of the
ideal only. -/
theorem lift_faithful (h : ∀ {X Y : C} (f : X ⟶ Y), G.map f = 0 → f ∈ I.hom X Y) :
    (I.lift G hG).Faithful where
  map_injective := by
    rintro ⟨X⟩ ⟨Y⟩ f g hfg
    obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X Y f
    obtain ⟨g, rfl⟩ := I.quotientFunctor_map_surjective X Y g
    have h0 : G.map (f - g) = 0 := by
      rw [G.map_sub, sub_eq_zero]
      exact hfg
    exact (I.quotientFunctor_map_eq_iff f g).2 (h _ h0)

/-- The induced functor is full when every morphism between images is the image of a
morphism. -/
theorem lift_full (h : ∀ {X Y : C} (g : G.obj X ⟶ G.obj Y), ∃ f : X ⟶ Y, G.map f = g) :
    (I.lift G hG).Full where
  map_surjective := by
    rintro ⟨X⟩ ⟨Y⟩ g
    obtain ⟨f, hf⟩ := h (X := X) (Y := Y) g
    exact ⟨I.quotientFunctor.map f, hf⟩

/-- The induced functor is essentially surjective when the original functor is. -/
theorem lift_essSurj (h : ∀ Y : D, ∃ X : C, Nonempty (G.obj X ≅ Y)) :
    (I.lift G hG).EssSurj where
  mem_essImage Y := by
    obtain ⟨X, ⟨e⟩⟩ := h Y
    exact ⟨I.quotientFunctor.obj X, ⟨e⟩⟩

/-- The induced functor is an equivalence when the original functor vanishes exactly on the
members of the ideal, every morphism between images is an image, and every object is isomorphic
to an image. -/
theorem lift_isEquivalence (h₁ : ∀ {X Y : C} (f : X ⟶ Y), G.map f = 0 → f ∈ I.hom X Y)
    (h₂ : ∀ {X Y : C} (g : G.obj X ⟶ G.obj Y), ∃ f : X ⟶ Y, G.map f = g)
    (h₃ : ∀ Y : D, ∃ X : C, Nonempty (G.obj X ≅ Y)) : (I.lift G hG).IsEquivalence :=
  have := I.lift_faithful G hG h₁
  have := I.lift_full G hG h₂
  have := I.lift_essSurj G hG h₃
  { }

variable [MonoidalCategory D] [G.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The monoidal structure of the functor induced on the quotient by a tensor ideal by a monoidal
functor: its structure morphisms are those of the original functor. -/
@[instance_reducible]
def liftMonoidal : (I.lift G hG).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso G
      μIso := fun X Y => Functor.Monoidal.μIso G X.as Y.as
      μIso_hom_natural_left := by
        rintro ⟨X⟩ ⟨Y⟩ f ⟨Z⟩
        obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X Y f
        exact μ_natural_left G f Z
      μIso_hom_natural_right := by
        rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ f
        obtain ⟨f, rfl⟩ := I.quotientFunctor_map_surjective X Y f
        exact μ_natural_right G Z f
      associativity := by
        rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
        exact Functor.LaxMonoidal.associativity G X Y Z
      left_unitality := by
        rintro ⟨X⟩
        exact Functor.LaxMonoidal.left_unitality G X
      right_unitality := by
        rintro ⟨X⟩
        exact Functor.LaxMonoidal.right_unitality G X }

end TensorIdeal

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C) {D : Type u'} [Category.{v'} D] [Preadditive D]
  [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  (G : C ⥤ D) [G.Additive] [G.Braided]
  (hG : ∀ {X Y : C} (f : X ⟶ Y), f ∈ I.hom X Y → G.map f = 0)

open Functor.LaxMonoidal

/-- The braided structure of the functor induced on the quotient by a tensor ideal by a braided
functor. -/
@[instance_reducible]
def liftBraided : (I.lift G hG).Braided :=
  { I.liftMonoidal G hG with
    braided := by
      rintro ⟨X⟩ ⟨Y⟩
      exact Functor.Braided.braided (F := G) X Y }

end TensorIdeal

end CategoryTheory
