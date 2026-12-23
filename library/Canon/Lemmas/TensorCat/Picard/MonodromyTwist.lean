/-
The identity of a braided category with the double braiding as monoidal structure.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The monodromy twist

The identity functor of a braided monoidal category is monoidal with the inverse double braiding
as tensorator. This braided autoequivalence separates the composition of transports from the
composition of functors.

* `TensorCat.monodromyTwist C`: the functor, with `TensorCat.monodromyTwist_μ`.
* `TensorCat.doubleBraiding_tensor`: the cocycle identity of the double braiding.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory MonoidalOpposite

universe w v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable {C} in
/-- The braid relation, with the braidings of tensor products. -/
theorem whiskerRight_braiding_comp_braiding (x y z : C) :
    (β_ x y).hom ▷ z ≫ (β_ (y ⊗ x) z).hom ≫ (α_ z y x).inv =
      (α_ x y z).hom ≫ x ◁ (β_ y z).hom ≫ (β_ x (z ⊗ y)).hom := by
  simp only [braiding_tensor_left_hom, braiding_tensor_right_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  have h := yang_baxter x y z
  rw [← cancel_mono (α_ z y x).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_epi (α_ x y z).inv]
  simpa using h

variable {C} in
/-- The cocycle identity of the double braiding. -/
theorem doubleBraiding_tensor (x y z : C) :
    (β_ (x ⊗ y) z).hom ≫ (β_ z (x ⊗ y)).hom ≫ ((β_ x y).hom ≫ (β_ y x).hom) ▷ z =
      (α_ x y z).hom ≫ (β_ x (y ⊗ z)).hom ≫ (β_ (y ⊗ z) x).hom ≫
        x ◁ ((β_ y z).hom ≫ (β_ z y).hom) ≫ (α_ x y z).inv := by
  have h₁ := whiskerRight_braiding_comp_braiding x y z
  have h₂ := whiskerRight_braiding_comp_braiding z y x
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc,
    ← braiding_naturality_right, ← Iso.inv_hom_id_assoc (α_ z y x) (z ◁ _ ≫ _),
    reassoc_of% h₁, ← h₂]
  rw [← braiding_naturality_left_assoc (β_ y z).hom, braiding_naturality_right_assoc x (β_ y z).hom,
    ← braiding_naturality_left_assoc]

/-- The identity functor of a braided category, to carry the inverse double braiding as
monoidal structure. -/
def monodromyTwist : C ⥤ C := 𝟭 C

/-- The monoidal structure of the monodromy twist. -/
def monodromyTwistCore : (monodromyTwist C).CoreMonoidal where
  εIso := Iso.refl _
  μIso x y := (β_ x y ≪≫ β_ y x).symm
  μIso_hom_natural_left {x x'} f y := by
    change f ▷ y ≫ (β_ y x').inv ≫ (β_ x' y).inv = ((β_ y x).inv ≫ (β_ x y).inv) ≫ f ▷ y
    simp
  μIso_hom_natural_right {y y'} x f := by
    change x ◁ f ≫ (β_ y' x).inv ≫ (β_ x y').inv = ((β_ y x).inv ≫ (β_ x y).inv) ≫ x ◁ f
    simp
  associativity x y z := by
    change (β_ x y ≪≫ β_ y x).inv ▷ z ≫ (β_ (x ⊗ y) z ≪≫ β_ z (x ⊗ y)).inv ≫ (α_ x y z).hom =
      (α_ x y z).hom ≫ x ◁ (β_ y z ≪≫ β_ z y).inv ≫ (β_ x (y ⊗ z) ≪≫ β_ (y ⊗ z) x).inv
    have h := doubleBraiding_tensor x y z
    rw [← cancel_epi ((β_ (x ⊗ y) z).hom ≫ (β_ z (x ⊗ y)).hom ≫
      ((β_ x y).hom ≫ (β_ y x).hom) ▷ z)]
    conv_rhs => rw [h]
    simp
  left_unitality x := by
    change (λ_ x).hom = (𝟙 (𝟙_ C)) ▷ x ≫ ((β_ x (𝟙_ C)).inv ≫ (β_ (𝟙_ C) x).inv) ≫ (λ_ x).hom
    simp
  right_unitality x := by
    change (ρ_ x).hom = x ◁ (𝟙 (𝟙_ C)) ≫ ((β_ (𝟙_ C) x).inv ≫ (β_ x (𝟙_ C)).inv) ≫ (ρ_ x).hom
    simp

instance : (monodromyTwist C).Monoidal :=
  (monodromyTwistCore C).toMonoidal

instance : (monodromyTwist C).IsEquivalence :=
  inferInstanceAs (𝟭 C).IsEquivalence

instance [Preadditive C] : (monodromyTwist C).Additive :=
  inferInstanceAs (𝟭 C).Additive

instance {k : Type w} [Semiring k] [Preadditive C] [Linear k C] :
    (monodromyTwist C).Linear k :=
  inferInstanceAs ((𝟭 C).Linear k)

/-- The tensorator of the monodromy twist. -/
theorem monodromyTwist_μ (x y : C) :
    Functor.LaxMonoidal.μ (monodromyTwist C) x y = (β_ y x).inv ≫ (β_ x y).inv :=
  rfl

/-- The monodromy twist is braided. -/
theorem monodromyTwist_braided (x y : C) :
    Functor.LaxMonoidal.μ (monodromyTwist C) x y ≫ (monodromyTwist C).map (β_ x y).hom =
      (β_ x y).hom ≫ Functor.LaxMonoidal.μ (monodromyTwist C) y x := by
  change ((β_ y x).inv ≫ (β_ x y).inv) ≫ (β_ x y).hom =
    (β_ x y).hom ≫ (β_ x y).inv ≫ (β_ y x).inv
  simp

/-- The monodromy twist is a braided functor. -/
instance monodromyTwistBraided : (monodromyTwist C).Braided where
  braided := monodromyTwist_braided C

/-- The unit of the monodromy twist. -/
theorem monodromyTwist_ε : Functor.LaxMonoidal.ε (monodromyTwist C) = 𝟙 (𝟙_ C) :=
  rfl

/-- The identity functor of a braided category, to carry the double braiding as monoidal
structure: the inverse of the monodromy twist. -/
def monodromyUntwist : C ⥤ C := mopFunctor C ⋙ unmopFunctor C

instance : (monodromyUntwist C).Monoidal :=
  inferInstanceAs (mopFunctor C ⋙ unmopFunctor C).Monoidal

/-- The inverse of the monodromy twist is a braided functor. -/
instance monodromyUntwistBraided : (monodromyUntwist C).Braided where
  braided x y := by
    change ((β_ x y).hom ≫ (β_ y x).hom) ≫ (β_ x y).hom =
      (β_ x y).hom ≫ (β_ y x).hom ≫ (β_ x y).hom
    simp

instance : (monodromyUntwist C).IsEquivalence :=
  inferInstanceAs (𝟭 C).IsEquivalence

instance [Preadditive C] : (monodromyUntwist C).Additive :=
  inferInstanceAs (𝟭 C).Additive

instance {k : Type w} [Semiring k] [Preadditive C] [Linear k C] :
    (monodromyUntwist C).Linear k :=
  inferInstanceAs ((𝟭 C).Linear k)

/-- The monodromy twist after its inverse is the identity, monoidally. -/
theorem exists_monodromyTwist_comp_untwist_iso :
    ∃ i : monodromyTwist C ⋙ monodromyUntwist C ≅ 𝟭 C, NatTrans.IsMonoidal i.hom := by
  refine ⟨NatIso.ofComponents (fun _ => Iso.refl _)
    fun f => (Category.comp_id f).trans (Category.id_comp f).symm, ⟨?_, fun x y => ?_⟩⟩
  · change ((𝟙 (𝟙_ C) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp
  · change (((β_ x y).hom ≫ (β_ y x).hom) ≫ ((β_ y x).inv ≫ (β_ x y).inv)) ≫ 𝟙 _ =
      (𝟙 x ⊗ₘ 𝟙 y) ≫ 𝟙 _
    simp

end TensorCat

end
