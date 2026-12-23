import Canon.Lemmas.ModularExtension.Mext.Charge
import Canon.Lemmas.ModularExtension.Mext.Universe
import Canon.Lemmas.TensorCat.FreeMod.UnitaryCenter
import Canon.Lemmas.TensorCat.RankFiniteness.Transport
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.SubcategoryLift

/-!
# A modular extension from the modules over a commutative algebra

Let `C` be a unitary braided fusion category, `A` a commutative dagger Frobenius algebra of `C`,
and `G : B ⥤ C` a linear braided functor whose values centralize `A`.
The second central functor `TensorCat.ProjMod.centralRev G h` sends `c` to the free module on
`G c` with the half-braiding given by the inverse braidings of `C`; its values lie in the
unitary model `TensorCat.ProjMod.unitaryCentralizer A` of the centralizer of the image of the
central functor, and it is braided for the reverse braiding of that category.

## Main definitions

* `TensorCat.ProjMod.centralRevLift`: the second central functor as a braided functor from `B`
  to the full subcategory on `unitaryCentralizer A` with the reverse braiding.

## Main results

* `TensorCat.ProjMod.isMinimalExtension_centralRevLift`: it is a minimal extension of `B` when
  `G` followed by the free module functor is full and faithful, the centralizer of the image of
  the central functor is a fusion category with trivial Müger centre, and every object of that
  centralizer centralizing the images of the transparent objects of `B` is isomorphic to a
  value of the second central functor.
* `TensorCat.ModularExtension.exists_isEquivalentExtension_centralRevLift`,
  `TensorCat.ModularExtension.exists_charge_eq_of_centralRev`: then `B` has a modular extension,
  equivalent to that extension, whose charge is the inverse of the central charge of the
  centralizer, for a ribbon structure of the centralizer with positive dimensions.
-/

open CategoryTheory MonoidalCategory MonObj

universe v₁ v u₁ u

namespace TensorCat

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [BraidedCategory C] [IsUnitaryBraidedFusion C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C} [MonObj A] [IsDaggerFrobenius A]
  [IsCommMonObj A]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]

namespace ProjMod

variable (G : B ⥤ C) (h : ∀ c, Centralize (G.obj c) A)

omit [MonoidalCategory B] [BraidedCategory B] in
/-- The values of the second central functor lie in the unitary model of the centralizer of
the image of the central functor: they centralize the values of the central functor and lie
over free modules. -/
theorem unitaryCentralizer_centralRev (c : B) :
    unitaryCentralizer A ((centralRev G h).obj c) := by
  refine ⟨?_, dagger_id (C := FreeMod A) _⟩
  rintro Y ⟨W, ⟨e⟩⟩
  exact ((centralize_central_centralRev G h W c).symm).of_iso_right e

/-- The second central functor, as a functor to the unitary model of the centralizer of the
image of the central functor, taken with the reverse braiding. -/
noncomputable def centralRevLift : B ⥤ RevBraided (unitaryCentralizer A).FullSubcategory :=
  (unitaryCentralizer A).lift (centralRev G h) (unitaryCentralizer_centralRev G h)

section Braided

variable [G.Braided]

/-- The second central functor to the unitary model is monoidal, with the structure morphisms
of `G`. -/
noncomputable instance centralRevLiftMonoidal : (centralRevLift G h).Monoidal :=
  letI := (centralRevBraided G h).toMonoidal
  SubcategoryLift.monoidal (unitaryCentralizer A) (centralRev G h)
    (unitaryCentralizer_centralRev G h)

/-- The second central functor to the unitary model with the reverse braiding is braided: it
sends the braiding of `B` to the inverse of the braiding of the Drinfeld centre. -/
noncomputable instance centralRevLiftBraided : (centralRevLift G h).Braided where
  braided X Y := by
    let _ := (centralRevBraided G h).toMonoidal
    have hb : Functor.LaxMonoidal.μ (centralRev G h) Y X ≫ (centralRev G h).map (β_ X Y).inv =
        (β_ ((centralRev G h).obj Y) ((centralRev G h).obj X)).hom ≫
          Functor.LaxMonoidal.μ (centralRev G h) X Y :=
      (centralRevBraided G h).braided Y X
    refine ObjectProperty.hom_ext (unitaryCentralizer A) ?_
    change Functor.LaxMonoidal.μ (centralRev G h) X Y ≫ (centralRev G h).map (β_ X Y).hom =
      (β_ ((centralRev G h).obj Y) ((centralRev G h).obj X)).inv ≫
        Functor.LaxMonoidal.μ (centralRev G h) Y X
    rw [Iso.eq_inv_comp, ← reassoc_of% hb, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

end Braided

section Linear

variable [Preadditive B] [G.Additive]

omit [MonoidalCategory B] [BraidedCategory B] in
/-- The second central functor to the unitary model is additive when `G` is. -/
instance centralRevLift_additive : (centralRevLift G h).Additive :=
  SubcategoryLift.additive (unitaryCentralizer A) (centralRev G h)
    (unitaryCentralizer_centralRev G h)

omit [MonoidalCategory B] [BraidedCategory B] in
/-- The second central functor to the unitary model is linear when `G` is. -/
instance centralRevLift_linear [Linear ℂ B] [G.Linear ℂ] : (centralRevLift G h).Linear ℂ :=
  SubcategoryLift.linear (unitaryCentralizer A) (centralRev G h)
    (unitaryCentralizer_centralRev G h)

end Linear

omit [MonoidalCategory B] [BraidedCategory B] in
/-- The second central functor to the unitary model is full when the free module functor is
full on the values of `G`. -/
theorem centralRevLift_full [(G ⋙ free A).Full] : (centralRevLift G h).Full :=
  haveI := centralRev_full G h
  inferInstanceAs ((unitaryCentralizer A).lift (centralRev G h)
    (unitaryCentralizer_centralRev G h)).Full

omit [MonoidalCategory B] [BraidedCategory B] in
/-- The second central functor to the unitary model is faithful when the free module functor
is faithful on the values of `G`. -/
theorem centralRevLift_faithful [(G ⋙ free A).Faithful] : (centralRevLift G h).Faithful :=
  haveI := centralRev_faithful G h
  inferInstanceAs ((unitaryCentralizer A).lift (centralRev G h)
    (unitaryCentralizer_centralRev G h)).Faithful

/-- The second central functor is a minimal extension of its source, with values in the
unitary model of the centralizer of the image of the central functor taken with the reverse
braiding, when the free module functor is full and faithful on the values of `G`, the
centralizer is a fusion category with trivial Müger centre, and every object of the centralizer
that centralizes the images of the transparent objects of the source is isomorphic to a value
of the second central functor. -/
theorem isMinimalExtension_centralRevLift [G.Braided] [Preadditive B] [Linear ℂ B]
    [G.Additive] [G.Linear ℂ] [IsFusion ℂ (unitaryCentralizer A).FullSubcategory]
    (hK : HasTrivialMugerCenter (centralizer (central A).essImage).FullSubcategory)
    [(G ⋙ free A).Full] [(G ⋙ free A).Faithful]
    (hmin : ∀ Z : DrinfeldCenter (ProjMod A), centralizer (central A).essImage Z →
      (∀ t : B, mugerCenter B t → Centralize Z ((centralRev G h).obj t)) →
        ∃ c : B, Nonempty (Z ≅ (centralRev G h).obj c)) :
    IsMinimalExtension (centralRevLift G h) where
  isFusion := inferInstance
  hasTrivialMugerCenter :=
    RevBraided.hasTrivialMugerCenter_iff.2
      (isUnitaryModular_unitaryCentralizer hK).hasTrivialMugerCenter
  additive := inferInstance
  linear := inferInstance
  full := centralRevLift_full G h
  faithful := centralRevLift_faithful G h
  centralizer_map_mugerCenter := by
    ext X
    constructor
    · intro hX
      let X' : (unitaryCentralizer A).FullSubcategory := X
      have hX' : ∀ t, mugerCenter B t → Centralize X'.obj ((centralRev G h).obj t) := by
        intro t ht
        have h1 : Centralize X ((centralRevLift G h).obj t) :=
          hX _ ((mugerCenter B).prop_map_obj _ ht)
        exact Centralize.map (unitaryCentralizer A).ι ((RevBraided.centralize_iff _ _).1 h1)
      obtain ⟨c, ⟨e⟩⟩ := hmin X'.obj X'.property.1 hX'
      exact ⟨c, ⟨(unitaryCentralizer A).isoMk e.symm⟩⟩
    · rintro ⟨c, ⟨e⟩⟩ Y ⟨t, ht, ⟨e'⟩⟩
      exact ((Centralize.map (centralRevLift G h)
        ((mugerCenter_iff B).1 ht c).symm).of_iso_left e).of_iso_right e'

end ProjMod

namespace ModularExtension

open ProjMod

/-- **A modular extension from the modules over a commutative algebra.**  Let `C` be a unitary
braided fusion category, `A` a commutative dagger Frobenius algebra of `C` and `G : B ⥤ C` a
linear braided functor whose values centralize `A` and on whose values the free module functor is
full and faithful.  Suppose that the centralizer `K'` of the image of the central functor, in the
Drinfeld centre of the retracts of free `A`-modules, is a fusion category with trivial Müger
centre, that it has a ribbon structure of positive dimensions with central charge `ξ⁻¹`, and that
every object of `K'` centralizing the images of the transparent objects of `B` under the second
central functor is isomorphic to a value of that functor.
Then `B` has a modular extension of charge `ξ` that is equivalent, as an extension of `B`, to
the reverse of the unitary model of `K'` with the second central functor. -/
theorem exists_isEquivalentExtension_centralRevLift [Preadditive B] [Linear ℂ B] (G : B ⥤ C)
    [G.Braided] [G.Additive] [G.Linear ℂ] (h : ∀ c, Centralize (G.obj c) A)
    [IsFusion ℂ (centralizer (central A).essImage).FullSubcategory]
    (hK : HasTrivialMugerCenter (centralizer (central A).essImage).FullSubcategory)
    [(G ⋙ free A).Full] [(G ⋙ free A).Faithful]
    (hmin : ∀ Z : DrinfeldCenter (ProjMod A), centralizer (central A).essImage Z →
      (∀ t : B, mugerCenter B t → Centralize Z ((centralRev G h).obj t)) →
        ∃ c : B, Nonempty (Z ≅ (centralRev G h).obj c))
    {ξ : ℂ}
    (hξ : ∃ (_ : RightRigidCategory (centralizer (central A).essImage).FullSubcategory)
      (θ : 𝟭 (centralizer (central A).essImage).FullSubcategory ≅ 𝟭 _),
        IsPositiveTwist (RingHom.id ℂ) θ ∧ ξ * centralCharge (RingHom.id ℂ) θ = 1) :
    ∃ E : ModularExtension B, IsEquivalentExtension E.ι (centralRevLift G h) ∧ E.charge = ξ := by
  have : IsFusion ℂ (unitaryCentralizer A).FullSubcategory := isFusion_unitaryCentralizer
  have : IsUnitaryModular (unitaryCentralizer A).FullSubcategory :=
    isUnitaryModular_unitaryCentralizer hK
  have hι := isMinimalExtension_centralRevLift G h hK hmin
  obtain ⟨E, hE⟩ := ModularExtension.exists_of_isMinimalExtension (centralRevLift G h) hι
  refine ⟨E, hE, ?_⟩
  obtain ⟨F, hFb, hFe, hFa, hFl, -⟩ := hE
  obtain ⟨r, θ, hθ, hξθ⟩ := hξ
  let J := ObjectProperty.ιOfLE (unitaryCentralizer_le (A := A))
  have : J.IsEquivalence := isEquivalence_ιOfLE_unitaryCentralizer
  have : J.Additive := ⟨rfl⟩
  have : J.Linear ℂ := ⟨fun _ _ => rfl⟩
  let rM : RightRigidCategory (unitaryCentralizer A).FullSubcategory :=
    (IsMultitensor.rigidCategory ℂ (unitaryCentralizer A).FullSubcategory).toRightRigidCategory
  have hp : PreservesTwist J (pullbackTwist J θ) θ := map_pullbackTwist_app J θ
  have hθM : IsPositiveTwist (RingHom.id ℂ) (pullbackTwist J θ) :=
    (isPositiveTwist_map_iff J hp).2 hθ
  have hmod : IsModular ℂ (pullbackTwist J θ) :=
    hθM.isModular IsUnitaryModular.hasTrivialMugerCenter
  have hθR : IsPositiveTwist (RingHom.id ℂ) (RevBraided.twist (pullbackTwist J θ)) :=
    (RevBraided.isPositiveTwist_twist_iff _).2 hθM
  rw [E.charge_eq_centralCharge_of_equivalence F hθR, RevBraided.centralCharge_twist hmod hθM,
    ← centralCharge_map J hp]
  exact (eq_inv_of_mul_eq_one_left hξθ).symm

/-- **A modular extension of given charge from the modules over a commutative algebra.**  In the
situation of `TensorCat.ModularExtension.exists_isEquivalentExtension_centralRevLift`, the
category `B` has a modular extension of charge `ξ`. -/
theorem exists_charge_eq_of_centralRev [Preadditive B] [Linear ℂ B] (G : B ⥤ C) [G.Braided]
    [G.Additive] [G.Linear ℂ] (h : ∀ c, Centralize (G.obj c) A)
    [IsFusion ℂ (centralizer (central A).essImage).FullSubcategory]
    (hK : HasTrivialMugerCenter (centralizer (central A).essImage).FullSubcategory)
    [(G ⋙ free A).Full] [(G ⋙ free A).Faithful]
    (hmin : ∀ Z : DrinfeldCenter (ProjMod A), centralizer (central A).essImage Z →
      (∀ t : B, mugerCenter B t → Centralize Z ((centralRev G h).obj t)) →
        ∃ c : B, Nonempty (Z ≅ (centralRev G h).obj c))
    {ξ : ℂ}
    (hξ : ∃ (_ : RightRigidCategory (centralizer (central A).essImage).FullSubcategory)
      (θ : 𝟭 (centralizer (central A).essImage).FullSubcategory ≅ 𝟭 _),
        IsPositiveTwist (RingHom.id ℂ) θ ∧ ξ * centralCharge (RingHom.id ℂ) θ = 1) :
    ∃ E : ModularExtension B, E.charge = ξ :=
  let ⟨E, _, hE⟩ := exists_isEquivalentExtension_centralRevLift G h hK hmin hξ
  ⟨E, hE⟩

end ModularExtension

end TensorCat
