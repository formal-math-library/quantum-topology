import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.ScaledSystem
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Generator.Presheaf

/-!
# Projective systems of modules over the quotients by the powers of a number

Let `c` be a number. The projective systems in an abelian category whose `m`-th member `c ^ m` kills
are the modules over the projective system of the rings `ℤ / c ^ m`. They form an abelian category.
If the category is a Grothendieck abelian category, then they have enough injective objects. An
additive functor gives a functor between these categories.

## Main definitions

* `WebsterWilliamson.Adic.PowerSystem A c`: the category of these systems.
* `WebsterWilliamson.Adic.mapPowerSystem c G`: the functor that an additive functor `G` gives.
* `WebsterWilliamson.Adic.powerSystemAdjunction c adj`: the adjunction that an adjunction gives.
-/

open CategoryTheory Limits Opposite FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

section

variable {A : Type*} [Category* A] [Preadditive A] (c : ℕ)

/-- A projective system is a module over the projective system of the rings `ℤ / c ^ m`, if `c ^ m`
kills its `m`-th member. -/
def IsPowerSystem : ObjectProperty (ℕᵒᵖ ⥤ A) := fun K ↦ ∀ m : ℕ, c ^ m • 𝟙 (K.obj (op m)) = 0

variable (A) in
/-- The functor that multiplies the transition maps of a projective system by `c`. -/
def scaleFunctor : (ℕᵒᵖ ⥤ A) ⥤ (ℕᵒᵖ ⥤ A) where
  obj := scale c
  map f := scaleMap c (𝟭 A) f

variable (A) in
/-- The powers of `c`, as a map from the scaled system. -/
def scaleTrans : scaleFunctor A c ⟶ 𝟭 _ where
  app K :=
    { app m := c ^ m.unop • 𝟙 (K.obj m)
      naturality i j f := by
        change (c ^ (i.unop - j.unop) • K.map f) ≫ (c ^ j.unop • 𝟙 (K.obj j)) =
          (c ^ i.unop • 𝟙 (K.obj i)) ≫ K.map f
        rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
          Category.comp_id, Category.id_comp, smul_smul, ← pow_add,
          Nat.sub_add_cancel (leOfHom f.unop)] }
  naturality K L f := by
    ext m
    change f.app m ≫ (c ^ m.unop • 𝟙 (L.obj m)) = (c ^ m.unop • 𝟙 (K.obj m)) ≫ f.app m
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.comp_id, Category.id_comp]

variable {c} in
theorem isPowerSystem_iff (K : ℕᵒᵖ ⥤ A) : IsPowerSystem c K ↔ (scaleTrans A c).app K = 0 :=
  ⟨fun h ↦ NatTrans.ext (funext fun m ↦ h m.unop), fun h m ↦ congr(($h).app (op m))⟩

end

variable {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B] (c : ℕ)

variable (A) in
/-- The projective systems whose `m`-th member `c ^ m` kills. -/
abbrev PowerSystem : Type _ := (IsPowerSystem c : ObjectProperty (ℕᵒᵖ ⥤ A)).FullSubcategory

instance (J : Type*) [Category* J] [HasColimitsOfShape J A] :
    PreservesColimitsOfShape J (scaleFunctor A c) :=
  preservesColimitsOfShape_of_evaluation _ _ fun m ↦
    inferInstanceAs (PreservesColimitsOfShape J ((evaluation ℕᵒᵖ A).obj m))

instance : PreservesFiniteColimits (scaleFunctor A c) where
  preservesFiniteColimits _ _ _ := inferInstance

instance : (IsPowerSystem c : ObjectProperty (ℕᵒᵖ ⥤ A)).IsClosedUnderSubobjects :=
  isClosedUnderSubobjects_of_app isPowerSystem_iff

instance : (IsPowerSystem c : ObjectProperty (ℕᵒᵖ ⥤ A)).IsClosedUnderQuotients :=
  isClosedUnderQuotients_of_app isPowerSystem_iff

instance : (IsPowerSystem c : ObjectProperty (ℕᵒᵖ ⥤ A)).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := isClosedUnderLimitsOfShape_of_app isPowerSystem_iff _

instance : (IsPowerSystem c : ObjectProperty (ℕᵒᵖ ⥤ A)).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, (isPowerSystem_iff _).2 ((isZero_zero _).eq_of_tgt _ _)⟩

instance : Abelian (PowerSystem A c) := inferInstance

/-- A shortcut: the other path to this instance takes long. -/
instance : HasZeroMorphisms (PowerSystem A c) := Preadditive.preadditiveHasZeroMorphisms

instance : HasDerivedCategory (PowerSystem A c) := .standard _

section

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{0} A]

instance : IsGrothendieckAbelian.{0} (ℕᵒᵖ ⥤ A) where
  ab5OfSize := ⟨fun _ _ _ ↦ inferInstance⟩

instance : EnoughInjectives (PowerSystem A c) :=
  have (J : Type) :
      (IsPowerSystem c : ObjectProperty (ℕᵒᵖ ⥤ A)).IsClosedUnderColimitsOfShape (Discrete J) :=
    isClosedUnderColimitsOfShape_of_app isPowerSystem_iff _
  enoughInjectives_fullSubcategory

end

section

variable {G : A ⥤ B} [G.Additive]

variable {c} in
theorem isPowerSystem_comp {K : ℕᵒᵖ ⥤ A} (h : IsPowerSystem c K) (G : A ⥤ B) [G.Additive] :
    IsPowerSystem c (K ⋙ G) := fun m ↦ by
  have h' := congrArg G.map (h m)
  rwa [G.map_nsmul, G.map_id, G.map_zero] at h'

variable (G) in
/-- The functor of systems that an additive functor gives. -/
def mapPowerSystem : PowerSystem A c ⥤ PowerSystem B c :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj G)
    fun K ↦ isPowerSystem_comp K.property G

instance : (mapPowerSystem c G).Additive where
  map_add := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ G.map_add))

instance [PreservesFiniteLimits G] : PreservesFiniteLimits (mapPowerSystem c G) :=
  have : PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ _ _).obj G) := ⟨fun _ ↦ inferInstance⟩
  preservesFiniteLimits_lift _ _ _

instance [PreservesFiniteColimits G] : PreservesFiniteColimits (mapPowerSystem c G) :=
  have : PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ _ _).obj G) :=
    ⟨fun _ ↦ inferInstance⟩
  preservesFiniteColimits_lift _ _ _

instance [G.Full] [G.Faithful] : (mapPowerSystem c G).Full :=
  inferInstanceAs (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj G) _).Full

instance [G.Faithful] : (mapPowerSystem c G).Faithful :=
  inferInstanceAs (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj G) _).Faithful

end

variable {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [F.Additive] (adj : G ⊣ F)

/-- The adjunction of functors of systems that an adjunction gives. -/
def powerSystemAdjunction : mapPowerSystem c G ⊣ mapPowerSystem c F :=
  (adj.whiskerRight ℕᵒᵖ).restrictFullyFaithful (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)

end WebsterWilliamson.Adic
