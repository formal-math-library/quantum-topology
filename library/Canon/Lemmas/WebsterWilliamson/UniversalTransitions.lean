import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.UniversalTransitions
import Canon.Lemmas.WebsterWilliamson.PowerSystems

/-!
# Complexes of modules with universal transition maps

Let `K` be a complex of modules over the projective system of the rings `ℤ / c ^ m`. Its members are
complexes of modules over these rings. The transition maps are universal, if the `m`-th member is
the derived tensor product of the next one with `ℤ / c ^ m`. This holds if and only if `K` has no
maps to the modules in one degree whose transition maps are zero.

## Main definitions

* `WebsterWilliamson.Adic.HasUniversalTransitions K`
* `WebsterWilliamson.Adic.HasZeroTransitions V`

## Main result

* `WebsterWilliamson.Adic.hasUniversalTransitions_iff`
-/

open CategoryTheory DerivedCategory Supplements Limits Opposite FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

section

variable {A : Type*} [Category* A] [HasZeroMorphisms A] {V W : ℕᵒᵖ ⥤ A}

/-- The transition maps of a projective system are zero. -/
def HasZeroTransitions (V : ℕᵒᵖ ⥤ A) : Prop := ∀ m : ℕ, V.map (homOfLE m.le_succ).op = 0

theorem HasZeroTransitions.of_epi (hV : HasZeroTransitions V) (p : V ⟶ W)
    (hp : ∀ m, Epi (p.app m)) : HasZeroTransitions W := fun m ↦ by
  have := hp
  rw [← cancel_epi (p.app _), ← p.naturality, hV, zero_comp, comp_zero]

theorem HasZeroTransitions.of_iso (hV : HasZeroTransitions V) (e : V ≅ W) :
    HasZeroTransitions W :=
  hV.of_epi e.hom fun _ ↦ inferInstance

end

variable {A : Type*} [Category* A] [Abelian A] (c : ℕ)

variable (A) in
/-- The objects that `c ^ m` kills, which are the modules over `ℤ / c ^ m`. -/
def powerTorsion (m : ℕ) : ObjectProperty A := fun V ↦ c ^ m • 𝟙 V = 0

theorem powerTorsion_iff (m : ℕ) (V : A) :
    powerTorsion A c m V ↔ (c ^ m • 𝟙 (𝟭 A) : 𝟭 A ⟶ 𝟭 A).app V = 0 :=
  Iff.rfl

instance (m : ℕ) : (powerTorsion A c m).IsClosedUnderSubobjects :=
  isClosedUnderSubobjects_of_app (powerTorsion_iff c m)

instance (m : ℕ) : (powerTorsion A c m).IsClosedUnderQuotients :=
  isClosedUnderQuotients_of_app (powerTorsion_iff c m)

instance (m : ℕ) : (powerTorsion A c m).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := isClosedUnderLimitsOfShape_of_app (powerTorsion_iff c m) _

instance (m : ℕ) : (powerTorsion A c m).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, (isZero_zero A).eq_of_src _ _⟩

instance (m : ℕ) : HasDerivedCategory (powerTorsion A c m).FullSubcategory := .standard _

theorem monotone_powerTorsion : Monotone (powerTorsion A c) :=
  monotone_nat_of_le_succ fun m V (hV : _ = 0) ↦ by
    change c ^ (m + 1) • 𝟙 V = 0
    rw [pow_succ', mul_smul, hV, smul_zero]

variable (A) in
/-- The modules over the projective system of the rings are the projective systems of modules. -/
def powerSystemEquivalence : PowerSystem A c ≌ Towers.System (powerTorsion A c) :=
  ObjectProperty.fullSubcategoryCongr (funext fun _ ↦ propext ⟨fun h m ↦ h m.unop, fun h _ ↦ h _⟩)

instance : (powerSystemEquivalence A c).functor.Additive where

variable {c}

/-- The transition maps of a complex of modules over the rings `ℤ / c ^ m` are universal: for every
module `V` over `ℤ / c ^ m`, the maps from the `m`-th member to `V` in the derived category are the
same as the maps from the next member. So the `m`-th member is the derived tensor product of the
next one with `ℤ / c ^ m`. -/
def HasUniversalTransitions : ObjectProperty (DerivedCategory (PowerSystem A c)) := fun K ↦
  ∀ (m : ℕ) (V : (powerTorsion A c m).FullSubcategory) (i : ℤ), Function.Bijective
    fun f : (Towers.towerMember (powerSystemEquivalence A c) m).mapDerivedCategory.obj K ⟶
      (singleFunctor _ i).obj V ↦
        Towers.memberTransition (monotone_powerTorsion c) (powerSystemEquivalence A c) m K ≫
          (Towers.classInclusion (monotone_powerTorsion c) m).mapDerivedCategory.map f

/-- The transition maps of a complex are universal, if and only if it has no maps to the modules in
one degree whose transition maps are zero. -/
theorem hasUniversalTransitions_iff {K : DerivedCategory (PowerSystem A c)} :
    HasUniversalTransitions K ↔ ∀ (V : PowerSystem A c) (i : ℤ), HasZeroTransitions V.obj →
      ∀ f : K ⟶ (singleFunctor _ i).obj V, f = 0 :=
  (Towers.forall_bijective_memberTransition_iff _ _).trans (forall₂_congr fun _ _ ↦
    imp_congr_left (forall_congr' fun _ ↦
      ⟨fun h ↦ congr(($h).hom), fun h ↦ ObjectProperty.hom_ext _ h⟩))

end WebsterWilliamson.Adic
