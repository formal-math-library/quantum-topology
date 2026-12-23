import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Subcategory

universe v u

open CategoryTheory Limits MonoidalCategory ZeroObject

noncomputable section

namespace Canon.Models.TwoVect

/-- Right tensoring of rational vector spaces is additive on morphisms: the natural
transformation `- ◁ (f + g)` is the sum of `- ◁ f` and `- ◁ g`. -/
theorem tensoringRight_map_add {V W : FGModuleCat.{0} ℚ} (f g : V ⟶ W) :
    (tensoringRight (FGModuleCat.{0} ℚ)).map (f + g) =
      (tensoringRight (FGModuleCat.{0} ℚ)).map f + (tensoringRight (FGModuleCat.{0} ℚ)).map g := by
  refine NatTrans.ext (funext fun X => ?_)
  exact MonoidalPreadditive.whiskerLeft_add (C := FGModuleCat.{0} ℚ) (X := X) f g

/-- Right tensoring of rational vector spaces commutes with scalars on morphisms:
`- ◁ (r • f) = r • (- ◁ f)`. -/
theorem tensoringRight_map_smul {V W : FGModuleCat.{0} ℚ} (r : ℚ) (f : V ⟶ W) :
    (tensoringRight (FGModuleCat.{0} ℚ)).map (r • f) =
      r • (tensoringRight (FGModuleCat.{0} ℚ)).map f := by
  refine NatTrans.ext (funext fun X => ?_)
  exact MonoidalLinear.whiskerLeft_smul (C := FGModuleCat.{0} ℚ) X r f

/-- The identity of the line `ℚ` is not the zero map. -/
theorem id_line_ne_zero : (𝟙 (FGModuleCat.of ℚ ℚ) : FGModuleCat.of ℚ ℚ ⟶ _) ≠ 0 := fun h => by
  have := congrArg (fun g : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ ℚ => g.hom.hom (1 : ℚ)) h
  change (1 : ℚ) = 0 at this
  exact one_ne_zero this

/-- The property of a finite-dimensional rational vector space of being a zero object. -/
def isZeroProp : ObjectProperty (FGModuleCat.{0} ℚ) := fun X => IsZero X

/-- The zero category over `ℚ`: the full subcategory of zero rational vector spaces. -/
abbrev ZeroVec : Type 1 := isZeroProp.FullSubcategory

/-- The zero vector space, an object of the zero category. -/
def ZeroVec.zero : ZeroVec := ⟨0, isZero_zero _⟩

/-- Every object of the zero category is a zero object. -/
theorem ZeroVec.isZero (X : ZeroVec) : IsZero X :=
  ⟨fun Y => ⟨⟨⟨ObjectProperty.homMk (X.2.to_ Y.obj)⟩,
      fun _ => ObjectProperty.hom_ext _ (X.2.eq_of_src _ _)⟩⟩,
    fun Y => ⟨⟨⟨ObjectProperty.homMk (X.2.from_ Y.obj)⟩,
      fun _ => ObjectProperty.hom_ext _ (X.2.eq_of_tgt _ _)⟩⟩⟩

/-- The Hom sets of the zero category have at most one element. -/
theorem ZeroVec.subsingleton_hom (X Y : ZeroVec) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => (ZeroVec.isZero X).eq_of_src _ _⟩

/-- The Hom spaces of the zero category are finite-dimensional (they are zero). -/
theorem ZeroVec.finiteDimensional_hom (X Y : ZeroVec) : FiniteDimensional ℚ (X ⟶ Y) := by
  have := ZeroVec.subsingleton_hom X Y
  have : Finite (X ⟶ Y) := Finite.of_subsingleton
  exact Module.Finite.of_finite

/-- The bicone over a family in the zero category with vertex a given object and all structure
maps zero; it is a biproduct since the identity of the vertex is the only endomorphism. -/
def ZeroVec.bicone {J : Type} (F : J → ZeroVec) (P : ZeroVec) : Bicone F where
  pt := P
  π _ := 0
  ι _ := 0
  ι_π _ _ := (ZeroVec.isZero _).eq_of_src _ _

/-- The bicone `ZeroVec.bicone` is a bilimit. -/
def ZeroVec.isBilimit {J : Type} [Fintype J] (F : J → ZeroVec) (P : ZeroVec) :
    (ZeroVec.bicone F P).IsBilimit :=
  isBilimitOfTotal _ ((ZeroVec.isZero P).eq_of_src _ _)

/-- The zero category has all finite biproducts. -/
theorem ZeroVec.hasFiniteBiproducts : HasFiniteBiproducts ZeroVec :=
  ⟨fun _ => ⟨fun F => HasBiproduct.mk ⟨_, ZeroVec.isBilimit F ZeroVec.zero⟩⟩⟩

/-- The zero category has no simple objects. -/
theorem ZeroVec.not_simple (X : ZeroVec) : ¬Simple X := fun _ =>
  Simple.not_isZero X (ZeroVec.isZero X)

/-- The zero category is finite semisimple: every object is the empty direct sum, there are no
simple objects, and idempotents split trivially. -/
theorem ZeroVec.isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory ZeroVec ℚ :=
  letI := ZeroVec.hasFiniteBiproducts
  { isSemisimpleObject := fun X =>
      ⟨0, Fin.elim0, ZeroVec.bicone Fin.elim0 X, fun i => Fin.elim0 i,
        ⟨ZeroVec.isBilimit _ _⟩, ⟨Iso.refl _⟩⟩
    comp_ne_zero := fun {X _ _} hX _ _ {_ _} _ _ => (ZeroVec.not_simple X hX).elim
    toHasFiniteBiproducts := ZeroVec.hasFiniteBiproducts
    toIsIdempotentComplete := ⟨fun X _ _ =>
      ⟨X, 𝟙 X, 𝟙 X, Category.comp_id _, (ZeroVec.isZero X).eq_of_src _ _⟩⟩
    finiteDimensional_hom := ZeroVec.finiteDimensional_hom
    finite_simpleClasses := ⟨⟨fun x => (ZeroVec.not_simple _ x.2).elim, fun i => Fin.elim0 i,
      fun x => (ZeroVec.not_simple _ x.2).elim, fun i => Fin.elim0 i⟩⟩ }

/-- A category with an object, with a morphism between any two objects and at most one, is
equivalent to the terminal category. -/
def equivalenceDiscretePUnit {H : Type u} [Category.{v} H] (h₀ : H)
    (hs : ∀ a b : H, Subsingleton (a ⟶ b)) (hn : ∀ a b : H, Nonempty (a ⟶ b)) :
    H ≌ Discrete PUnit.{1} where
  functor := (Functor.const H).obj ⟨⟨⟩⟩
  inverse := (Functor.const _).obj h₀
  unitIso := NatIso.ofComponents (fun _ =>
    { hom := (hn _ _).some
      inv := (hn _ _).some
      hom_inv_id := (hs _ _).elim _ _
      inv_hom_id := (hs _ _).elim _ _ }) (fun _ => (hs _ _).elim _ _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

end Canon.Models.TwoVect
