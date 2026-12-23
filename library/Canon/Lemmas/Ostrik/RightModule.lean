/-
A module category is the category of right modules of an algebra of internal endomorphisms.
-/
import Canon.Lemmas.Ostrik.Main
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.TensorCat.RightModule.LeftAction

/-!
# The internal Hom functor to the category of right modules

Let a monoidal category `C` act on a category `M`, with a choice `ih` of internal Homs out of
an object `m`, and let `A = Hom(m, m)` be the algebra of internal endomorphisms. The functor
`n ↦ Hom(m, n)` lands in the category `TensorCat.RightMod A` of right `A`-modules, on
which `C` acts by tensoring on the left, and commutes with the actions through the lineator.

* `TensorCat.Ostrik.toRightModule ih : M ⥤ TensorCat.RightMod A`: the functor.
* `TensorCat.Ostrik.toRightModuleLeftLinear`: its structure of a module functor.
* `TensorCat.Ostrik.rightModToBimod`: right modules as bimodules over the trivial algebra, a
  fully faithful functor.
* `TensorCat.Ostrik.toRightModule_isEquivalence`: the functor is an equivalence for a separable
  `A`, when `m` generates and idempotents split in `M`.
* `TensorCat.Ostrik.toRightModule_additive`, `TensorCat.Ostrik.toRightModule_linear`: it is
  linear when the action is.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat.Ostrik

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- The object `Hom(m, n)` as a right module, in the category of right modules. -/
def rightModule (n : M) : TensorCat.RightMod (endMon ih).X where
  X := (ih n).obj
  act := ract ih n
  act_one := (rightMod ih n).actRight_one
  act_mul := (rightMod ih n).right_assoc

/-- The functor from `M` to the right modules of the algebra of internal endomorphisms of `m`,
`n ↦ Hom(m, n)`, into the category of right modules. -/
def toRightModule : M ⥤ TensorCat.RightMod (endMon ih).X where
  obj n := rightModule ih n
  map f := ⟨ihomMap ih f, ract_ihomMap ih f⟩
  map_id n := RightMod.hom_ext (ihomMap_id ih n)
  map_comp f g := RightMod.hom_ext (ihomMap_comp ih f g)

/-- The lineator as an isomorphism of right modules, when it is an isomorphism. -/
noncomputable def rightModuleLineator (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) (X : C)
    (n : M) : X ⊙ₗ (toRightModule ih).obj n ≅ (toRightModule ih).obj (X ⊙ₗ n) :=
  let e := @asIso _ _ _ _ (tau ih X n) (hiso X n)
  have h : ((α_ X (ih n).obj (ih m).obj).hom ≫ X ◁ ract ih n) ≫ e.hom =
      e.hom ▷ (ih m).obj ≫ ract ih (X ⊙ₗ n) :=
    (Category.assoc _ _ _).trans (tau_ract ih X n).symm
  { hom := ⟨e.hom, h⟩
    inv := ⟨e.inv, by
      change ract ih (X ⊙ₗ n) ≫ e.inv =
        e.inv ▷ (ih m).obj ≫ (α_ X (ih n).obj (ih m).obj).hom ≫ X ◁ ract ih n
      rw [Iso.comp_inv_eq, Category.assoc, h, ← comp_whiskerRight_assoc, e.inv_hom_id,
        id_whiskerRight, Category.id_comp]⟩
    hom_inv_id := RightMod.hom_ext e.hom_inv_id
    inv_hom_id := RightMod.hom_ext e.inv_hom_id }

/-- The functor to right modules is a module functor when the lineators are isomorphisms. -/
@[instance_reducible]
noncomputable def toRightModuleLeftLinear (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) :
    (toRightModule ih).LeftLinear C :=
  FiniteModules.leftLinearOfLineator (toRightModule ih) (rightModuleLineator ih hiso)
    (fun f n => RightMod.hom_ext (tau_naturality_left ih f n))
    (fun X _ _ g => RightMod.hom_ext (tau_naturality_right ih X g))
    (fun X Y n => RightMod.hom_ext (tau_associativity ih X Y n))
    (fun n => RightMod.hom_ext (tau_unitality ih n))

/-- Right modules as bimodules over the trivial algebra. -/
def rightModToBimod (A : Mon C) : TensorCat.RightMod A.X ⥤ Bimod (Mon.trivial C) A where
  obj N :=
    { X := N.X
      actLeft := (λ_ N.X).hom
      actRight := N.act
      one_actLeft := by
        change (𝟙 (𝟙_ C)) ▷ N.X ≫ (λ_ N.X).hom = (λ_ N.X).hom
        simp
      left_assoc := by
        change (λ_ (𝟙_ C)).hom ▷ N.X ≫ (λ_ N.X).hom =
          (α_ (𝟙_ C) (𝟙_ C) N.X).hom ≫ 𝟙_ C ◁ (λ_ N.X).hom ≫ (λ_ N.X).hom
        monoidal
      actRight_one := N.act_one
      right_assoc := N.act_mul
      middle_assoc := by
        have key (g : N.X ⊗ A.X ⟶ N.X) : (λ_ N.X).hom ▷ A.X ≫ g =
            (α_ (𝟙_ C) N.X A.X).hom ≫ 𝟙_ C ◁ g ≫ (λ_ N.X).hom := by monoidal
        exact key _ }
  map f :=
    { hom := f.1
      left_act_hom := (leftUnitor_naturality _).symm
      right_act_hom := f.2 }

/-- Passing to bimodules over the trivial algebra is faithful. -/
theorem rightModToBimod_faithful (A : Mon C) : (rightModToBimod A).Faithful :=
  ⟨fun h => RightMod.hom_ext (congrArg Bimod.Hom.hom h)⟩

/-- Passing to bimodules over the trivial algebra is full. -/
theorem rightModToBimod_full (A : Mon C) : (rightModToBimod A).Full :=
  ⟨fun g => ⟨⟨g.hom, g.right_act_hom⟩, Bimod.hom_ext _ _ rfl⟩⟩

/-- The functor to right modules, followed by the passage to bimodules over the trivial algebra,
is the functor to bimodules. -/
def toRightModuleCompIso : toRightModule ih ⋙ rightModToBimod (endMon ih) ≅ toRightMod ih :=
  Iso.refl _

/-- The functor to right modules is an equivalence when `m` generates, the lineators at `m` are
isomorphisms, the algebra of internal endomorphisms is separable and idempotents split in `M`. -/
theorem toRightModule_isEquivalence [Preadditive C] [MonoidalPreadditive C]
    [IsIdempotentComplete M] (hiso : ∀ X : C, IsIso (tau ih X m))
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n)
    (hsep : IsSeparableAlgebra (endMon ih).X) : (toRightModule ih).IsEquivalence := by
  have := toRightMod_isEquivalence ih hiso hgen hsep
  have := rightModToBimod_faithful (endMon ih)
  have := rightModToBimod_full (endMon ih)
  have hc : (toRightModule ih ⋙ rightModToBimod (endMon ih)).IsEquivalence :=
    Functor.isEquivalence_of_iso (toRightModuleCompIso ih).symm
  have hess : (rightModToBimod (endMon ih)).EssSurj := ⟨fun Y =>
    ⟨(toRightModule ih).obj ((toRightModule ih ⋙ rightModToBimod (endMon ih)).objPreimage Y),
      ⟨(toRightModule ih ⋙ rightModToBimod (endMon ih)).objObjPreimageIso Y⟩⟩⟩
  have : (rightModToBimod (endMon ih)).IsEquivalence := { }
  exact Functor.isEquivalence_of_comp_right (toRightModule ih) (rightModToBimod (endMon ih))

end Functor

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {M : Type u₂}
  [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
  {m : M} (ih : ∀ n : M, InternalHom C m n)

omit [MonoidalLinear k C] in
include k in
/-- The functor to right modules is additive when the action is bilinear. -/
theorem toRightModule_additive : (toRightModule ih).Additive :=
  haveI := ihom_additive (k := k) ih
  ⟨fun {_ _ f g} => RightMod.hom_ext ((ihom ih).map_add (f := f) (g := g))⟩

/-- The functor to right modules is linear when the action is bilinear. -/
theorem toRightModule_linear [(toRightModule ih).Additive] : (toRightModule ih).Linear k :=
  haveI := ihom_additive (k := k) ih
  haveI := ihom_linear (k := k) ih
  ⟨fun {_ _} f r => RightMod.hom_ext ((ihom ih).map_smul r f)⟩

end Linear

end TensorCat.Ostrik
