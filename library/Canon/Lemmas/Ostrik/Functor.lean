/-
The internal Hom functor out of an object of a module category, the algebra of its internal
endomorphisms, and the functor to the right modules of this algebra.
-/
import Canon.Lemmas.Ostrik.InternalHom
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The internal Hom functor and the modules over the internal endomorphisms

Let a monoidal category `C` act on a category `M`, and let `ih n` be an internal Hom from a
fixed object `m` to `n`, for every object `n` of `M`.

* `TensorCat.Ostrik.ihom ih : M ⥤ C`: the functor `n ↦ Hom(m, n)`; the image of `f : n ⟶ n'` is
  `ihomMap ih f`, the morphism that carries the evaluation to the evaluation followed by `f`
  (`ihomMap_ev`). It is additive and linear when the action is.
* `TensorCat.Ostrik.endMon ih : Mon C`: the algebra `Hom(m, m)` of internal endomorphisms.
* `TensorCat.Ostrik.ract ih n`: the right action `Hom(m, n) ⊗ Hom(m, m) ⟶ Hom(m, n)`, the
  multiplication of internal Homs; it is natural in `n` (`ract_ihomMap`).
* `TensorCat.Ostrik.toRightMod ih : M ⥤ Bimod (Mon.trivial C) (endMon ih)`: the functor from
  `M` to the right modules of the algebra, `n ↦ Hom(m, n)`.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat.Ostrik

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- The morphism `Hom(m, n) ⟶ Hom(m, n')` induced by `f : n ⟶ n'`: the one that carries the
evaluation to the evaluation followed by `f`. -/
def ihomMap {n n' : M} (f : n ⟶ n') : (ih n).obj ⟶ (ih n').obj :=
  (ih n').homEquiv _ ((ih n).ev ≫ f)

/-- The induced morphism carries the evaluation to the evaluation followed by the morphism. -/
@[reassoc]
theorem ihomMap_ev {n n' : M} (f : n ⟶ n') :
    ihomMap ih f ⊵ₗ m ≫ (ih n').ev = (ih n).ev ≫ f :=
  InternalHom.homEquiv_actionHomLeft_comp_ev _ _

/-- The morphism induced by an identity is the identity. -/
theorem ihomMap_id (n : M) : ihomMap ih (𝟙 n) = 𝟙 (ih n).obj := by
  apply (ih n).hom_ext_ev
  rw [ihomMap_ev, Category.comp_id, id_actionHomLeft, Category.id_comp]

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
theorem ihomMap_comp {n₁ n₂ n₃ : M} (f : n₁ ⟶ n₂) (g : n₂ ⟶ n₃) :
    ihomMap ih (f ≫ g) = ihomMap ih f ≫ ihomMap ih g := by
  apply (ih n₃).hom_ext_ev
  rw [ihomMap_ev, comp_actionHomLeft, Category.assoc, ihomMap_ev, ihomMap_ev_assoc]

/-- The internal Hom functor `n ↦ Hom(m, n)`, for a choice `ih` of internal Homs out of `m`. -/
def ihom : M ⥤ C where
  obj n := (ih n).obj
  map f := ihomMap ih f
  map_id n := ihomMap_id ih n
  map_comp f g := ihomMap_comp ih f g

/-- The algebra of internal endomorphisms of `m`. -/
def endMon : Mon C where
  X := (ih m).obj
  mon :=
    { one := (ih m).unit
      mul := InternalHom.comp (ih m) (ih m) (ih m)
      one_mul := InternalHom.unit_comp _ _
      mul_one := InternalHom.comp_unit _ _
      mul_assoc := InternalHom.comp_assoc _ _ _ _ _ _ }

/-- The right action of the algebra of internal endomorphisms of `m` on `Hom(m, n)`. -/
def ract (n : M) : (ih n).obj ⊗ (ih m).obj ⟶ (ih n).obj :=
  InternalHom.comp (ih m) (ih n) (ih n)

/-- The right action through the evaluation: acting and evaluating is evaluating twice. -/
@[reassoc]
theorem ract_ev (n : M) :
    ract ih n ⊵ₗ m ≫ (ih n).ev =
      (αₗ (ih n).obj (ih m).obj m).hom ≫ (ih n).obj ⊴ₗ (ih m).ev ≫ (ih n).ev :=
  InternalHom.comp_ev _ _ _

/-- The right action is natural. -/
@[reassoc]
theorem ract_ihomMap {n n' : M} (f : n ⟶ n') :
    ract ih n ≫ ihomMap ih f = ihomMap ih f ▷ (ih m).obj ≫ ract ih n' := by
  apply (ih n').hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, ract_ev_assoc, comp_actionHomLeft,
    Category.assoc, ract_ev, whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← action_exchange_assoc, ihomMap_ev]

/-- The object `Hom(m, n)` as a right module over the algebra of internal endomorphisms of
`m`: a bimodule over the trivial algebra and this algebra. -/
def rightMod (n : M) : Bimod (Mon.trivial C) (endMon ih) where
  X := (ih n).obj
  actLeft := (λ_ (ih n).obj).hom
  actRight := ract ih n
  one_actLeft := by
    change (𝟙 (𝟙_ C)) ▷ (ih n).obj ≫ (λ_ (ih n).obj).hom = (λ_ (ih n).obj).hom
    simp
  left_assoc := by
    change (λ_ (𝟙_ C)).hom ▷ (ih n).obj ≫ (λ_ (ih n).obj).hom =
      (α_ (𝟙_ C) (𝟙_ C) (ih n).obj).hom ≫ 𝟙_ C ◁ (λ_ (ih n).obj).hom ≫ (λ_ (ih n).obj).hom
    monoidal
  actRight_one := InternalHom.comp_unit _ _
  right_assoc := by
    change (ih n).obj ◁ InternalHom.comp (ih m) (ih m) (ih m) ≫ ract ih n =
      (α_ (ih n).obj (ih m).obj (ih m).obj).inv ≫ ract ih n ▷ (ih m).obj ≫ ract ih n
    rw [ract, InternalHom.comp_assoc (ih m) (ih m) (ih n) (ih m) (ih n) (ih n),
      Iso.inv_hom_id_assoc]
  middle_assoc := by
    change (λ_ (ih n).obj).hom ▷ (ih m).obj ≫ ract ih n =
      (α_ (𝟙_ C) (ih n).obj (ih m).obj).hom ≫ 𝟙_ C ◁ ract ih n ≫ (λ_ (ih n).obj).hom
    rw [leftUnitor_naturality, ← Category.assoc]
    congr 1
    monoidal

/-- The functor from `M` to the right modules of the algebra of internal endomorphisms of `m`,
`n ↦ Hom(m, n)`. -/
def toRightMod : M ⥤ Bimod (Mon.trivial C) (endMon ih) where
  obj n := rightMod ih n
  map f :=
    { hom := ihomMap ih f
      left_act_hom := (leftUnitor_naturality _).symm
      right_act_hom := ract_ihomMap ih f }
  map_id n := Bimod.hom_ext _ _ (ihomMap_id ih n)
  map_comp f g := Bimod.hom_ext _ _ (ihomMap_comp ih f g)

end Functor

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

include k in
/-- The internal Hom functor is additive when the action is bilinear. -/
theorem ihom_additive : (ihom ih).Additive where
  map_add {n n' f g} := by
    change (ih n').homEquiv _ ((ih n).ev ≫ (f + g)) =
      (ih n').homEquiv _ ((ih n).ev ≫ f) + (ih n').homEquiv _ ((ih n).ev ≫ g)
    rw [Preadditive.comp_add]
    exact InternalHom.homEquiv_add _
      (fun a b => ActionLinear.add_actionHomLeft (k := k) a b m) _ _

/-- The internal Hom functor is linear when the action is bilinear. -/
theorem ihom_linear [(ihom ih).Additive] : (ihom ih).Linear k where
  map_smul {n n'} f r := by
    change (ih n').homEquiv _ ((ih n).ev ≫ (r • f)) = r • (ih n').homEquiv _ ((ih n).ev ≫ f)
    rw [Linear.comp_smul]
    exact InternalHom.homEquiv_smul _
      (fun r _ _ a => ActionLinear.smul_actionHomLeft (k := k) r a m) _ _

end Linear

end TensorCat.Ostrik
