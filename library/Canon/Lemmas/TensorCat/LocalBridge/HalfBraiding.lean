/-
The half-braiding of a local module among the retracts of free modules.
-/
import Canon.Lemmas.CategoryTheory.KaroubiHalfBraiding
import Canon.Lemmas.TensorCat.CentralizerCharge
import Canon.Lemmas.TensorCat.FreeMod.Central
import Canon.Lemmas.TensorCat.LocalBridge.Functor
import Canon.Lemmas.TensorCat.LocalModule.Action

/-!
# The half-braiding of a local module

Let `A` be a commutative separable algebra of a braided monoidal category `C` and `N` a local
`A`-module.  The inverse braidings `(β_ W N)⁻¹ : N ⊗ W ⟶ W ⊗ N` of `C` are natural in `W` for the
morphisms of free `A`-modules once they are followed by the idempotent `sec hA N` that cuts `N`
out of the free module on `N`: this is the locality of `N`.  So the retract
`(toProjMod hA).obj N` of the free module on `N` has a half-braiding,
`TensorCat.LocalMod.halfBraiding hA N`, and with it `N` is an object of the Drinfeld centre of
the category `TensorCat.ProjMod A` of retracts of free modules that centralizes the image of
the central functor `TensorCat.ProjMod.central A` (`TensorCat.LocalMod.centralizer_mk`).
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

namespace FreeMod

/-- The inverse braiding `(β_ X V)⁻¹` of `C` is natural in `V` for all morphisms of free
modules. -/
theorem whiskerRight_comp_inc_braiding_inv (X : C) {V V' : FreeMod A} (g : V ⟶ V') :
    g ▷ (of X : FreeMod A) ≫ inc (β_ X V'.obj).inv =
      (inc (β_ X V.obj).inv : V ⊗ (of X : FreeMod A) ⟶ of X ⊗ V) ≫ (of X : FreeMod A) ◁ g := by
  have h := whiskerLeft_comp_inc_braiding X g
  change g ▷ (of X : FreeMod A) ≫ (incIso (β_ X V'.obj)).inv =
    (incIso (β_ X V.obj)).inv ≫ (of X : FreeMod A) ◁ g
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact h.symm

/-- A morphism of free modules followed by an endomorphism `e` of the free module on `X`,
whiskered by `W`, when `e` absorbs an action `a` of `A` on `X`: the factor `A` of the morphism
acts on `X` first. -/
theorem comp_whiskerLeft_hom_of_act {X : C} {a : X ⊗ A ⟶ X} (e : (of X : FreeMod A) ⟶ of X)
    (he : a ≫ e.hom = e.hom ▷ A ≫ act A X) {V : FreeMod A} (W : FreeMod A)
    (g : V ⟶ W ⊗ of X) :
    (g ≫ W ◁ e).hom =
      g.hom ≫ (α_ W.obj X A).hom ≫ W.obj ◁ a ≫ W.obj ◁ e.hom ≫ (α_ W.obj X A).inv := by
  have h : (W.obj ◁ e.hom ≫ (α_ W.obj X A).inv) ▷ A ≫ act A (W.obj ⊗ X) =
      (α_ W.obj X A).hom ≫ W.obj ◁ (e.hom ▷ A ≫ act A X) ≫ (α_ W.obj X A).inv := by
    simp only [act]
    monoidal
  calc (g ≫ W ◁ e).hom
      = g.hom ≫ (W.obj ◁ e.hom ≫ (α_ W.obj X A).inv) ▷ A ≫ act A (W.obj ⊗ X) := rfl
    _ = g.hom ≫ (α_ W.obj X A).hom ≫ W.obj ◁ a ≫ W.obj ◁ e.hom ≫ (α_ W.obj X A).inv := by
        rw [h, ← he, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The inverse braidings `(β_ W X)⁻¹` of `C` are natural in `W` for all morphisms of free
modules once they are followed by an endomorphism `e` of the free module on `X` that absorbs a
local action `a` of `A` on `X`. -/
theorem whiskerLeft_comp_inc_braiding_inv_comp_of_local {X : C} {a : X ⊗ A ⟶ X}
    (ha : (β_ A X).inv ≫ (β_ X A).inv ≫ a = a) (e : (of X : FreeMod A) ⟶ of X)
    (he : a ≫ e.hom = e.hom ▷ A ≫ act A X) {W W' : FreeMod A} (f : W ⟶ W') :
    (of X : FreeMod A) ◁ f ≫ inc (β_ W'.obj X).inv ≫ W' ◁ e =
      (inc (β_ W.obj X).inv : (of X : FreeMod A) ⊗ W ⟶ W ⊗ of X) ≫
        f ▷ (of X : FreeMod A) ≫ W' ◁ e := by
  have key : X ◁ f.hom ≫ (α_ X W'.obj A).inv ≫ (β_ W'.obj X).inv ▷ A ≫
        (α_ W'.obj X A).hom ≫ W'.obj ◁ a =
      (β_ W.obj X).inv ≫ f.hom ▷ X ≫ slide A W'.obj X ≫ (α_ W'.obj X A).hom ≫ W'.obj ◁ a := by
    rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
      BraidedCategory.braiding_tensor_left_inv]
    simp only [slide, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp, ha]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (hom_ext ?_) (Category.assoc _ _ _))
  refine (comp_whiskerLeft_hom_of_act e he W' _).trans
    (Eq.trans ?_ (comp_whiskerLeft_hom_of_act e he W' _).symm)
  rw [comp_inc_hom, inc_comp_hom, whiskerLeft_hom, whiskerRight_hom]
  simp only [Category.assoc]
  exact (reassoc_of% key) _

/-- The inverse braidings `(β_ W X)⁻¹` of `C`, as morphisms of free modules, are compatible
with the tensor product in `W`. -/
theorem inc_braiding_inv_tensor (X : C) (W W' : FreeMod A) :
    (inc (β_ (W ⊗ W').obj X).inv : (of X : FreeMod A) ⊗ (W ⊗ W') ⟶ (W ⊗ W') ⊗ of X) =
      (α_ (of X : FreeMod A) W W').inv ≫
        (inc (β_ W.obj X).inv : (of X : FreeMod A) ⊗ W ⟶ W ⊗ of X) ▷ W' ≫
          (α_ W (of X : FreeMod A) W').hom ≫
            W ◁ (inc (β_ W'.obj X).inv : (of X : FreeMod A) ⊗ W' ⟶ W' ⊗ of X) ≫
              (α_ W W' (of X : FreeMod A)).inv := by
  simp only [associator_eq, incIso_hom, incIso_inv, inc_whiskerRight, whiskerLeft_inc,
    ← inc_comp]
  exact congrArg _ (BraidedCategory.braiding_tensor_left_inv W.obj W'.obj X)

end FreeMod

namespace LocalMod

/-- The action of `A` on a local module is not changed by the inverse double braiding. -/
theorem braiding_inv_braiding_inv_act (N : LocalMod A) :
    (β_ A N.X).inv ≫ (β_ N.X A).inv ≫ N.act = N.act := by
  rw [← lact_eq_inv, Iso.inv_hom_id_assoc]

variable [IsCommMonObj A]

/-- **The half-braiding of a local module.**  For a local module `N` over a commutative
separable algebra `A`, the retract `(toProjMod hA).obj N` of the free module on `N` has the
half-braiding given by the inverse braidings `(β_ W N)⁻¹` of `C`, cut down by the
idempotents. -/
noncomputable def halfBraiding (hA : IsSeparableAlgebra A) (N : LocalMod A) :
    HalfBraiding ((toProjMod hA).obj N) :=
  Karoubi.halfBraidingOfIdem (toProjModObj hA N)
    (fun W => (FreeMod.incIso (β_ W.obj N.X)).symm)
    (fun W => FreeMod.whiskerRight_comp_inc_braiding_inv W.obj (idem hA N))
    (fun f => FreeMod.whiskerLeft_comp_inc_braiding_inv_comp_of_local
      (braiding_inv_braiding_inv_act N) (idem hA N) (act_sec hA N) f)
    (fun W W' => FreeMod.inc_braiding_inv_tensor N.X W W')

/-- The half-braiding of a local module `N` at a retract `(W, p)` of a free module: the inverse
braiding `(β_ W N)⁻¹` of `C` cut down by the idempotents of `N` and of `(W, p)`. -/
theorem halfBraiding_β_hom_f (hA : IsSeparableAlgebra A) (N : LocalMod A) (U : ProjMod A) :
    ((halfBraiding hA N).β U).hom.f =
      (idem hA N ⊗ₘ U.p) ≫ FreeMod.inc (β_ U.X.obj N.X).inv := by
  rw [tensorHom_def', Category.assoc]
  rfl

/-- **A local module centralizes the free modules.**  The retract of the free module on a
local module `N`, with the half-braiding of `N`, is an object of the Drinfeld centre of the
retracts of free modules that centralizes the image of the central functor. -/
theorem centralizer_mk (hA : IsSeparableAlgebra A) (N : LocalMod A) :
    centralizer (ProjMod.central A).essImage
      (DrinfeldCenter.mk ((toProjMod hA).obj N) (halfBraiding hA N)) := by
  rw [DrinfeldCenter.centralizer_essImage_iff]
  intro X
  apply Karoubi.Hom.ext
  rw [ProjMod.halfBraiding_central_inv_f]
  refine (halfBraiding_β_hom_f hA N _).trans ?_
  change (idem hA N ⊗ₘ 𝟙 (FreeMod.of X : FreeMod A)) ≫ FreeMod.inc (β_ X N.X).inv =
    idem hA N ▷ (FreeMod.of X : FreeMod A) ≫ FreeMod.inc (β_ X N.X).inv
  rw [tensorHom_id]

end LocalMod

end TensorCat
