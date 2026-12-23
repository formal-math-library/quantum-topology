/-
Objects of the centralizer of the central functor of a separable commutative algebra are
local modules.
-/
import Canon.Lemmas.DrinfeldCenter.CentralizerForget
import Canon.Lemmas.TensorCat.FreeMod.Central
import Canon.Lemmas.TensorCat.LocalBridge.Functor
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Objects of the centralizer of the central functor are local modules

Let `A` be a commutative algebra of a braided monoidal category `C`, and let `K'` be the
centralizer, in the Drinfeld centre of the category `TensorCat.ProjMod A` of retracts of free
`A`-modules, of the image of the central functor `TensorCat.ProjMod.central A`.  The
half-braiding of an object `Z` of `K'` at a free module is the inverse of the braiding of `C`,
cut down by the idempotent `p` of the underlying retract `(X, p)` of `Z`; its naturality for
the multiplication `A ⊗ A ⟶ A`, a morphism of free modules that does not come from `C`, says
that the idempotent `X ⊗ A ⟶ X ⊗ A` of `C` given by `p` absorbs the double braiding of `X`
with `A` (`TensorCat.ProjMod.doubleBraiding_comp_undMap_of_centralizer`).  Hence the image of
that idempotent, when it exists, is a local module (`TensorCat.LocalMod.ofFreeSplit`), and for
a separable algebra the retract of a free module that it gives is `(X, p)`
(`TensorCat.LocalMod.toProjModIsoOfSplit`).  So, in an idempotent complete
category, the underlying object of every object of `K'` comes from a local module:
`TensorCat.LocalMod.exists_toProjMod_iso_of_centralizer`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj CategoryTheory.Idempotents

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

namespace FreeMod

/-! ### The double braiding of `A` with a free module -/

section Comm

variable [IsCommMonObj A]

/-- The double braiding of `A` with the free module on `X`, followed by the action of `A`, is
the exchange of the two factors `A` and the double braiding of `A` with `X`, followed by the
action. -/
theorem doubleBraiding_comp_act (X : C) :
    (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ act A X =
      (α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv ≫
        ((β_ X A).hom ≫ (β_ A X).hom) ▷ A ≫ act A X := by
  have h : (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ act A X =
      (α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv ≫
        ((β_ X A).hom ≫ (β_ A X).hom) ▷ A ≫ (α_ X A A).hom ≫ X ◁ ((β_ A A).hom ≫ μ[A]) := by
    simp only [act, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom]
    monoidal
  rw [h, IsCommMonObj.mul_comm]
  rfl

/-- Exchanging the two factors `A` by the braiding before acting does not change the action of
`A` on a free module. -/
theorem braiding_comp_act (X : C) :
    (α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv ≫ act A X = act A X := by
  simp only [act, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
    IsCommMonObj.mul_comm]

/-- Let `e` be an endomorphism of the free module `X ⊗ A` that commutes with the action of `A`
and absorbs the double braiding of `X` with `A`.  Then the action followed by `e` absorbs the
double braiding of the free module with `A`. -/
theorem doubleBraiding_comp_act_comp {X : C} {e : X ⊗ A ⟶ X ⊗ A}
    (hmod : act A X ≫ e = e ▷ A ≫ act A X)
    (hloc : (β_ X A).hom ≫ (β_ A X).hom ≫ e = e) :
    (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ act A X ≫ e = act A X ≫ e := by
  have h1 : (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ act A X ≫ e =
      ((β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ act A X) ≫ e := by
    simp only [Category.assoc]
  rw [h1, doubleBraiding_comp_act]
  simp only [Category.assoc]
  rw [hmod, ← comp_whiskerRight_assoc, Category.assoc, hloc, ← hmod]
  exact (Category.assoc _ _ _).symm.trans
    ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ e) ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (braiding_comp_act X))))))

/-- Exchanging the two factors `A` by `slide` before acting does not change the action of `A`
on a free module. -/
theorem slide_self_act (X : C) : slide A X A ≫ act A X = act A X := by
  simp only [slide, act, Category.assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp, IsCommMonObj.mul_comm']

/-- Exchanging the two factors `A`, unwinding the second around `X` and acting is unwinding
`A` around the free module on `X` and acting. -/
theorem slide_comp_doubleBraiding_inv_act (X : C) :
    slide A X A ≫ ((β_ A X).inv ≫ (β_ X A).inv) ▷ A ≫ act A X =
      (β_ A (X ⊗ A)).inv ≫ (β_ (X ⊗ A) A).inv ≫ act A X := by
  have h : (β_ A (X ⊗ A)).inv ≫ (β_ (X ⊗ A) A).inv ≫ act A X =
      slide A X A ≫ ((β_ A X).inv ≫ (β_ X A).inv) ▷ A ≫ (α_ X A A).hom ≫
        X ◁ ((β_ A A).inv ≫ μ[A]) := by
    simp only [act, slide, BraidedCategory.braiding_tensor_left_inv,
      BraidedCategory.braiding_tensor_right_inv]
    monoidal
  rw [h, IsCommMonObj.mul_comm']
  rfl

end Comm

/-! ### Naturality of the cut inverse braidings for the multiplication -/

/-- The morphism of free modules from the free module on `A` to the unit module given by the
multiplication of `A`: the morphism `A ⟶ 𝟙 ⊗ A` of `C`. -/
def mulHom (A : C) [MonObj A] : (of A : FreeMod A) ⟶ of (𝟙_ C) := ⟨(λ_ A).inv⟩

/-- The morphism of free modules from the free module on `X ⊗ A` to the free module on `X`
given by the multiplication of `A`: the identity of `X ⊗ A`. -/
def counitHom (A : C) [MonObj A] (X : C) : (of (X ⊗ A) : FreeMod A) ⟶ of X := ⟨𝟙 (X ⊗ A)⟩

variable [IsCommMonObj A]

omit [IsCommMonObj A] in
/-- Whiskering the multiplication `A ⟶ 𝟙` of free modules by `X` on the left, up to the unit
constraints. -/
theorem whiskerLeft_mulHom_comp_inc (X : C) :
    (of X : FreeMod A) ◁ mulHom A ≫ inc (β_ (𝟙_ C) X).inv = counitHom A X ≫ inc (λ_ X).inv := by
  ext
  simp only [comp_inc_hom, whiskerLeft_hom, mulHom, counitHom, tensorObj_obj,
    braiding_inv_tensorUnit_left, Category.id_comp]
  monoidal

omit [IsCommMonObj A] in
/-- Whiskering the multiplication `A ⟶ 𝟙` of free modules by `X` on the right, after the
inverse braiding of `A` with `X`: the inverse of the double braiding of `X` with `A`, up to the
unit constraints. -/
@[reassoc]
theorem inc_comp_mulHom_whiskerRight (X : C) :
    (inc (β_ A X).inv : (of X : FreeMod A) ⊗ of A ⟶ of A ⊗ of X) ≫
        mulHom A ▷ (of X : FreeMod A) =
      (⟨(β_ A X).inv ≫ (β_ X A).inv⟩ : (of (X ⊗ A) : FreeMod A) ⟶ of X) ≫ inc (λ_ X).inv := by
  ext
  simp only [inc_comp_hom, comp_inc_hom, whiskerRight_hom, mulHom, slide, tensorObj_obj,
    Category.assoc]
  monoidal

/-- **Locality from naturality.**  Let `p` be an idempotent endomorphism of the free module on
`X`.  If the inverse braidings `(β_ W X)⁻¹`, cut down by `p`, are natural in the free module
`W` for the multiplication `A ⟶ 𝟙` of free modules, then the idempotent `X ⊗ A ⟶ X ⊗ A` of
the underlying object absorbs the double braiding of `X` with `A`. -/
theorem doubleBraiding_comp_undMap {X : C} (p : (of X : FreeMod A) ⟶ of X) (hp : p ≫ p = p)
    (hK : (p ⊗ₘ mulHom A) ≫ (p ▷ (of (𝟙_ C) : FreeMod A) ≫ inc (β_ (𝟙_ C) X).inv) =
      (p ▷ (of A : FreeMod A) ≫ inc (β_ A X).inv) ≫ (mulHom A ⊗ₘ p)) :
    (β_ X A).hom ≫ (β_ A X).hom ≫ undMap p = undMap p := by
  -- the naturality square without the unit constraints
  have h1 : p ▷ (of A : FreeMod A) ≫ counitHom A X =
      (p ▷ (of A : FreeMod A) ≫
        (⟨(β_ A X).inv ≫ (β_ X A).inv⟩ : (of (X ⊗ A) : FreeMod A) ⟶ of X)) ≫ p := by
    have hL : (p ⊗ₘ mulHom A) ≫ (p ▷ (of (𝟙_ C) : FreeMod A) ≫ inc (β_ (𝟙_ C) X).inv) =
        (p ▷ (of A : FreeMod A) ≫ counitHom A X) ≫ inc (λ_ X).inv := by
      rw [tensorHom_def, Category.assoc, ← Category.assoc ((of X : FreeMod A) ◁ mulHom A),
        whisker_exchange, Category.assoc, ← Category.assoc (p ▷ (of A : FreeMod A)),
        ← comp_whiskerRight, hp, whiskerLeft_mulHom_comp_inc, Category.assoc]
    have hR : (p ▷ (of A : FreeMod A) ≫ inc (β_ A X).inv) ≫ (mulHom A ⊗ₘ p) =
        ((p ▷ (of A : FreeMod A) ≫
          (⟨(β_ A X).inv ≫ (β_ X A).inv⟩ : (of (X ⊗ A) : FreeMod A) ⟶ of X)) ≫ p) ≫
          inc (λ_ X).inv := by
      have hlam : p ≫ inc (λ_ X).inv = inc (λ_ X).inv ≫ (of (𝟙_ C) : FreeMod A) ◁ p :=
        leftUnitor_inv_naturality p
      rw [tensorHom_def, Category.assoc, inc_comp_mulHom_whiskerRight_assoc, ← hlam]
      simp only [Category.assoc]
    have hmono : Mono (inc (λ_ X).inv : (of X : FreeMod A) ⟶ of (𝟙_ C ⊗ X)) :=
      inferInstanceAs (Mono (incIso (A := A) (λ_ X)).inv)
    rw [hL, hR] at hK
    exact (cancel_mono _).1 hK
  have h2 := congrArg Hom.hom h1
  have h3 : undMap p = (β_ A X).inv ≫ (β_ X A).inv ≫ undMap p := by
    have hpp : undMap p ≫ undMap p = undMap p := by rw [← undMap_comp, hp]
    have hl : (p ▷ (of A : FreeMod A) ≫ counitHom A X).hom = undMap p := by
      change (p.hom ▷ A ≫ slide A X A) ≫ 𝟙 (X ⊗ A) ▷ A ≫ act A X = p.hom ▷ A ≫ act A X
      rw [id_whiskerRight, Category.id_comp, Category.assoc, slide_self_act]
    have hr : ((p ▷ (of A : FreeMod A) ≫
        (⟨(β_ A X).inv ≫ (β_ X A).inv⟩ : (of (X ⊗ A) : FreeMod A) ⟶ of X)) ≫ p).hom =
        (β_ A X).inv ≫ (β_ X A).inv ≫ undMap p := by
      change ((p.hom ▷ A ≫ slide A X A) ≫ ((β_ A X).inv ≫ (β_ X A).inv) ▷ A ≫ act A X) ≫
        undMap p = (β_ A X).inv ≫ (β_ X A).inv ≫ undMap p
      have hs := slide_comp_doubleBraiding_inv_act (A := A) X
      calc ((p.hom ▷ A ≫ slide A X A) ≫ ((β_ A X).inv ≫ (β_ X A).inv) ▷ A ≫ act A X) ≫ undMap p
          = p.hom ▷ A ≫ (slide A X A ≫ ((β_ A X).inv ≫ (β_ X A).inv) ▷ A ≫ act A X) ≫
              undMap p := by
            simp only [Category.assoc]
        _ = (β_ A X).inv ≫ (β_ X A).inv ≫ (p.hom ▷ A ≫ act A X) ≫ undMap p := by
            rw [hs]
            simp only [Category.assoc]
            rw [BraidedCategory.braiding_inv_naturality_left_assoc,
              BraidedCategory.braiding_inv_naturality_right_assoc]
        _ = (β_ A X).inv ≫ (β_ X A).inv ≫ undMap p := by
            change (β_ A X).inv ≫ (β_ X A).inv ≫ undMap p ≫ undMap p = _
            rw [hpp]
    exact hl.symm.trans (h2.trans hr)
  calc (β_ X A).hom ≫ (β_ A X).hom ≫ undMap p
      = (β_ X A).hom ≫ (β_ A X).hom ≫ (β_ A X).inv ≫ (β_ X A).inv ≫ undMap p := by rw [← h3]
    _ = undMap p := by simp

end FreeMod

namespace ProjMod

variable [IsCommMonObj A]

/-- **The idempotent of an object of the centralizer absorbs the double braiding.**  Let `Z` be
an object of the Drinfeld centre of the retracts of free `A`-modules that centralizes the image
of the central functor, with underlying retract `(X, p)`.  Then the idempotent `X ⊗ A ⟶ X ⊗ A`
of `C` given by `p` absorbs the double braiding of `X` with `A`. -/
theorem doubleBraiding_comp_undMap_of_centralizer {Z : DrinfeldCenter (ProjMod A)}
    (hZ : centralizer (central A).essImage Z) :
    (β_ ((DrinfeldCenter.forget (ProjMod A)).obj Z).X.obj A).hom ≫
        (β_ A ((DrinfeldCenter.forget (ProjMod A)).obj Z).X.obj).hom ≫
        FreeMod.undMap ((DrinfeldCenter.forget (ProjMod A)).obj Z).p =
      FreeMod.undMap ((DrinfeldCenter.forget (ProjMod A)).obj Z).p := by
  have hσ := (DrinfeldCenter.centralizer_essImage_iff (central A) Z).1 hZ
  have hn := DrinfeldCenter.halfBraiding_naturality Z
    ((toKaroubi (FreeMod A)).map (FreeMod.mulHom A))
  have h1 := hσ A
  have h2 := hσ (𝟙_ C)
  have hn' : (DrinfeldCenter.forget (ProjMod A)).obj Z ◁
        (toKaroubi (FreeMod A)).map (FreeMod.mulHom A) ≫
      (((central A).obj (𝟙_ C)).halfBraiding ((DrinfeldCenter.forget (ProjMod A)).obj Z)).inv =
      (((central A).obj A).halfBraiding ((DrinfeldCenter.forget (ProjMod A)).obj Z)).inv ≫
        (toKaroubi (FreeMod A)).map (FreeMod.mulHom A) ▷
          (DrinfeldCenter.forget (ProjMod A)).obj Z := by
    rw [← h1, ← h2]
    exact hn
  exact FreeMod.doubleBraiding_comp_undMap _ ((DrinfeldCenter.forget (ProjMod A)).obj Z).idem
    (congrArg Karoubi.Hom.f hn')

end ProjMod

namespace LocalMod

variable [IsCommMonObj A]

section Split

variable (X : C) {M₀ : C} (ι : M₀ ⟶ X ⊗ A) (π : X ⊗ A ⟶ M₀)

omit [BraidedCategory C] in
/-- The inclusion of a retract of a free module cut out by an idempotent that commutes with
the action of `A` commutes with the action. -/
theorem split_whiskerRight_act (hιπ : ι ≫ π = 𝟙 M₀)
    (hmod : FreeMod.act A X ≫ π ≫ ι = (π ≫ ι) ▷ A ≫ FreeMod.act A X) :
    (ι ▷ A ≫ FreeMod.act A X ≫ π) ≫ ι = ι ▷ A ≫ FreeMod.act A X := by
  rw [Category.assoc, Category.assoc, hmod, ← comp_whiskerRight_assoc, ← Category.assoc ι,
    hιπ, Category.id_comp]

omit [BraidedCategory C] in
/-- The projection onto a retract of a free module cut out by an idempotent that commutes with
the action of `A` commutes with the action. -/
theorem split_act_comp (hιπ : ι ≫ π = 𝟙 M₀)
    (hmod : FreeMod.act A X ≫ π ≫ ι = (π ≫ ι) ▷ A ≫ FreeMod.act A X) :
    π ▷ A ≫ ι ▷ A ≫ FreeMod.act A X ≫ π = FreeMod.act A X ≫ π := by
  rw [← comp_whiskerRight_assoc, ← Category.assoc, ← hmod, Category.assoc, Category.assoc, hιπ,
    Category.comp_id]

/-- **The local module cut out of a free module.**  Let `ι : M₀ ⟶ X ⊗ A` and `π : X ⊗ A ⟶ M₀`
split an idempotent `π ≫ ι` of the free module on `X` that commutes with the action of `A` and
absorbs the double braiding of `X` with `A`.  Then `M₀` is a local module, with the action
`M₀ ⊗ A ⟶ (X ⊗ A) ⊗ A ⟶ X ⊗ A ⟶ M₀`. -/
def ofFreeSplit (hιπ : ι ≫ π = 𝟙 M₀)
    (hmod : FreeMod.act A X ≫ π ≫ ι = (π ≫ ι) ▷ A ≫ FreeMod.act A X)
    (hloc : (β_ X A).hom ≫ (β_ A X).hom ≫ π ≫ ι = π ≫ ι) : LocalMod A where
  X := M₀
  act := ι ▷ A ≫ FreeMod.act A X ≫ π
  act_one := by
    rw [whisker_exchange_assoc, ← Category.assoc ((X ⊗ A) ◁ η[A]), FreeMod.whiskerLeft_one_act,
      rightUnitor_naturality_assoc, hιπ, Category.comp_id]
  act_mul := by
    have h1 : (ι ▷ A ≫ FreeMod.act A X ≫ π) ▷ A ≫ ι ▷ A ≫ FreeMod.act A X ≫ π =
        (ι ▷ A) ▷ A ≫ FreeMod.act A X ▷ A ≫ FreeMod.act A X ≫ π := by
      rw [← comp_whiskerRight_assoc, split_whiskerRight_act X ι π hιπ hmod, comp_whiskerRight,
        Category.assoc]
    rw [h1, whisker_exchange_assoc, ← Category.assoc ((X ⊗ A) ◁ μ[A]),
      FreeMod.whiskerLeft_mul_act, Category.assoc, Category.assoc,
      associator_inv_naturality_left_assoc]
  act_local := by
    have h1 : (β_ M₀ A).hom ≫ (β_ A M₀).hom ≫ ι ▷ A ≫ FreeMod.act A X ≫ π =
        ι ▷ A ≫ ((β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ FreeMod.act A X ≫ π ≫ ι) ≫ π := by
      rw [← BraidedCategory.braiding_naturality_right_assoc,
        ← BraidedCategory.braiding_naturality_left_assoc]
      simp only [Category.assoc, hιπ, Category.comp_id]
    rw [h1, FreeMod.doubleBraiding_comp_act_comp hmod hloc, Category.assoc, Category.assoc, hιπ,
      Category.comp_id]

end Split

section Separable

variable (hA : IsSeparableAlgebra A) (U : ProjMod A) (N : LocalMod A) (ι : N.X ⟶ U.X.obj ⊗ A)
  (π : U.X.obj ⊗ A ⟶ N.X)

omit [IsCommMonObj A] in
/-- **The retract of a free module given by a module that it cuts out.**  Let `(X, p)` be a
retract of a free module over a separable algebra `A`, and let `N` be a module whose
underlying object is the image of the idempotent `X ⊗ A ⟶ X ⊗ A` of `C` given by `p`, split
by `ι` and `π`, with the action `N ⊗ A ⟶ (X ⊗ A) ⊗ A ⟶ X ⊗ A ⟶ N`.  Then `N`, as a retract
of a free module, is isomorphic to `(X, p)`. -/
noncomputable def toProjModIsoOfSplit (hιπ : ι ≫ π = 𝟙 N.X) (hπι : π ≫ ι = FreeMod.undMap U.p)
    (hact : N.act = ι ▷ A ≫ FreeMod.act A U.X.obj ≫ π) : (toProjMod hA).obj N ≅ U :=
  have hmod : FreeMod.act A U.X.obj ≫ π ≫ ι = (π ≫ ι) ▷ A ≫ FreeMod.act A U.X.obj := by
    rw [hπι]
    exact FreeMod.act_comp_undMap U.p
  have h1 : N.act ≫ sec hA N = sec hA N ▷ A ≫ FreeMod.act A N.X := act_sec hA N
  have h2 : sec hA N ≫ N.act = 𝟙 N.X := sec_act hA N
  have h3 : N.act ≫ ι = ι ▷ A ≫ FreeMod.act A U.X.obj := by
    rw [hact]
    exact split_whiskerRight_act U.X.obj ι π hιπ hmod
  have h4 : (FreeMod.unit A U.X.obj ≫ π) ▷ A ≫ N.act = π := by
    rw [hact, comp_whiskerRight, Category.assoc, split_act_comp U.X.obj ι π hιπ hmod,
      FreeMod.unit_whiskerRight_act_assoc]
  { hom := ⟨(⟨ι⟩ : (FreeMod.of N.X : FreeMod A) ⟶ U.X), by
      apply FreeMod.undMap_injective
      change FreeMod.undMap (idem hA N ≫ (⟨ι⟩ : (FreeMod.of N.X : FreeMod A) ⟶ U.X) ≫ U.p) =
        ι ▷ A ≫ FreeMod.act A U.X.obj
      rw [FreeMod.undMap_comp, FreeMod.undMap_comp, ← hπι]
      change (sec hA N ▷ A ≫ FreeMod.act A N.X) ≫ (ι ▷ A ≫ FreeMod.act A U.X.obj) ≫ π ≫ ι =
        ι ▷ A ≫ FreeMod.act A U.X.obj
      rw [← h1, ← h3]
      simp only [Category.assoc]
      rw [reassoc_of% h2, reassoc_of% hιπ]⟩
    inv := lift hA (FreeMod.unit A U.X.obj ≫ π) (by
      rw [h4, ← FreeMod.unit_comp_undMap U.p, ← hπι, Category.assoc, Category.assoc, hιπ,
        Category.comp_id])
    hom_inv_id := by
      apply toProjMod_hom_ext hA
      rw [ev_comp, ev_lift]
      change ι ≫ (FreeMod.unit A U.X.obj ≫ π) ▷ A ≫ N.act = sec hA N ≫ N.act
      rw [h4, hιπ, h2]
    inv_hom_id := by
      apply Karoubi.Hom.ext
      apply FreeMod.undMap_injective
      change FreeMod.undMap ((⟨(FreeMod.unit A U.X.obj ≫ π) ≫ sec hA N⟩ :
          U.X ⟶ FreeMod.of N.X) ≫ (⟨ι⟩ : (FreeMod.of N.X : FreeMod A) ⟶ U.X)) =
        FreeMod.undMap U.p
      rw [FreeMod.undMap_comp, ← hπι]
      change (((FreeMod.unit A U.X.obj ≫ π) ≫ sec hA N) ▷ A ≫ FreeMod.act A N.X) ≫
        ι ▷ A ≫ FreeMod.act A U.X.obj = π ≫ ι
      rw [comp_whiskerRight, Category.assoc, Category.assoc, ← reassoc_of% h1, ← h3,
        reassoc_of% h2, reassoc_of% h4] }

end Separable

/-- **Objects of the centralizer of the central functor are local modules.**  Let `A` be a
separable commutative algebra of an idempotent complete braided monoidal category `C`.  The
underlying retract of a free module of every object of the Drinfeld centre of
`TensorCat.ProjMod A` that centralizes the image of the central functor is isomorphic to the
retract given by a local `A`-module. -/
theorem exists_toProjMod_iso_of_centralizer [IsIdempotentComplete C] (hA : IsSeparableAlgebra A)
    {Z : DrinfeldCenter (ProjMod A)} (hZ : centralizer (ProjMod.central A).essImage Z) :
    ∃ N : LocalMod A,
      Nonempty ((toProjMod hA).obj N ≅ (DrinfeldCenter.forget (ProjMod A)).obj Z) := by
  have hloc := ProjMod.doubleBraiding_comp_undMap_of_centralizer hZ
  have hidem : FreeMod.undMap ((DrinfeldCenter.forget (ProjMod A)).obj Z).p ≫
      FreeMod.undMap ((DrinfeldCenter.forget (ProjMod A)).obj Z).p =
      FreeMod.undMap ((DrinfeldCenter.forget (ProjMod A)).obj Z).p := by
    rw [← FreeMod.undMap_comp, ((DrinfeldCenter.forget (ProjMod A)).obj Z).idem]
  obtain ⟨M₀, ι, π, hιπ, hπι⟩ := IsIdempotentComplete.idempotents_split _ _ hidem
  have hmod : FreeMod.act A ((DrinfeldCenter.forget (ProjMod A)).obj Z).X.obj ≫ π ≫ ι =
      (π ≫ ι) ▷ A ≫ FreeMod.act A ((DrinfeldCenter.forget (ProjMod A)).obj Z).X.obj := by
    rw [hπι]
    exact FreeMod.act_comp_undMap _
  have hloc' : (β_ ((DrinfeldCenter.forget (ProjMod A)).obj Z).X.obj A).hom ≫
      (β_ A ((DrinfeldCenter.forget (ProjMod A)).obj Z).X.obj).hom ≫ π ≫ ι = π ≫ ι := by
    rw [hπι]
    exact hloc
  exact ⟨ofFreeSplit _ ι π hιπ hmod hloc',
    ⟨toProjModIsoOfSplit hA _ (ofFreeSplit _ ι π hιπ hmod hloc') ι π hιπ hπι rfl⟩⟩

end LocalMod

end TensorCat
