/-
The internal Hom of a bimodule category as a functor of two variables: functoriality in the
first variable, the right lineator, the balancing, and their compatibilities.
-/
import Canon.Lemmas.Ostrik.Lineator
import Canon.Lemmas.TensorCat.ActionCounit

/-!
# The internal Hom pairing of a bimodule category

Let `M` be a category with a left action of a monoidal category `A`, and let `ih m₁ m` be an
internal Hom from `m₁` to `m` in `A` for all objects `m₁`, `m` of `M`
(`TensorCat.InternalHom A m₁ m`, written `Hom(m₁, m)` below). The internal Hom is a functor
of two variables, contravariant in the first, and when the objects of `A` have duals it
commutes with the left action in the second variable (the lineator `TensorCat.Ostrik.tau`)
and turns the action of a dual in the first variable into a right action. When a second
monoidal category `B` acts on `M` on the right, making `M` a bimodule category, it also turns
the action of a dual in the first variable into the action in the second variable. These are
the structures of a balanced functor of bimodule categories on the pairing
`(m, m₁) ↦ Hom(m₁, m)` of `M` with its opposite category, on which `A` and `B` act through
duals; here they are stated in `M`, for arbitrary exact pairings.

## Main definitions

* `TensorCat.Ostrik.ihomPre ih h m : Hom(m₁, m) ⟶ Hom(m₁', m)` for `h : m₁' ⟶ m₁`, and the
  functor `TensorCat.Ostrik.ihomFunctor ih : M ⥤ Mᵒᵖ ⥤ A`.
* `TensorCat.Ostrik.ihomRightLineator ih a a' m₁ m : Hom(m₁, m) ⊗ a ⟶ Hom(a' ⊙ₗ m₁, m)`, for a
  left dual `a'` of `a`.
* `TensorCat.Ostrik.ihomBalancing ih b b' m₁ m : Hom(m₁, m ⊙ᵣ b) ⟶ Hom(m₁ ⊙ᵣ b', m)`, for a
  left dual `b'` of `b`.

## Main results

* Both families are isomorphisms (`isIso_ihomRightLineator`, `isIso_ihomBalancing`), because
  `Hom(m₁, m) ⊗ a` is an internal Hom from `a' ⊙ₗ m₁` to `m` (`InternalHom.tensorRight`) and
  `Hom(m₁, m ⊙ᵣ b)` is an internal Hom from `m₁ ⊙ᵣ b'` to `m` (`InternalHom.transposeRight`).
* They are natural in `m₁` and in `m`, compatible with a morphism of the acting objects and
  its mate (`_mate`), with the tensor product of exact pairings (`_tensor`: associativity of
  the lineator, pentagon of the balancing) and with the unit object (`_unit`).
* The three families `tau`, `ihomRightLineator` and `ihomBalancing` commute with each other
  (`tau_ihomPre`, `tau_ihomRightLineator`, `tau_ihomBalancing`,
  `ihomRightLineator_ihomBalancing`).

Every identity is an equality of morphisms into an internal Hom and is proved after
evaluation (`TensorCat.InternalHom.hom_ext_ev`).
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

namespace InternalHom

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M]

open MonoidalLeftAction

/-- If `X'` is a left dual of `X` and `Hom(M₁, M₂)` is an internal Hom from `M₁` to `M₂`, then
`Hom(M₁, M₂) ⊗ X` is an internal Hom from `X' ⊙ₗ M₁` to `M₂`. -/
def tensorRight {M₁ M₂ : M} (h : InternalHom A M₁ M₂) (X X' : A) [ExactPairing X' X] :
    InternalHom A (X' ⊙ₗ M₁) M₂ where
  obj := h.obj ⊗ X
  homEquiv Z := (((αₗ Z X' M₁).symm.homCongr (Iso.refl M₂)).trans
    (h.homEquiv (Z ⊗ X'))).trans (tensorRightHomEquiv Z X' X h.obj)
  homEquiv_naturality := fun {Z Z'} f g => by
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
      Category.comp_id]
    apply (tensorRightHomEquiv Z X' X h.obj).symm.injective
    rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply,
      ← h.homEquiv_naturality, whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc]

/-- The evaluation of the internal Hom `Hom(M₁, M₂) ⊗ X` from `X' ⊙ₗ M₁` to `M₂`, for a left
dual `X'` of `X`: the counit `X ⊙ₗ X' ⊙ₗ M₁ ⟶ M₁` acted on by `Hom(M₁, M₂)`, followed by the
evaluation of `Hom(M₁, M₂)`. -/
theorem tensorRight_ev {M₁ M₂ : M} (h : InternalHom A M₁ M₂) (X X' : A) [ExactPairing X' X] :
    (h.tensorRight X X').ev =
      (αₗ h.obj X (X' ⊙ₗ M₁)).hom ≫ h.obj ⊴ₗ actionLeftCounit X X' M₁ ≫ h.ev := by
  have ht : (tensorRightHomEquiv (h.obj ⊗ X) X' X h.obj).symm (𝟙 (h.obj ⊗ X)) =
      (α_ h.obj X X').hom ≫ h.obj ◁ ε_ X' X ≫ (ρ_ h.obj).hom := by
    simp [tensorRightHomEquiv]
  have ha : (α_ h.obj X X').hom ⊵ₗ M₁ = (αₗ (h.obj ⊗ X) X' M₁).hom ≫
      (αₗ h.obj X (X' ⊙ₗ M₁)).hom ≫ h.obj ⊴ₗ (αₗ X X' M₁).inv ≫
        (αₗ h.obj (X ⊗ X') M₁).inv := by
    have h2 := associator_actionHom h.obj X X' M₁
    rw [← reassoc_of% h2]
    simp
  change (αₗ (h.obj ⊗ X) X' M₁).inv ≫ (h.homEquiv ((h.obj ⊗ X) ⊗ X')).symm
    ((tensorRightHomEquiv (h.obj ⊗ X) X' X h.obj).symm (𝟙 (h.obj ⊗ X))) ≫ 𝟙 M₂ = _
  rw [Category.comp_id, InternalHom.homEquiv_symm_apply, ht, comp_actionHomLeft,
    comp_actionHomLeft, ha, whiskerLeft_actionHomLeft, rightUnitor_actionHom,
    actionLeftCounit_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_comp]

section Transpose

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M]

/-- If `b'` is a left dual of `b`, an internal Hom from `M₁` to `M₂ ⊙ᵣ b` is an internal Hom
from `M₁ ⊙ᵣ b'` to `M₂`. -/
def transposeRight {M₁ M₂ : M} (b b' : B) [ExactPairing b' b]
    (h : InternalHom A M₁ (M₂ ⊙ᵣ b)) : InternalHom A (M₁ ⊙ᵣ b') M₂ where
  obj := h.obj
  homEquiv Z := (((BimoduleCategory.middleAssocIso Z M₁ b').symm.homCongr (Iso.refl M₂)).trans
    (actionRightHomEquiv b b' (Z ⊙ₗ M₁) M₂)).trans (h.homEquiv Z)
  homEquiv_naturality := fun {Z Z'} f g => by
    have hn : (BimoduleCategory.middleAssocIso Z M₁ b').hom ≫ f ⊵ₗ (M₁ ⊙ᵣ b') ≫ g =
        (f ⊵ₗ M₁) ⊵ᵣ b' ≫ (BimoduleCategory.middleAssocIso Z' M₁ b').hom ≫ g := by
      have h' := BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 M₁) (𝟙 b')
      simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
        MonoidalRightAction.id_actionHomLeft] at h'
      rw [← reassoc_of% h']
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
      Category.comp_id]
    rw [hn, actionRightHomEquiv_naturality, h.homEquiv_naturality]

/-- The evaluation of the internal Hom `Hom(M₁, M₂ ⊙ᵣ b)` from `M₁ ⊙ᵣ b'` to `M₂`, for a left
dual `b'` of `b`: the evaluation of `Hom(M₁, M₂ ⊙ᵣ b)` acted on by `b'`, followed by the counit
`(M₂ ⊙ᵣ b) ⊙ᵣ b' ⟶ M₂`. -/
theorem transposeRight_ev {M₁ M₂ : M} (b b' : B) [ExactPairing b' b]
    (h : InternalHom A M₁ (M₂ ⊙ᵣ b)) :
    (h.transposeRight b b').ev = (BimoduleCategory.middleAssocIso h.obj M₁ b').inv ≫
      h.ev ⊵ᵣ b' ≫ actionRightCounit b b' M₂ := by
  change (BimoduleCategory.middleAssocIso h.obj M₁ b').inv ≫
    (actionRightHomEquiv b b' (h.obj ⊙ₗ M₁) M₂).symm ((h.homEquiv h.obj).symm (𝟙 h.obj)) ≫
      𝟙 M₂ = _
  rw [Category.comp_id, actionRightHomEquiv_symm_apply]
  rfl

end Transpose

end InternalHom

namespace Ostrik

section Pre

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

open MonoidalLeftAction

/-- The morphism `Hom(m₁, m) ⟶ Hom(m₁', m)` induced by `h : m₁' ⟶ m₁`: the one whose
evaluation is the evaluation of `Hom(m₁, m)` after `h`. -/
def ihomPre {m₁ m₁' : M} (h : m₁' ⟶ m₁) (m : M) : (ih m₁ m).obj ⟶ (ih m₁' m).obj :=
  (ih m₁' m).homEquiv _ ((ih m₁ m).obj ⊴ₗ h ≫ (ih m₁ m).ev)

/-- The evaluation of the morphism induced by `h` on the first variable. -/
@[reassoc]
theorem ihomPre_ev {m₁ m₁' : M} (h : m₁' ⟶ m₁) (m : M) :
    ihomPre ih h m ⊵ₗ m₁' ≫ (ih m₁' m).ev = (ih m₁ m).obj ⊴ₗ h ≫ (ih m₁ m).ev :=
  InternalHom.homEquiv_actionHomLeft_comp_ev _ _

/-- The morphism induced by an identity on the first variable is the identity. -/
theorem ihomPre_id (m₁ m : M) : ihomPre ih (𝟙 m₁) m = 𝟙 (ih m₁ m).obj := by
  apply (ih m₁ m).hom_ext_ev
  rw [ihomPre_ev, actionHomRight_id, Category.id_comp, id_actionHomLeft, Category.id_comp]

/-- The morphism induced by a composite on the first variable is the composite of the induced
morphisms, in the opposite order. -/
theorem ihomPre_comp {m₁ m₂ m₃ : M} (h : m₃ ⟶ m₂) (h' : m₂ ⟶ m₁) (m : M) :
    ihomPre ih (h ≫ h') m = ihomPre ih h' m ≫ ihomPre ih h m := by
  apply (ih m₃ m).hom_ext_ev
  rw [ihomPre_ev, comp_actionHomLeft, Category.assoc, ihomPre_ev, ← action_exchange_assoc,
    ihomPre_ev, actionHomRight_comp, Category.assoc]

/-- The morphisms induced on the two variables of the internal Hom commute. -/
theorem ihomPre_ihomMap {m₁ m₁' : M} (h : m₁' ⟶ m₁) {m m' : M} (f : m ⟶ m') :
    ihomPre ih h m ≫ ihomMap (ih m₁') f = ihomMap (ih m₁) f ≫ ihomPre ih h m' := by
  apply (ih m₁' m').hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, ihomPre_ev_assoc, comp_actionHomLeft,
    Category.assoc, ihomPre_ev, ← action_exchange_assoc, ihomMap_ev]

/-- The internal Hom as a functor of two variables, `m ↦ m₁ ↦ Hom(m₁, m)`, contravariant in
`m₁`, for a choice `ih` of internal Homs. -/
def ihomFunctor : M ⥤ Mᵒᵖ ⥤ A where
  obj m :=
    { obj := fun n => (ih n.unop m).obj
      map := fun g => ihomPre ih g.unop m
      map_id := fun n => ihomPre_id ih n.unop m
      map_comp := fun f g => ihomPre_comp ih g.unop f.unop m }
  map f :=
    { app := fun n => ihomMap (ih n.unop) f
      naturality := fun _ _ g => ihomPre_ihomMap ih g.unop f }
  map_id m := by
    ext n
    exact ihomMap_id (ih n.unop) m
  map_comp f g := by
    ext n
    exact ihomMap_comp (ih n.unop) f g

/-- The lineator of the internal Hom functor is natural in the first variable of the internal
Hom. -/
theorem tau_ihomPre (X : A) {m₁ m₁' : M} (h : m₁' ⟶ m₁) (m : M) :
    X ◁ ihomPre ih h m ≫ tau (ih m₁') X m = tau (ih m₁) X m ≫ ihomPre ih h (X ⊙ₗ m) := by
  apply (ih m₁' (X ⊙ₗ m)).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, tau_ev, comp_actionHomLeft, Category.assoc,
    ihomPre_ev, ← action_exchange_assoc, tau_ev, whiskerLeft_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp, ihomPre_ev,
    actionHomRight_comp, tensor_actionHomRight, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]

end Pre

section PreLinear

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [ActionLinear k A M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

include k in
/-- The morphism induced on the first variable of the internal Hom is additive in the inducing
morphism, when the action is bilinear. -/
theorem ihomPre_add {m₁ m₁' : M} (h h' : m₁' ⟶ m₁) (m : M) :
    ihomPre ih (h + h') m = ihomPre ih h m + ihomPre ih h' m := by
  change (ih m₁' m).homEquiv _ ((ih m₁ m).obj ⊴ₗ (h + h') ≫ (ih m₁ m).ev) =
    (ih m₁' m).homEquiv _ ((ih m₁ m).obj ⊴ₗ h ≫ (ih m₁ m).ev) +
      (ih m₁' m).homEquiv _ ((ih m₁ m).obj ⊴ₗ h' ≫ (ih m₁ m).ev)
  rw [ActionLinear.actionHomRight_add (k := k), Preadditive.add_comp]
  exact InternalHom.homEquiv_add _
    (fun a b => ActionLinear.add_actionHomLeft (k := k) a b m₁') _ _

/-- The morphism induced on the first variable of the internal Hom is linear in the inducing
morphism, when the action is bilinear. -/
theorem ihomPre_smul (r : k) {m₁ m₁' : M} (h : m₁' ⟶ m₁) (m : M) :
    ihomPre ih (r • h) m = r • ihomPre ih h m := by
  change (ih m₁' m).homEquiv _ ((ih m₁ m).obj ⊴ₗ (r • h) ≫ (ih m₁ m).ev) =
    r • (ih m₁' m).homEquiv _ ((ih m₁ m).obj ⊴ₗ h ≫ (ih m₁ m).ev)
  rw [ActionLinear.actionHomRight_smul (k := k), Linear.smul_comp]
  exact InternalHom.homEquiv_smul _
    (fun r _ _ a => ActionLinear.smul_actionHomLeft (k := k) r a m₁') _ _

end PreLinear

section RightLineator

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

open MonoidalLeftAction

/-- The right lineator of the internal Hom in its first variable, for a left dual `a'` of
`a`: the morphism `Hom(m₁, m) ⊗ a ⟶ Hom(a' ⊙ₗ m₁, m)` whose evaluation is the counit
`a ⊙ₗ a' ⊙ₗ m₁ ⟶ m₁` acted on by `Hom(m₁, m)`, followed by the evaluation of `Hom(m₁, m)`. -/
def ihomRightLineator (a a' : A) [ExactPairing a' a] (m₁ m : M) :
    (ih m₁ m).obj ⊗ a ⟶ (ih (a' ⊙ₗ m₁) m).obj :=
  (ih (a' ⊙ₗ m₁) m).homEquiv _ ((αₗ (ih m₁ m).obj a (a' ⊙ₗ m₁)).hom ≫
    (ih m₁ m).obj ⊴ₗ actionLeftCounit a a' m₁ ≫ (ih m₁ m).ev)

/-- The evaluation of the right lineator of the internal Hom. -/
@[reassoc]
theorem ihomRightLineator_ev (a a' : A) [ExactPairing a' a] (m₁ m : M) :
    ihomRightLineator ih a a' m₁ m ⊵ₗ (a' ⊙ₗ m₁) ≫ (ih (a' ⊙ₗ m₁) m).ev =
      (αₗ (ih m₁ m).obj a (a' ⊙ₗ m₁)).hom ≫ (ih m₁ m).obj ⊴ₗ actionLeftCounit a a' m₁ ≫
        (ih m₁ m).ev :=
  InternalHom.homEquiv_actionHomLeft_comp_ev _ _

/-- The right lineator of the internal Hom is an isomorphism. -/
theorem isIso_ihomRightLineator (a a' : A) [ExactPairing a' a] (m₁ m : M) :
    IsIso (ihomRightLineator ih a a' m₁ m) := by
  obtain ⟨i, hi, -⟩ := InternalHom.existsUnique_iso_ev ((ih m₁ m).tensorRight a a')
    (ih (a' ⊙ₗ m₁) m)
  have : ihomRightLineator ih a a' m₁ m = i.hom := by
    apply (ih (a' ⊙ₗ m₁) m).hom_ext_ev
    exact (ihomRightLineator_ev ih a a' m₁ m).trans
      (((ih m₁ m).tensorRight_ev a a').symm.trans hi.symm)
  rw [this]
  exact i.isIso_hom

/-- The right lineator of the internal Hom is natural in the second variable. -/
theorem ihomRightLineator_ihomMap (a a' : A) [ExactPairing a' a] (m₁ : M) {m m' : M}
    (f : m ⟶ m') :
    ihomMap (ih m₁) f ▷ a ≫ ihomRightLineator ih a a' m₁ m' =
      ihomRightLineator ih a a' m₁ m ≫ ihomMap (ih (a' ⊙ₗ m₁)) f := by
  apply (ih (a' ⊙ₗ m₁) m').hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomRightLineator_ev, comp_actionHomLeft,
    Category.assoc, ihomMap_ev, ihomRightLineator_ev_assoc, whiskerRight_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc, ihomMap_ev]

/-- The right lineator of the internal Hom is natural in the first variable. -/
theorem ihomRightLineator_ihomPre (a a' : A) [ExactPairing a' a] {m₁ m₁' : M} (h : m₁' ⟶ m₁)
    (m : M) :
    ihomPre ih h m ▷ a ≫ ihomRightLineator ih a a' m₁' m =
      ihomRightLineator ih a a' m₁ m ≫ ihomPre ih (a' ⊴ₗ h) m := by
  apply (ih (a' ⊙ₗ m₁') m).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomRightLineator_ev, comp_actionHomLeft,
    Category.assoc, ihomPre_ev, ← action_exchange_assoc, ihomRightLineator_ev,
    whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← action_exchange_assoc, ihomPre_ev, tensor_actionHomRight, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc,
    actionLeftCounit_naturality]

/-- The right lineators of the internal Hom for two objects and their duals are intertwined
by a morphism `g : a ⟶ c` and a morphism `g' : c' ⟶ a'` of the duals that is its mate. -/
theorem ihomRightLineator_mate {a a' c c' : A} [ExactPairing a' a] [ExactPairing c' c]
    (g : a ⟶ c) (g' : c' ⟶ a') (h : a ◁ g' ≫ ε_ a' a = g ▷ c' ≫ ε_ c' c) (m₁ m : M) :
    (ih m₁ m).obj ◁ g ≫ ihomRightLineator ih c c' m₁ m =
      ihomRightLineator ih a a' m₁ m ≫ ihomPre ih (g' ⊵ₗ m₁) m := by
  apply (ih (c' ⊙ₗ m₁) m).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomRightLineator_ev, comp_actionHomLeft,
    Category.assoc, ihomPre_ev, ← action_exchange_assoc, ihomRightLineator_ev,
    whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, actionLeftCounit_mate g g' h]

/-- The right lineator of the internal Hom is compatible with the associativity constraints:
for the tensor product of two objects, with the tensor product of the duals as its dual, it
is the composite of the two right lineators. -/
theorem ihomRightLineator_tensor (a a' c c' : A) [ExactPairing a' a] [ExactPairing c' c]
    (m₁ m : M) :
    ihomRightLineator ih (a ⊗ c) (c' ⊗ a') m₁ m ≫ ihomPre ih (αₗ c' a' m₁).inv m =
      (α_ (ih m₁ m).obj a c).inv ≫ ihomRightLineator ih a a' m₁ m ▷ c ≫
        ihomRightLineator ih c c' (a' ⊙ₗ m₁) m := by
  apply (ih (c' ⊙ₗ a' ⊙ₗ m₁) m).hom_ext_ev
  have ha : (α_ (ih m₁ m).obj a c).inv ⊵ₗ (c' ⊙ₗ a' ⊙ₗ m₁) =
      (αₗ (ih m₁ m).obj (a ⊗ c) (c' ⊙ₗ a' ⊙ₗ m₁)).hom ≫
        (ih m₁ m).obj ⊴ₗ (αₗ a c (c' ⊙ₗ a' ⊙ₗ m₁)).hom ≫
          (αₗ (ih m₁ m).obj a (c ⊙ₗ c' ⊙ₗ a' ⊙ₗ m₁)).inv ≫
            (αₗ ((ih m₁ m).obj ⊗ a) c (c' ⊙ₗ a' ⊙ₗ m₁)).inv := by
    have h2 := associator_actionHom (ih m₁ m).obj a c (c' ⊙ₗ a' ⊙ₗ m₁)
    rw [← cancel_epi ((α_ (ih m₁ m).obj a c).hom ⊵ₗ (c' ⊙ₗ a' ⊙ₗ m₁)), hom_inv_actionHomLeft,
      reassoc_of% h2]
    simp
  rw [comp_actionHomLeft, Category.assoc, ihomPre_ev, ← action_exchange_assoc,
    ihomRightLineator_ev, tensor_actionHomRight, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc,
    actionLeftCounit_tensor, comp_actionHomLeft, comp_actionHomLeft, Category.assoc,
    Category.assoc, ihomRightLineator_ev, whiskerRight_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc, ihomRightLineator_ev, ha]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensor_actionHomRight, actionHomRight_comp]

/-- The right lineator of the internal Hom is compatible with the unit constraints: for the
unit object, which is its own dual, it is the right unitor. -/
theorem ihomRightLineator_unit (m₁ m : M) :
    ihomRightLineator ih (𝟙_ A) (𝟙_ A) m₁ m ≫ ihomPre ih (λₗ m₁).inv m =
      (ρ_ (ih m₁ m).obj).hom := by
  apply (ih m₁ m).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomPre_ev, ← action_exchange_assoc,
    ihomRightLineator_ev, tensor_actionHomRight, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc,
    actionLeftCounit_unit, rightUnitor_actionHom, Category.assoc]

/-- The left and the right lineators of the internal Hom commute with each other. -/
theorem tau_ihomRightLineator (X a a' : A) [ExactPairing a' a] (m₁ m : M) :
    (α_ X (ih m₁ m).obj a).inv ≫ tau (ih m₁) X m ▷ a ≫ ihomRightLineator ih a a' m₁ (X ⊙ₗ m) =
      X ◁ ihomRightLineator ih a a' m₁ m ≫ tau (ih (a' ⊙ₗ m₁)) X m := by
  apply (ih (a' ⊙ₗ m₁) (X ⊙ₗ m)).hom_ext_ev
  have ha : (α_ X (ih m₁ m).obj a).inv ⊵ₗ (a' ⊙ₗ m₁) =
      (αₗ X ((ih m₁ m).obj ⊗ a) (a' ⊙ₗ m₁)).hom ≫
        X ⊴ₗ (αₗ (ih m₁ m).obj a (a' ⊙ₗ m₁)).hom ≫
          (αₗ X (ih m₁ m).obj (a ⊙ₗ a' ⊙ₗ m₁)).inv ≫
            (αₗ (X ⊗ (ih m₁ m).obj) a (a' ⊙ₗ m₁)).inv := by
    have h2 := associator_actionHom X (ih m₁ m).obj a (a' ⊙ₗ m₁)
    rw [← cancel_epi ((α_ X (ih m₁ m).obj a).hom ⊵ₗ (a' ⊙ₗ m₁)), hom_inv_actionHomLeft,
      reassoc_of% h2]
    simp
  have lhs : ((α_ X (ih m₁ m).obj a).inv ≫ tau (ih m₁) X m ▷ a ≫
      ihomRightLineator ih a a' m₁ (X ⊙ₗ m)) ⊵ₗ (a' ⊙ₗ m₁) ≫ (ih (a' ⊙ₗ m₁) (X ⊙ₗ m)).ev =
      (αₗ X ((ih m₁ m).obj ⊗ a) (a' ⊙ₗ m₁)).hom ≫
        X ⊴ₗ ((αₗ (ih m₁ m).obj a (a' ⊙ₗ m₁)).hom ≫
          (ih m₁ m).obj ⊴ₗ actionLeftCounit a a' m₁ ≫ (ih m₁ m).ev) := by
    rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc,
      ihomRightLineator_ev, whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← action_exchange_assoc, tau_ev, ha]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, tensor_actionHomRight,
      actionHomRight_comp]
  rw [lhs, comp_actionHomLeft, Category.assoc, tau_ev, whiskerLeft_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp,
    ihomRightLineator_ev]

end RightLineator

section Balancing

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

open MonoidalLeftAction

/-- The balancing of the internal Hom, for a left dual `b'` of `b`: the morphism
`Hom(m₁, m ⊙ᵣ b) ⟶ Hom(m₁ ⊙ᵣ b', m)` whose evaluation is the evaluation of
`Hom(m₁, m ⊙ᵣ b)` acted on by `b'`, followed by the counit `(m ⊙ᵣ b) ⊙ᵣ b' ⟶ m`. -/
def ihomBalancing (b b' : B) [ExactPairing b' b] (m₁ m : M) :
    (ih m₁ (m ⊙ᵣ b)).obj ⟶ (ih (m₁ ⊙ᵣ b') m).obj :=
  (ih (m₁ ⊙ᵣ b') m).homEquiv _
    ((BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ b)).obj m₁ b').inv ≫
      (ih m₁ (m ⊙ᵣ b)).ev ⊵ᵣ b' ≫ actionRightCounit b b' m)

/-- The evaluation of the balancing of the internal Hom. -/
@[reassoc]
theorem ihomBalancing_ev (b b' : B) [ExactPairing b' b] (m₁ m : M) :
    ihomBalancing ih b b' m₁ m ⊵ₗ (m₁ ⊙ᵣ b') ≫ (ih (m₁ ⊙ᵣ b') m).ev =
      (BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ b)).obj m₁ b').inv ≫
        (ih m₁ (m ⊙ᵣ b)).ev ⊵ᵣ b' ≫ actionRightCounit b b' m :=
  InternalHom.homEquiv_actionHomLeft_comp_ev _ _

/-- The balancing of the internal Hom is an isomorphism. -/
theorem isIso_ihomBalancing (b b' : B) [ExactPairing b' b] (m₁ m : M) :
    IsIso (ihomBalancing ih b b' m₁ m) := by
  obtain ⟨i, hi, -⟩ := InternalHom.existsUnique_iso_ev ((ih m₁ (m ⊙ᵣ b)).transposeRight b b')
    (ih (m₁ ⊙ᵣ b') m)
  have : ihomBalancing ih b b' m₁ m = i.hom := by
    apply (ih (m₁ ⊙ᵣ b') m).hom_ext_ev
    exact (ihomBalancing_ev ih b b' m₁ m).trans
      (((ih m₁ (m ⊙ᵣ b)).transposeRight_ev b b').symm.trans hi.symm)
  rw [this]
  exact i.isIso_hom

/-- The balancing of the internal Hom is natural in the second variable. -/
@[reassoc]
theorem ihomBalancing_ihomMap (b b' : B) [ExactPairing b' b] (m₁ : M) {m m' : M}
    (f : m ⟶ m') :
    ihomMap (ih m₁) (f ⊵ᵣ b) ≫ ihomBalancing ih b b' m₁ m' =
      ihomBalancing ih b b' m₁ m ≫ ihomMap (ih (m₁ ⊙ᵣ b')) f := by
  apply (ih (m₁ ⊙ᵣ b') m').hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomBalancing_ev,
    BimoduleCategory.actionHomLeft_middleAssocIso_inv_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, ihomMap_ev,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, actionRightCounit_naturality,
    comp_actionHomLeft, Category.assoc, ihomMap_ev, ihomBalancing_ev_assoc]

/-- The balancing of the internal Hom is natural in the first variable. -/
theorem ihomBalancing_ihomPre (b b' : B) [ExactPairing b' b] {m₁ m₁' : M} (h : m₁' ⟶ m₁)
    (m : M) :
    ihomPre ih h (m ⊙ᵣ b) ≫ ihomBalancing ih b b' m₁' m =
      ihomBalancing ih b b' m₁ m ≫ ihomPre ih (h ⊵ᵣ b') m := by
  apply (ih (m₁' ⊙ᵣ b') m).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomBalancing_ev,
    BimoduleCategory.actionHomLeft_middleAssocIso_inv_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, ihomPre_ev,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, comp_actionHomLeft,
    Category.assoc, ihomPre_ev, ← action_exchange_assoc, ihomBalancing_ev,
    BimoduleCategory.actionHomRight_middleAssocIso_inv_assoc]

/-- The balancings of the internal Hom for two objects and their duals are intertwined by a
morphism `g : b ⟶ c` and a morphism `g' : c' ⟶ b'` of the duals that is its mate. -/
@[reassoc]
theorem ihomBalancing_mate {b b' c c' : B} [ExactPairing b' b] [ExactPairing c' c]
    (g : b ⟶ c) (g' : c' ⟶ b') (h : b ◁ g' ≫ ε_ b' b = g ▷ c' ≫ ε_ c' c) (m₁ m : M) :
    ihomMap (ih m₁) (m ⊴ᵣ g) ≫ ihomBalancing ih c c' m₁ m =
      ihomBalancing ih b b' m₁ m ≫ ihomPre ih (m₁ ⊴ᵣ g') m := by
  apply (ih (m₁ ⊙ᵣ c') m).hom_ext_ev
  rw [comp_actionHomLeft, Category.assoc, ihomBalancing_ev,
    BimoduleCategory.actionHomLeft_middleAssocIso_inv_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, ihomMap_ev,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, actionRightCounit_mate g g' h,
    comp_actionHomLeft, Category.assoc, ihomPre_ev, ← action_exchange_assoc, ihomBalancing_ev,
    BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv_assoc,
    MonoidalRightAction.action_exchange_assoc]

/-- The balancing of the internal Hom is compatible with the associativity constraints: for
the tensor product of two objects, with the tensor product of the duals as its dual, it is
the composite of the two balancings. -/
theorem ihomBalancing_tensor (b b' c c' : B) [ExactPairing b' b] [ExactPairing c' c]
    (m₁ m : M) :
    ihomMap (ih m₁) (αᵣ m b c).hom ≫ ihomBalancing ih c c' m₁ (m ⊙ᵣ b) ≫
        ihomBalancing ih b b' (m₁ ⊙ᵣ c') m =
      ihomBalancing ih (b ⊗ c) (c' ⊗ b') m₁ m ≫ ihomPre ih (αᵣ m₁ c' b').inv m := by
  apply (ih ((m₁ ⊙ᵣ c') ⊙ᵣ b') m).hom_ext_ev
  have hp : (ih m₁ (m ⊙ᵣ (b ⊗ c))).obj ⊴ₗ (αᵣ m₁ c' b').inv ≫
      (BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ (b ⊗ c))).obj m₁ (c' ⊗ b')).inv =
      (BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ (b ⊗ c))).obj (m₁ ⊙ᵣ c') b').inv ≫
        (BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ (b ⊗ c))).obj m₁ c').inv ⊵ᵣ b' ≫
          (αᵣ ((ih m₁ (m ⊙ᵣ (b ⊗ c))).obj ⊙ₗ m₁) c' b').inv := by
    have h := BimoduleCategory.pentagon_right (ih m₁ (m ⊙ᵣ (b ⊗ c))).obj m₁ c' b'
    rw [Iso.eq_inv_comp, ← cancel_mono (αᵣ ((ih m₁ (m ⊙ᵣ (b ⊗ c))).obj ⊙ₗ m₁) c' b').hom,
      ← cancel_epi ((BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ (b ⊗ c))).obj m₁ c').hom ⊵ᵣ
        b')]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← cancel_epi (αᵣ ((ih m₁ (m ⊙ᵣ (b ⊗ c))).obj ⊙ₗ m₁) c' b').hom, ← reassoc_of% h]
    simp
  have lhs : (ihomMap (ih m₁) (αᵣ m b c).hom ≫ ihomBalancing ih c c' m₁ (m ⊙ᵣ b)) ⊵ₗ
      (m₁ ⊙ᵣ c') ≫ (ih (m₁ ⊙ᵣ c') (m ⊙ᵣ b)).ev =
      (BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ (b ⊗ c))).obj m₁ c').inv ≫
        (ih m₁ (m ⊙ᵣ (b ⊗ c))).ev ⊵ᵣ c' ≫ (αᵣ m b c).hom ⊵ᵣ c' ≫
          actionRightCounit c c' (m ⊙ᵣ b) := by
    rw [comp_actionHomLeft, Category.assoc, ihomBalancing_ev,
      BimoduleCategory.actionHomLeft_middleAssocIso_inv_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, ihomMap_ev,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← Category.assoc, comp_actionHomLeft, Category.assoc, ihomBalancing_ev,
    BimoduleCategory.actionHomLeft_middleAssocIso_inv_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, lhs, comp_actionHomLeft, Category.assoc,
    ihomPre_ev, ← action_exchange_assoc, ihomBalancing_ev, reassoc_of% hp,
    MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, actionRightCounit_tensor]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]

/-- The balancing of the internal Hom is compatible with the unit constraints: for the unit
object, which is its own dual, it is induced by the right unitors. -/
theorem ihomBalancing_unit (m₁ m : M) :
    ihomBalancing ih (𝟙_ B) (𝟙_ B) m₁ m ≫ ihomPre ih (ρᵣ m₁).inv m =
      ihomMap (ih m₁) (ρᵣ m).hom := by
  apply (ih m₁ m).hom_ext_ev
  have ht : (ih m₁ (m ⊙ᵣ 𝟙_ B)).obj ⊴ₗ (ρᵣ m₁).inv ≫
      (BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ 𝟙_ B)).obj m₁ (𝟙_ B)).inv =
      (ρᵣ ((ih m₁ (m ⊙ᵣ 𝟙_ B)).obj ⊙ₗ m₁)).inv := by
    rw [Iso.comp_inv_eq, Iso.eq_inv_comp, ← BimoduleCategory.triangle_right, Category.assoc,
      ← actionHomRight_comp, Iso.hom_inv_id, actionHomRight_id, Category.comp_id]
  rw [comp_actionHomLeft, Category.assoc, ihomPre_ev, ← action_exchange_assoc,
    ihomBalancing_ev, reassoc_of% ht, MonoidalRightAction.actionUnitIso_inv_naturality_assoc,
    actionRightCounit_unit, ihomMap_ev]

/-- The left lineator and the balancing of the internal Hom commute with each other, up to
the middle associator. -/
theorem tau_ihomBalancing (X : A) (b b' : B) [ExactPairing b' b] (m₁ m : M) :
    X ◁ ihomBalancing ih b b' m₁ m ≫ tau (ih (m₁ ⊙ᵣ b')) X m =
      tau (ih m₁) X (m ⊙ᵣ b) ≫
        ihomMap (ih m₁) (BimoduleCategory.middleAssocIso X m b).inv ≫
          ihomBalancing ih b b' m₁ (X ⊙ₗ m) := by
  apply (ih (m₁ ⊙ᵣ b') (X ⊙ₗ m)).hom_ext_ev
  have hp : (BimoduleCategory.middleAssocIso (X ⊗ (ih m₁ (m ⊙ᵣ b)).obj) m₁ b').inv ≫
      (αₗ X (ih m₁ (m ⊙ᵣ b)).obj m₁).hom ⊵ᵣ b' =
      (αₗ X (ih m₁ (m ⊙ᵣ b)).obj (m₁ ⊙ᵣ b')).hom ≫
        X ⊴ₗ (BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ b)).obj m₁ b').inv ≫
          (BimoduleCategory.middleAssocIso X ((ih m₁ (m ⊙ᵣ b)).obj ⊙ₗ m₁) b').inv := by
    have h := BimoduleCategory.pentagon_left X (ih m₁ (m ⊙ᵣ b)).obj m₁ b'
    rw [Iso.inv_comp_eq, ← reassoc_of% h]
    simp
  have rhs : (tau (ih m₁) X (m ⊙ᵣ b) ≫
      ihomMap (ih m₁) (BimoduleCategory.middleAssocIso X m b).inv) ⊵ₗ m₁ ≫
        (ih m₁ ((X ⊙ₗ m) ⊙ᵣ b)).ev =
      (αₗ X (ih m₁ (m ⊙ᵣ b)).obj m₁).hom ≫ X ⊴ₗ (ih m₁ (m ⊙ᵣ b)).ev ≫
        (BimoduleCategory.middleAssocIso X m b).inv := by
    rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, tau_ev_assoc]
  rw [comp_actionHomLeft, Category.assoc, tau_ev, whiskerLeft_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp, ihomBalancing_ev,
    ← Category.assoc (tau (ih m₁) X (m ⊙ᵣ b)), comp_actionHomLeft, Category.assoc,
    ihomBalancing_ev, BimoduleCategory.actionHomLeft_middleAssocIso_inv_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, rhs,
    MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, Category.assoc, reassoc_of% hp,
    ← BimoduleCategory.actionHomRight_middleAssocIso_inv_assoc, actionRightCounit_actionObj,
    actionHomRight_comp, actionHomRight_comp]

/-- The right lineator and the balancing of the internal Hom commute with each other, up to
the middle associator. -/
theorem ihomRightLineator_ihomBalancing (b b' : B) [ExactPairing b' b] (c c' : A)
    [ExactPairing c' c] (m₁ m : M) :
    ihomBalancing ih b b' m₁ m ▷ c ≫ ihomRightLineator ih c c' (m₁ ⊙ᵣ b') m ≫
        ihomPre ih (BimoduleCategory.middleAssocIso c' m₁ b').hom m =
      ihomRightLineator ih c c' m₁ (m ⊙ᵣ b) ≫ ihomBalancing ih b b' (c' ⊙ₗ m₁) m := by
  apply (ih ((c' ⊙ₗ m₁) ⊙ᵣ b') m).hom_ext_ev
  have hp : (BimoduleCategory.middleAssocIso ((ih m₁ (m ⊙ᵣ b)).obj ⊗ c) (c' ⊙ₗ m₁) b').inv ≫
      (αₗ (ih m₁ (m ⊙ᵣ b)).obj c (c' ⊙ₗ m₁)).hom ⊵ᵣ b' =
      (αₗ (ih m₁ (m ⊙ᵣ b)).obj c ((c' ⊙ₗ m₁) ⊙ᵣ b')).hom ≫
        (ih m₁ (m ⊙ᵣ b)).obj ⊴ₗ (BimoduleCategory.middleAssocIso c (c' ⊙ₗ m₁) b').inv ≫
          (BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ b)).obj (c ⊙ₗ c' ⊙ₗ m₁) b').inv := by
    have h := BimoduleCategory.pentagon_left (ih m₁ (m ⊙ᵣ b)).obj c (c' ⊙ₗ m₁) b'
    rw [Iso.inv_comp_eq, ← reassoc_of% h]
    simp
  have lhs : (ihomBalancing ih b b' m₁ m ▷ c ≫ ihomRightLineator ih c c' (m₁ ⊙ᵣ b') m ≫
      ihomPre ih (BimoduleCategory.middleAssocIso c' m₁ b').hom m) ⊵ₗ ((c' ⊙ₗ m₁) ⊙ᵣ b') ≫
        (ih ((c' ⊙ₗ m₁) ⊙ᵣ b') m).ev =
      (αₗ (ih m₁ (m ⊙ᵣ b)).obj c ((c' ⊙ₗ m₁) ⊙ᵣ b')).hom ≫
        (ih m₁ (m ⊙ᵣ b)).obj ⊴ₗ (c ⊴ₗ (BimoduleCategory.middleAssocIso c' m₁ b').hom ≫
          actionLeftCounit c c' (m₁ ⊙ᵣ b')) ≫
          (BimoduleCategory.middleAssocIso (ih m₁ (m ⊙ᵣ b)).obj m₁ b').inv ≫
            (ih m₁ (m ⊙ᵣ b)).ev ⊵ᵣ b' ≫ actionRightCounit b b' m := by
    rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, ihomPre_ev,
      ← action_exchange_assoc, ihomRightLineator_ev, ← action_exchange_assoc,
      whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← action_exchange_assoc, ihomBalancing_ev, tensor_actionHomRight, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_comp, Category.assoc]
  rw [lhs, comp_actionHomLeft, Category.assoc, ihomBalancing_ev,
    BimoduleCategory.actionHomLeft_middleAssocIso_inv_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, ihomRightLineator_ev,
    MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, Category.assoc, reassoc_of% hp,
    ← BimoduleCategory.actionHomRight_middleAssocIso_inv_assoc, actionLeftCounit_actionObj,
    actionHomRight_comp, Category.assoc]

end Balancing

end Ostrik

end TensorCat
