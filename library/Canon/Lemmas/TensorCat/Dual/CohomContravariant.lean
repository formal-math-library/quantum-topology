/-
The internal co-Homs of a bimodule category in their contravariant variable: the
isomorphisms `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` and `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` for left duals
`b'` of `b` and `a'` of `a`.
-/
import Canon.Lemmas.TensorCat.ActionUnit
import Canon.Lemmas.TensorCat.Dual.CoHom

/-!
# The internal co-Hom in the contravariant variable

Let `M` be a category with a right action of a monoidal category `B`, and let `ch` be a
choice of internal co-Homs `⟨X, Y⟩` (`TensorCat.CoHom`), so that the morphisms
`⟨X, Y⟩ ⟶ Z` of `B` are the morphisms `Y ⟶ X ⊙ᵣ Z` of `M`. Moving an object with a dual
across the co-Hom gives two families of isomorphisms in the first variable.

## Main definitions

* `TensorCat.CoHom.uniqueIso`: the isomorphism between two internal co-Homs from `X` to `Y`.
* `TensorCat.CoHom.tensorLeft`: `b ⊗ ⟨X, Y⟩` is an internal co-Hom from `X ⊙ᵣ b'` to `Y`, for
  a left dual `b'` of `b`; `TensorCat.CoHom.leftLineator ch X Y b b'` is the resulting
  isomorphism `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩`.
* `TensorCat.CoHom.actLeft`: in a bimodule category, `⟨X, a ⊙ₗ Y⟩` is an internal co-Hom from
  `a' ⊙ₗ X` to `Y`, for a left dual `a'` of `a`; `TensorCat.CoHom.balancing ch X Y a a'` is
  the resulting isomorphism `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩`.

## Main results

* `coev_leftLineator_hom`, `coev_balancing_hom`: the two isomorphisms are characterised by
  what they do to the coevaluation.
* `map_leftLineator_hom`, `map_balancing_hom`: they are natural in `X` and `Y`.
* `leftLineator_hom_mate`, `balancing_hom_mate`: they are compatible with a morphism of the
  acting object and its mate, so they do not depend on the choice of the dual.
* `leftLineator_hom_tensor`, `leftLineator_hom_unit`, `balancing_hom_tensor`,
  `balancing_hom_unit`: they are compatible with the tensor product of exact pairings and
  with the exact pairing of the unit object with itself.
* `balancing_hom_leftLineator_hom`: the two families commute with each other, up to the
  middle associator of the bimodule category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v u v₁ u₁ v₂ u₂

namespace CoHom

section LeftLineator

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The isomorphism between the objects of two internal co-Homs from `X` to `Y`: the one
that carries the first coevaluation to the second. -/
def uniqueIso {X Y : M} (h h' : CoHom B X Y) : h.obj ≅ h'.obj where
  hom := h.homEquiv _ h'.coev
  inv := h'.homEquiv _ h.coev
  hom_inv_id := by
    apply h.hom_ext_coev
    rw [MonoidalRightAction.actionHomRight_comp, coev_comp_homEquiv_assoc, coev_comp_homEquiv,
      MonoidalRightAction.actionHomRight_id, Category.comp_id]
  inv_hom_id := by
    apply h'.hom_ext_coev
    rw [MonoidalRightAction.actionHomRight_comp, coev_comp_homEquiv_assoc, coev_comp_homEquiv,
      MonoidalRightAction.actionHomRight_id, Category.comp_id]

/-- The isomorphism between two internal co-Homs carries the first coevaluation to the
second. -/
@[reassoc]
theorem coev_uniqueIso_hom {X Y : M} (h h' : CoHom B X Y) :
    h.coev ≫ X ⊴ᵣ (uniqueIso h h').hom = h'.coev :=
  coev_comp_homEquiv h h'.coev

/-- If `b'` is a left dual of `b` and `⟨X, Y⟩` is an internal co-Hom from `X` to `Y`, then
`b ⊗ ⟨X, Y⟩` is an internal co-Hom from `X ⊙ᵣ b'` to `Y`. -/
def tensorLeft {X Y : M} (h : CoHom B X Y) (b b' : B) [ExactPairing b' b] :
    CoHom B (X ⊙ᵣ b') Y where
  obj := b ⊗ h.obj
  homEquiv Z := (((Iso.refl Y).homCongr (αᵣ X b' Z).symm).trans (h.homEquiv (b' ⊗ Z))).trans
    (tensorLeftHomEquiv h.obj b' b Z).symm
  homEquiv_naturality := fun {Z Z'} g f => by
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Iso.symm_hom]
    apply (tensorLeftHomEquiv h.obj b' b Z').injective
    rw [Equiv.apply_symm_apply, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply,
      ← h.homEquiv_naturality]
    congr 1
    simp

/-- The coevaluation of `b ⊗ ⟨X, Y⟩`, as an internal co-Hom from `X ⊙ᵣ b'` to `Y`: the
coevaluation of `⟨X, Y⟩` followed by the unit of the adjunction between acting by `b'` and
acting by `b`. -/
theorem tensorLeft_coev {X Y : M} (h : CoHom B X Y) (b b' : B) [ExactPairing b' b] :
    (h.tensorLeft b b').coev = h.coev ≫ actionRightCoev b b' X h.obj := by
  change ((Iso.refl Y).homCongr (αᵣ X b' (b ⊗ h.obj)).symm).symm
    ((h.homEquiv (b' ⊗ (b ⊗ h.obj))).symm
      (tensorLeftHomEquiv h.obj b' b (b ⊗ h.obj) (𝟙 _))) = _
  rw [homEquiv_symm_apply, actionRightCoev_eq]
  simp [tensorLeftHomEquiv]

variable (ch : ∀ X Y : M, CoHom B X Y)

/-- The isomorphism `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` for a left dual `b'` of `b`: both objects
are internal co-Homs from `X ⊙ᵣ b'` to `Y`. -/
def leftLineator (X Y : M) (b b' : B) [ExactPairing b' b] :
    (ch (X ⊙ᵣ b') Y).obj ≅ b ⊗ (ch X Y).obj :=
  uniqueIso (ch (X ⊙ᵣ b') Y) ((ch X Y).tensorLeft b b')

/-- The isomorphism `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` carries the coevaluation of `⟨X ⊙ᵣ b', Y⟩`
to the coevaluation of `⟨X, Y⟩` followed by the unit of the adjunction between acting by
`b'` and acting by `b`. -/
@[reassoc]
theorem coev_leftLineator_hom (X Y : M) (b b' : B) [ExactPairing b' b] :
    (ch (X ⊙ᵣ b') Y).coev ≫ (X ⊙ᵣ b') ⊴ᵣ (leftLineator ch X Y b b').hom =
      (ch X Y).coev ≫ actionRightCoev b b' X (ch X Y).obj :=
  (coev_uniqueIso_hom _ _).trans (tensorLeft_coev _ b b')

/-- The isomorphisms `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` are natural in `X` and `Y`. -/
@[reassoc]
theorem map_leftLineator_hom {X X' Y Y' : M} (g : X ⟶ X') (f : Y ⟶ Y') (b b' : B)
    [ExactPairing b' b] :
    map ch (g ⊵ᵣ b') f ≫ (leftLineator ch X Y' b b').hom =
      (leftLineator ch X' Y b b').hom ≫ b ◁ map ch g f := by
  apply (ch (X' ⊙ᵣ b') Y).hom_ext_coev
  rw [MonoidalRightAction.actionHomRight_comp, coev_map_assoc,
    ← MonoidalRightAction.action_exchange, coev_leftLineator_hom_assoc,
    MonoidalRightAction.actionHomRight_comp, coev_leftLineator_hom_assoc,
    ← actionRightCoev_naturality_right, coev_map_assoc, actionRightCoev_naturality_left]

/-- The isomorphisms `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` for two exact pairings `(b', b)` and
`(d', d)` are related by a morphism `f : b ⟶ d` and its mate `f' : d' ⟶ b'`. -/
@[reassoc]
theorem leftLineator_hom_mate (X Y : M) {b b' d d' : B} [ExactPairing b' b]
    [ExactPairing d' d] (f : b ⟶ d) (f' : d' ⟶ b')
    (hf : η_ d' d ≫ f' ▷ d = η_ b' b ≫ b' ◁ f) :
    map ch (X ⊴ᵣ f') (𝟙 Y) ≫ (leftLineator ch X Y d d').hom =
      (leftLineator ch X Y b b').hom ≫ f ▷ (ch X Y).obj := by
  apply (ch (X ⊙ᵣ b') Y).hom_ext_coev
  rw [MonoidalRightAction.actionHomRight_comp, coev_map_id_right_assoc,
    ← MonoidalRightAction.action_exchange, coev_leftLineator_hom_assoc,
    MonoidalRightAction.actionHomRight_comp, coev_leftLineator_hom_assoc,
    actionRightCoev_mate f f' hf]

/-- The isomorphism `⟨X ⊙ᵣ (d' ⊗ b'), Y⟩ ≅ (b ⊗ d) ⊗ ⟨X, Y⟩` for the tensor product of two
exact pairings is the composite of the isomorphisms for the two pairings. -/
theorem leftLineator_hom_tensor (X Y : M) (b b' d d' : B) [ExactPairing b' b]
    [ExactPairing d' d] :
    (leftLineator ch X Y (b ⊗ d) (d' ⊗ b')).hom ≫ (α_ b d (ch X Y).obj).hom =
      map ch (αᵣ X d' b').inv (𝟙 Y) ≫ (leftLineator ch (X ⊙ᵣ d') Y b b').hom ≫
        b ◁ (leftLineator ch X Y d d').hom := by
  apply (ch (X ⊙ᵣ (d' ⊗ b')) Y).hom_ext_coev
  rw [MonoidalRightAction.actionHomRight_comp, coev_leftLineator_hom_assoc,
    actionRightCoev_tensor, MonoidalRightAction.actionHomRight_comp,
    coev_map_id_right_assoc, ← MonoidalRightAction.action_exchange,
    MonoidalRightAction.actionHomRight_comp, Category.assoc, coev_leftLineator_hom_assoc,
    ← actionRightCoev_naturality_right_assoc, coev_leftLineator_hom_assoc]

/-- The isomorphism `⟨X ⊙ᵣ 𝟙, Y⟩ ≅ 𝟙 ⊗ ⟨X, Y⟩` for the exact pairing of the unit object
with itself is induced by the unit isomorphism of the action. -/
theorem leftLineator_hom_unit (X Y : M) :
    (leftLineator ch X Y (𝟙_ B) (𝟙_ B)).hom ≫ (λ_ (ch X Y).obj).hom =
      map ch (ρᵣ X).inv (𝟙 Y) := by
  apply (ch (X ⊙ᵣ 𝟙_ B) Y).hom_ext_coev
  rw [MonoidalRightAction.actionHomRight_comp, coev_leftLineator_hom_assoc,
    actionRightCoev_unit, coev_map_id_right]

end LeftLineator

section Balancing

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M]

/-- If `a'` is a left dual of `a` and `⟨X, a ⊙ₗ Y⟩` is an internal co-Hom from `X` to
`a ⊙ₗ Y` in a bimodule category, then it is an internal co-Hom from `a' ⊙ₗ X` to `Y`. -/
def actLeft {X Y : M} (a a' : A) [ExactPairing a' a] (h : CoHom B X (a ⊙ₗ Y)) :
    CoHom B (a' ⊙ₗ X) Y where
  obj := h.obj
  homEquiv Z := (((Iso.refl Y).homCongr (BimoduleCategory.middleAssocIso a' X Z)).trans
    (InternalHom.actionHomEquiv a' a Y (X ⊙ᵣ Z)).symm).trans (h.homEquiv Z)
  homEquiv_naturality := fun {Z Z'} g f => by
    have hm : (a' ⊙ₗ X) ⊴ᵣ f ≫ (BimoduleCategory.middleAssocIso a' X Z').hom =
        (BimoduleCategory.middleAssocIso a' X Z).hom ≫ a' ⊴ₗ (X ⊴ᵣ f) := by
      simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a') (𝟙 X) f
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Category.assoc]
    rw [hm, ← h.homEquiv_naturality, ← Category.assoc, InternalHom.actionHomEquiv_symm_comp]

/-- The coevaluation of `⟨X, a ⊙ₗ Y⟩`, as an internal co-Hom from `a' ⊙ₗ X` to `Y`: the
unit of the adjunction between acting by `a` and acting by `a'`, followed by the
coevaluation of `⟨X, a ⊙ₗ Y⟩` acted on by `a'`. -/
theorem actLeft_coev {X Y : M} (a a' : A) [ExactPairing a' a] (h : CoHom B X (a ⊙ₗ Y)) :
    (h.actLeft a a').coev =
      actionLeftUnit a a' Y ≫ a' ⊴ₗ h.coev ≫
        (BimoduleCategory.middleAssocIso a' X h.obj).inv := by
  change ((Iso.refl Y).homCongr (BimoduleCategory.middleAssocIso a' X h.obj)).symm
    (InternalHom.actionHomEquiv a' a Y (X ⊙ᵣ h.obj) ((h.homEquiv h.obj).symm (𝟙 _))) = _
  rw [homEquiv_symm_apply, InternalHom.actionHomEquiv_apply]
  simp

variable (ch : ∀ X Y : M, CoHom B X Y)

/-- The isomorphism `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` for a left dual `a'` of `a`: both objects
are internal co-Homs from `a' ⊙ₗ X` to `Y`. -/
def balancing (X Y : M) (a a' : A) [ExactPairing a' a] :
    (ch (a' ⊙ₗ X) Y).obj ≅ (ch X (a ⊙ₗ Y)).obj :=
  uniqueIso (ch (a' ⊙ₗ X) Y) ((ch X (a ⊙ₗ Y)).actLeft a a')

/-- The isomorphism `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` carries the coevaluation of
`⟨a' ⊙ₗ X, Y⟩` to the unit of the adjunction between acting by `a` and acting by `a'`,
followed by the coevaluation of `⟨X, a ⊙ₗ Y⟩` acted on by `a'`. -/
@[reassoc]
theorem coev_balancing_hom (X Y : M) (a a' : A) [ExactPairing a' a] :
    (ch (a' ⊙ₗ X) Y).coev ≫ (a' ⊙ₗ X) ⊴ᵣ (balancing ch X Y a a').hom =
      actionLeftUnit a a' Y ≫ a' ⊴ₗ (ch X (a ⊙ₗ Y)).coev ≫
        (BimoduleCategory.middleAssocIso a' X (ch X (a ⊙ₗ Y)).obj).inv :=
  (coev_uniqueIso_hom _ _).trans (actLeft_coev a a' _)

/-- The isomorphisms `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` are natural in `X` and `Y`. -/
@[reassoc]
theorem map_balancing_hom {X X' Y Y' : M} (g : X ⟶ X') (f : Y ⟶ Y') (a a' : A)
    [ExactPairing a' a] :
    map ch (a' ⊴ₗ g) f ≫ (balancing ch X Y' a a').hom =
      (balancing ch X' Y a a').hom ≫ map ch g (a ⊴ₗ f) := by
  apply (ch (a' ⊙ₗ X') Y).hom_ext_coev
  rw [MonoidalRightAction.actionHomRight_comp, coev_map_assoc,
    ← MonoidalRightAction.action_exchange, coev_balancing_hom_assoc,
    MonoidalRightAction.actionHomRight_comp, coev_balancing_hom_assoc,
    ← BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, coev_map]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [← actionLeftUnit_naturality_assoc, BimoduleCategory.actionHomRight_middleAssocIso_inv]

/-- The isomorphisms `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` for two exact pairings `(a', a)` and
`(c', c)` are related by a morphism `f : a ⟶ c` and its mate `f' : c' ⟶ a'`. -/
@[reassoc]
theorem balancing_hom_mate (X Y : M) {a a' c c' : A} [ExactPairing a' a] [ExactPairing c' c]
    (f : a ⟶ c) (f' : c' ⟶ a') (hf : η_ c' c ≫ f' ▷ c = η_ a' a ≫ a' ◁ f) :
    map ch (f' ⊵ₗ X) (𝟙 Y) ≫ (balancing ch X Y c c').hom =
      (balancing ch X Y a a').hom ≫ map ch (𝟙 X) (f ⊵ₗ Y) := by
  apply (ch (a' ⊙ₗ X) Y).hom_ext_coev
  rw [MonoidalRightAction.actionHomRight_comp, coev_map_id_right_assoc,
    ← MonoidalRightAction.action_exchange, coev_balancing_hom_assoc,
    MonoidalRightAction.actionHomRight_comp, coev_balancing_hom_assoc,
    ← BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv,
    ← MonoidalLeftAction.actionHomRight_comp_assoc,
    coev_map_id_left, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    actionLeftUnit_mate_assoc f f' hf, ← MonoidalLeftAction.action_exchange_assoc,
    BimoduleCategory.actionHomLeft_middleAssocIso_inv]

/-- The isomorphism `⟨(c' ⊗ a') ⊙ₗ X, Y⟩ ≅ ⟨X, (a ⊗ c) ⊙ₗ Y⟩` for the tensor product of two
exact pairings is the composite of the isomorphisms for the two pairings. -/
theorem balancing_hom_tensor (X Y : M) (a a' c c' : A) [ExactPairing a' a]
    [ExactPairing c' c] :
    map ch (αₗ c' a' X).inv (𝟙 Y) ≫ (balancing ch (a' ⊙ₗ X) Y c c').hom ≫
        (balancing ch X (c ⊙ₗ Y) a a').hom =
      (balancing ch X Y (a ⊗ c) (c' ⊗ a')).hom ≫ map ch (𝟙 X) (αₗ a c Y).hom := by
  apply (ch ((c' ⊗ a') ⊙ₗ X) Y).hom_ext_coev
  have hp : ∀ p : B, c' ⊴ₗ (BimoduleCategory.middleAssocIso a' X p).inv ≫
      (BimoduleCategory.middleAssocIso c' (a' ⊙ₗ X) p).inv ≫ (αₗ c' a' X).inv ⊵ᵣ p =
        (αₗ c' a' (X ⊙ᵣ p)).inv ≫ (BimoduleCategory.middleAssocIso (c' ⊗ a') X p).inv := by
    intro p
    rw [← cancel_epi ((BimoduleCategory.middleAssocIso (c' ⊗ a') X p).hom ≫
      (αₗ c' a' (X ⊙ᵣ p)).hom)]
    conv_lhs => rw [← BimoduleCategory.pentagon_left]
    simp
  rw [MonoidalRightAction.actionHomRight_comp, coev_map_id_right_assoc,
    ← MonoidalRightAction.action_exchange, MonoidalRightAction.actionHomRight_comp,
    Category.assoc, coev_balancing_hom_assoc,
    ← BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, coev_balancing_hom,
    MonoidalRightAction.actionHomRight_comp, coev_balancing_hom_assoc,
    ← BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv,
    ← MonoidalLeftAction.actionHomRight_comp_assoc,
    coev_map_id_left, actionLeftUnit_tensor]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [hp, MonoidalLeftAction.actionHomRight_inv_hom_assoc,
    MonoidalLeftAction.tensor_actionHomRight]
  simp

/-- The isomorphism `⟨𝟙 ⊙ₗ X, Y⟩ ≅ ⟨X, 𝟙 ⊙ₗ Y⟩` for the exact pairing of the unit object
with itself is induced by the unit isomorphisms of the action. -/
theorem balancing_hom_unit (X Y : M) :
    (balancing ch X Y (𝟙_ A) (𝟙_ A)).hom ≫ map ch (𝟙 X) (λₗ Y).hom =
      map ch (λₗ X).inv (𝟙 Y) := by
  apply (ch (𝟙_ A ⊙ₗ X) Y).hom_ext_coev
  have ht : (λₗ (X ⊙ᵣ (ch X Y).obj)).inv ≫
      (BimoduleCategory.middleAssocIso (𝟙_ A) X (ch X Y).obj).inv =
        (λₗ X).inv ⊵ᵣ (ch X Y).obj := by
    rw [← cancel_mono ((BimoduleCategory.middleAssocIso (𝟙_ A) X (ch X Y).obj).hom ≫
      (λₗ (X ⊙ᵣ (ch X Y).obj)).hom)]
    conv_rhs => rw [BimoduleCategory.triangle_left]
    simp
  rw [MonoidalRightAction.actionHomRight_comp, coev_balancing_hom_assoc,
    ← BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv,
    ← MonoidalLeftAction.actionHomRight_comp_assoc,
    coev_map_id_left, actionLeftUnit_unit, coev_map_id_right]
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
  rw [MonoidalLeftAction.actionUnitIso_inv_naturality_assoc, Iso.inv_hom_id_assoc,
    MonoidalLeftAction.actionUnitIso_inv_naturality_assoc, ht]

/-- The isomorphisms `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` and `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` commute
with each other, up to the middle associator. -/
theorem balancing_hom_leftLineator_hom (X Y : M) (a a' : A) [ExactPairing a' a] (b b' : B)
    [ExactPairing b' b] :
    (balancing ch (X ⊙ᵣ b') Y a a').hom ≫ (leftLineator ch X (a ⊙ₗ Y) b b').hom =
      map ch (BimoduleCategory.middleAssocIso a' X b').hom (𝟙 Y) ≫
        (leftLineator ch (a' ⊙ₗ X) Y b b').hom ≫ b ◁ (balancing ch X Y a a').hom := by
  apply (ch (a' ⊙ₗ X ⊙ᵣ b') Y).hom_ext_coev
  rw [MonoidalRightAction.actionHomRight_comp, coev_balancing_hom_assoc,
    ← BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv,
    ← MonoidalLeftAction.actionHomRight_comp_assoc,
    coev_leftLineator_hom, MonoidalRightAction.actionHomRight_comp,
    coev_map_id_right_assoc, ← MonoidalRightAction.action_exchange,
    MonoidalRightAction.actionHomRight_comp, Category.assoc, coev_leftLineator_hom_assoc,
    ← actionRightCoev_naturality_right_assoc, coev_balancing_hom_assoc,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc, actionRightCoev_actionObj]

end Balancing

end CoHom

end TensorCat
