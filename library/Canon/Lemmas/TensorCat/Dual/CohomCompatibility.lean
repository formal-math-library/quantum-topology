/-
The internal co-Hom of a bimodule category: compatibility of the isomorphisms of its two
variables, and exactness.
-/
import Canon.Lemmas.TensorCat.ActionCounit
import Canon.Lemmas.TensorCat.Dual.CohomContravariant
import Canon.Lemmas.TensorCat.Dual.CohomCovariant
import Canon.TensorCat.LinearFunctor

/-!
# Compatibilities of the internal co-Hom pairing

Let `M` be a bimodule category, with a left action of `A` and a right action of `B`, and let
`ch` be a choice of internal co-Homs `⟨X, Y⟩` in `B` (`TensorCat.CoHom`). In the second
variable there are the morphisms `TensorCat.CoHom.sigma : ⟨X, Y ⊙ᵣ c⟩ ⟶ ⟨X, Y⟩ ⊗ c`; in the
first variable there are the isomorphisms `TensorCat.CoHom.leftLineator` from
`⟨X ⊙ᵣ b', Y⟩` to `b ⊗ ⟨X, Y⟩` and `TensorCat.CoHom.balancing` from `⟨a' ⊙ₗ X, Y⟩` to
`⟨X, a ⊙ₗ Y⟩`, for left duals `b'` of `b` and `a'` of `a`.

* `TensorCat.CoHom.leftLineator_hom_sigma`: the isomorphisms `leftLineator` commute with
  `sigma`, up to the associator of `B`.
* `TensorCat.CoHom.balancing_hom_sigma`: the isomorphisms `balancing` commute with `sigma`,
  up to the middle associator of `M`.
* `TensorCat.CoHom.preservesFiniteColimits_functor_flip_obj`: when the objects of `B` have
  left duals, the functor `X ↦ ⟨X, Y⟩` on `Mᵒᵖ` preserves finite colimits, since the morphisms
  `⟨X, Y⟩ ⟶ b` are the morphisms `Y ⟶ X ⊙ᵣ b` (`TensorCat.CoHom.homNatIso`) and acting on
  the right by `b` preserves finite limits.
* `TensorCat.CoHom.isRightExactBilinear_functor`: hence the functor `(X, Y) ↦ ⟨X, Y⟩` on
  `Mᵒᵖ × M` is right exact and linear in each variable.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- The pentagon of the middle associator and the associator of the right action, for the
inverse isomorphisms. -/
theorem BimoduleCategory.actionAssocIso_inv_middleAssocIso_inv {A B : Type u} [Category.{v} A]
    [MonoidalCategory A] [Category.{v} B] [MonoidalCategory B] {M : Type u} [Category.{v} M]
    [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M] (a : A) (m : M)
    (d d' : B) :
    a ⊴ₗ (αᵣ m d d').inv ≫ (BimoduleCategory.middleAssocIso a m (d ⊗ d')).inv =
      (BimoduleCategory.middleAssocIso a (m ⊙ᵣ d) d').inv ≫
        (BimoduleCategory.middleAssocIso a m d).inv ⊵ᵣ d' ≫ (αᵣ (a ⊙ₗ m) d d').inv := by
  have hp := BimoduleCategory.pentagon_right a m d d'
  rw [← cancel_epi (a ⊴ₗ (αᵣ m d d').hom),
    ← cancel_epi (BimoduleCategory.middleAssocIso a m (d ⊗ d')).hom,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
    MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id,
    reassoc_of% hp, Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.id_comp, Iso.hom_inv_id]

/-- The unit of acting on the left by an object and its dual commutes with the right
action, up to the middle associators. -/
theorem actionLeftUnit_actionObj {A B : Type u} [Category.{v} A] [MonoidalCategory A]
    [Category.{v} B] [MonoidalCategory B] {M : Type u} [Category.{v} M]
    [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M] (a a' : A)
    [ExactPairing a' a] (y : M) (c : B) :
    actionLeftUnit a a' (y ⊙ᵣ c) ≫ a' ⊴ₗ (BimoduleCategory.middleAssocIso a y c).inv =
      actionLeftUnit a a' y ⊵ᵣ c ≫ (BimoduleCategory.middleAssocIso a' (a ⊙ₗ y) c).hom := by
  have h₁ : (λₗ y).inv ⊵ᵣ c ≫ (BimoduleCategory.middleAssocIso (𝟙_ A) y c).hom =
      (λₗ (y ⊙ᵣ c)).inv := by
    rw [← cancel_mono (λₗ (y ⊙ᵣ c)).hom, Category.assoc, BimoduleCategory.triangle_left,
      ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft, Iso.inv_hom_id]
  have h₂ : (η_ a' a ⊵ₗ y) ⊵ᵣ c ≫ (BimoduleCategory.middleAssocIso (a' ⊗ a) y c).hom =
      (BimoduleCategory.middleAssocIso (𝟙_ A) y c).hom ≫ η_ a' a ⊵ₗ (y ⊙ᵣ c) := by
    simpa using BimoduleCategory.middleAssocIso_hom_naturality (η_ a' a) (𝟙 y) (𝟙 c)
  have h₃ : (αₗ a' a y).hom ⊵ᵣ c ≫ (BimoduleCategory.middleAssocIso a' (a ⊙ₗ y) c).hom =
      (BimoduleCategory.middleAssocIso (a' ⊗ a) y c).hom ≫ (αₗ a' a (y ⊙ᵣ c)).hom ≫
        a' ⊴ₗ (BimoduleCategory.middleAssocIso a y c).inv := by
    have hp := BimoduleCategory.pentagon_left a' a y c
    rw [← reassoc_of% hp, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  simp only [actionLeftUnit_eq, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [h₃, reassoc_of% h₂, reassoc_of% h₁]

namespace CoHom

section Compatibility

variable {A B : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] {M : Type u} [Category.{v} M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [BimoduleCategory A B M] (ch : ∀ X Y : M, CoHom B X Y)

/-- The isomorphisms `⟨X ⊙ᵣ b', Y⟩ ≅ b ⊗ ⟨X, Y⟩` of the first variable of the internal
co-Hom commute with the morphisms `⟨X, Y ⊙ᵣ c⟩ ⟶ ⟨X, Y⟩ ⊗ c` of its second variable, up to
the associator. -/
theorem leftLineator_hom_sigma (X Y : M) (b b' : B) [ExactPairing b' b] (c : B) :
    (leftLineator ch X (Y ⊙ᵣ c) b b').hom ≫ b ◁ sigma ch X Y c =
      sigma ch (X ⊙ᵣ b') Y c ≫ (leftLineator ch X Y b b').hom ▷ c ≫
        (α_ b (ch X Y).obj c).hom := by
  apply (ch (X ⊙ᵣ b') (Y ⊙ᵣ c)).hom_ext_coev
  have eL : (ch (X ⊙ᵣ b') (Y ⊙ᵣ c)).coev ≫
      (X ⊙ᵣ b') ⊴ᵣ ((leftLineator ch X (Y ⊙ᵣ c) b b').hom ≫ b ◁ sigma ch X Y c) =
      (ch X Y).coev ⊵ᵣ c ≫ (actionRightUnit b b' X ⊵ᵣ (ch X Y).obj) ⊵ᵣ c ≫
        (αᵣ ((X ⊙ᵣ b') ⊙ᵣ b) (ch X Y).obj c).inv ≫
          (αᵣ (X ⊙ᵣ b') b ((ch X Y).obj ⊗ c)).inv := by
    have e₁ : (αᵣ (X ⊙ᵣ b') b (ch X (Y ⊙ᵣ c)).obj).inv ≫
        (X ⊙ᵣ b') ⊴ᵣ (b ◁ sigma ch X Y c) =
        ((X ⊙ᵣ b') ⊙ᵣ b) ⊴ᵣ sigma ch X Y c ≫ (αᵣ (X ⊙ᵣ b') b ((ch X Y).obj ⊗ c)).inv := by
      rw [MonoidalRightAction.whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
    have e₂ : actionRightUnit b b' X ⊵ᵣ (ch X (Y ⊙ᵣ c)).obj ≫
        ((X ⊙ᵣ b') ⊙ᵣ b) ⊴ᵣ sigma ch X Y c =
        X ⊴ᵣ sigma ch X Y c ≫ actionRightUnit b b' X ⊵ᵣ ((ch X Y).obj ⊗ c) :=
      (MonoidalRightAction.action_exchange _ _).symm
    rw [MonoidalRightAction.actionHomRight_comp, coev_leftLineator_hom_assoc]
    unfold actionRightCoev
    rw [Category.assoc, e₁, reassoc_of% e₂, coev_sigma_assoc,
      MonoidalRightAction.actionHomLeft_tensor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have eR : (ch (X ⊙ᵣ b') (Y ⊙ᵣ c)).coev ≫
      (X ⊙ᵣ b') ⊴ᵣ (sigma ch (X ⊙ᵣ b') Y c ≫ (leftLineator ch X Y b b').hom ▷ c ≫
        (α_ b (ch X Y).obj c).hom) =
      (ch X Y).coev ⊵ᵣ c ≫ (actionRightUnit b b' X ⊵ᵣ (ch X Y).obj) ⊵ᵣ c ≫
        (αᵣ (X ⊙ᵣ b') b (ch X Y).obj).inv ⊵ᵣ c ≫
          (αᵣ (X ⊙ᵣ b') (b ⊗ (ch X Y).obj) c).inv ≫
            (X ⊙ᵣ b') ⊴ᵣ (α_ b (ch X Y).obj c).hom := by
    rw [MonoidalRightAction.actionHomRight_comp, coev_sigma_assoc,
      MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_whiskerRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, coev_leftLineator_hom]
    unfold actionRightCoev
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  have eP : (αᵣ ((X ⊙ᵣ b') ⊙ᵣ b) (ch X Y).obj c).inv ≫
      (αᵣ (X ⊙ᵣ b') b ((ch X Y).obj ⊗ c)).inv =
      (αᵣ (X ⊙ᵣ b') b (ch X Y).obj).inv ⊵ᵣ c ≫
        (αᵣ (X ⊙ᵣ b') (b ⊗ (ch X Y).obj) c).inv ≫
          (X ⊙ᵣ b') ⊴ᵣ (α_ b (ch X Y).obj c).hom := by
    have hp := MonoidalRightAction.actionHom_associator b (ch X Y).obj c (X ⊙ᵣ b')
    rw [← cancel_mono ((αᵣ (X ⊙ᵣ b') b ((ch X Y).obj ⊗ c)).hom ≫
      (αᵣ ((X ⊙ᵣ b') ⊙ᵣ b) (ch X Y).obj c).hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rw [hp, Iso.inv_hom_id_assoc, ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft]
  rw [eL, eR, eP]

/-- The isomorphisms `⟨a' ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩` of the internal co-Hom commute with the
morphisms `⟨X, Y ⊙ᵣ c⟩ ⟶ ⟨X, Y⟩ ⊗ c` of its second variable, up to the middle
associator. -/
theorem balancing_hom_sigma (X Y : M) (a a' : A) [ExactPairing a' a] (c : B) :
    (balancing ch X (Y ⊙ᵣ c) a a').hom ≫
        map ch (𝟙 X) (BimoduleCategory.middleAssocIso a Y c).inv ≫ sigma ch X (a ⊙ₗ Y) c =
      sigma ch (a' ⊙ₗ X) Y c ≫ (balancing ch X Y a a').hom ▷ c := by
  apply (ch (a' ⊙ₗ X) (Y ⊙ᵣ c)).hom_ext_coev
  have eL : (ch (a' ⊙ₗ X) (Y ⊙ᵣ c)).coev ≫
      (a' ⊙ₗ X) ⊴ᵣ ((balancing ch X (Y ⊙ᵣ c) a a').hom ≫
        map ch (𝟙 X) (BimoduleCategory.middleAssocIso a Y c).inv ≫ sigma ch X (a ⊙ₗ Y) c) =
      actionLeftUnit a a' Y ⊵ᵣ c ≫ (BimoduleCategory.middleAssocIso a' (a ⊙ₗ Y) c).hom ≫
        a' ⊴ₗ ((ch X (a ⊙ₗ Y)).coev ⊵ᵣ c) ≫ a' ⊴ₗ (αᵣ X (ch X (a ⊙ₗ Y)).obj c).inv ≫
          (BimoduleCategory.middleAssocIso a' X ((ch X (a ⊙ₗ Y)).obj ⊗ c)).inv := by
    have e₁ := BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv a' X
      (map ch (𝟙 X) (BimoduleCategory.middleAssocIso a Y c).inv ≫ sigma ch X (a ⊙ₗ Y) c)
    have e₂ : (ch X (a ⊙ₗ (Y ⊙ᵣ c))).coev ≫
        X ⊴ᵣ (map ch (𝟙 X) (BimoduleCategory.middleAssocIso a Y c).inv ≫
          sigma ch X (a ⊙ₗ Y) c) =
        (BimoduleCategory.middleAssocIso a Y c).inv ≫ (ch X (a ⊙ₗ Y)).coev ⊵ᵣ c ≫
          (αᵣ X (ch X (a ⊙ₗ Y)).obj c).inv := by
      rw [MonoidalRightAction.actionHomRight_comp, coev_map_id_left_assoc, coev_sigma]
    rw [MonoidalRightAction.actionHomRight_comp, coev_balancing_hom_assoc, ← e₁,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, e₂]
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [reassoc_of% actionLeftUnit_actionObj a a' Y c]
  have eR : (ch (a' ⊙ₗ X) (Y ⊙ᵣ c)).coev ≫
      (a' ⊙ₗ X) ⊴ᵣ (sigma ch (a' ⊙ₗ X) Y c ≫ (balancing ch X Y a a').hom ▷ c) =
      actionLeftUnit a a' Y ⊵ᵣ c ≫ (a' ⊴ₗ (ch X (a ⊙ₗ Y)).coev) ⊵ᵣ c ≫
        (BimoduleCategory.middleAssocIso a' X (ch X (a ⊙ₗ Y)).obj).inv ⊵ᵣ c ≫
          (αᵣ (a' ⊙ₗ X) (ch X (a ⊙ₗ Y)).obj c).inv := by
    rw [MonoidalRightAction.actionHomRight_comp, coev_sigma_assoc,
      MonoidalRightAction.actionHomRight_whiskerRight]
    simp only [Iso.inv_hom_id_assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, coev_balancing_hom]
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  have e₃ : (BimoduleCategory.middleAssocIso a' (a ⊙ₗ Y) c).hom ≫
      a' ⊴ₗ ((ch X (a ⊙ₗ Y)).coev ⊵ᵣ c) =
      (a' ⊴ₗ (ch X (a ⊙ₗ Y)).coev) ⊵ᵣ c ≫
        (BimoduleCategory.middleAssocIso a' (X ⊙ᵣ (ch X (a ⊙ₗ Y)).obj) c).hom := by
    have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a') (ch X (a ⊙ₗ Y)).coev (𝟙 c)
    simpa using h.symm
  rw [eL, eR, reassoc_of% e₃, BimoduleCategory.actionAssocIso_inv_middleAssocIso_inv,
    Iso.hom_inv_id_assoc]

end Compatibility

section Exact

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u} [Category.{v} M]
  [MonoidalRightAction B M] (ch : ∀ X Y : M, CoHom B X Y)

/-- The inverses of the corepresenting bijections are natural in the first variable of the
internal co-Hom. -/
theorem homEquiv_symm_map_comp {X X' : M} (g : X ⟶ X') (Y : M) {b : B}
    (f : (ch X Y).obj ⟶ b) :
    ((ch X' Y).homEquiv b).symm (map ch g (𝟙 Y) ≫ f) =
      ((ch X Y).homEquiv b).symm f ≫ g ⊵ᵣ b := by
  rw [homEquiv_symm_apply, homEquiv_symm_apply, MonoidalRightAction.actionHomRight_comp,
    coev_map_id_right_assoc, Category.assoc, MonoidalRightAction.action_exchange]

/-- The morphisms `⟨X, Y⟩ ⟶ b` are the morphisms `Y ⟶ X ⊙ᵣ b`, naturally in the object `X`
of `M`: the functor `X ↦ ⟨X, Y⟩` to the opposite of `B`, followed by the functor
represented by `b`, is the action of `b` followed by the functor corepresented by `Y`. -/
def homNatIso (Y : M) (b : B) :
    ((functor ch).flip.obj Y).rightOp ⋙ yoneda.obj b ≅
      MonoidalRightAction.actionRight M b ⋙ coyoneda.obj (op Y) :=
  NatIso.ofComponents (fun X => ((ch X Y).homEquiv b).symm.toIso) (by
    intro X X' g
    ext f
    exact homEquiv_symm_map_comp ch g Y f)

/-- When the objects of `B` have left duals, the internal co-Hom functor `X ↦ ⟨X, Y⟩` on the
opposite category preserves finite colimits: it sends a finite limit of `M` to a colimit of
`B`. Indeed the morphisms `⟨X, Y⟩ ⟶ b` are the morphisms `Y ⟶ X ⊙ᵣ b`, and acting on the
right by `b` preserves limits, being right adjoint to acting by the left dual of `b`. -/
theorem preservesFiniteColimits_functor_flip_obj [LeftRigidCategory B] (Y : M) :
    PreservesFiniteColimits ((functor ch).flip.obj Y) := by
  have hr : ∀ b : B, PreservesFiniteLimits (MonoidalRightAction.actionRight M b) := fun b => by
    have := (actionRightAdjunction M (ᘁb) b).rightAdjoint_preservesLimits
    infer_instance
  have : PreservesFiniteLimits ((functor ch).flip.obj Y).rightOp := by
    refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
    refine yonedaJointlyReflectsLimits _ _ fun b => ?_
    have := hr b
    have : PreservesLimit K (((functor ch).flip.obj Y).rightOp ⋙ yoneda.obj b) :=
      preservesLimit_of_natIso K (homNatIso ch Y b).symm
    exact isLimitOfPreserves (((functor ch).flip.obj Y).rightOp ⋙ yoneda.obj b) hc
  exact preservesFiniteColimits_leftOp ((functor ch).flip.obj Y).rightOp

end Exact

section Bilinear

attribute [local instance] opLinear

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  [LeftRigidCategory B] [Preadditive B] [Linear k B] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear k M] [MonoidalRightAction B M]

/-- When the objects of `B` have left duals, the internal co-Hom `(X, Y) ↦ ⟨X, Y⟩` is right
exact and linear in each variable: in `Y` it is a left adjoint, and in `X` it sends finite
limits of `M` to colimits of `B`. -/
theorem isRightExactBilinear_functor
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (ch : ∀ X Y : M, CoHom B X Y) : IsRightExactBilinear k (functor ch) :=
  ⟨fun X => isRightExactLinear_functor_obj h ch X.unop, fun Y =>
    ⟨additive_functor_flip_obj h ch Y, linear_functor_flip_obj h ch Y,
      preservesFiniteColimits_functor_flip_obj ch Y⟩⟩

end Bilinear

end CoHom

end TensorCat
