/-
Objects of the spherical cover given by an isomorphism with the double dual.
-/
import Canon.Lemmas.SphericalCover.Monoidal
import Canon.Lemmas.TensorCat.DoubleDualUnit
import Canon.Lemmas.TensorCat.FourthDualExistence

/-!
# Objects of the spherical cover from isomorphisms with the double dual

Let `C` be a right rigid monoidal category. An isomorphism `ψ : V ≅ Vᘁᘁ` makes the right dual
`Vᘁ` a two-sided dual of `V`: the second pairing is the pairing of `Vᘁ` with `Vᘁᘁ` carried to
`V` along `ψ`. The two traces of this two-sided dual agree exactly when `ψ` is balanced
(`TensorCat.IsBalancedIso`), and then `V` with `Vᘁ` is an object of the spherical cover of `C`.

* `TensorCat.SphericalCover.ofIso ψ h`: the object of the spherical cover given by a balanced
  isomorphism `ψ : V ≅ Vᘁᘁ`.
* `TensorCat.SphericalCover.matesAgree_congrRight_iff`: a morphism `f : V ⟶ W` of `C` is a
  morphism between two such objects exactly when `f ≫ φ = ψ ≫ fᘁᘁ`.
* `TensorCat.SphericalCover.exists_iso_ofIso`: every object of the spherical cover is
  isomorphic to one of this form.
* `TensorCat.SphericalCover.tensorIsoOfIso`, `TensorCat.SphericalCover.unitIsoOfIso`: the
  tensor product of two such objects and the unit object are again of this form, for the
  isomorphism which the canonical comparison of double duals turns into `ψ ⊗ φ` and for the
  comparison of the unit object with its double dual; the isomorphisms are identities of the
  underlying objects.

Together these say that the pairs `(V, ψ)` of an object and a balanced isomorphism with its
double dual, with the morphisms that commute with the isomorphisms, form a monoidal category
equivalent to the spherical cover.
-/

open CategoryTheory MonoidalCategory Pivotal

universe v u

namespace TensorCat

namespace SphericalCover

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of the spherical cover given by an object `V` and a balanced isomorphism
`ψ : V ≅ Vᘁᘁ`: the dual is `Vᘁ`, with its pairing with `V`, and the second pairing is the
pairing of `Vᘁ` with `Vᘁᘁ` carried to `V` along `ψ`. -/
def ofIso {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) (h : IsBalancedIso ψ) : SphericalCover C where
  obj := V
  dual := (Vᘁ : C)
  pairing := inferInstance
  copairing := exactPairingCongrRight ψ
  balanced f := by
    rw [← quantumTrace_comp_hom_eq_rightTrace, ← quantumTrace_mate_inv_comp_eq_leftTrace]
    exact h f

/-- For the second pairings given by isomorphisms `ψ : V ≅ Vᘁᘁ` and `φ : W ≅ Wᘁᘁ`, the two
mates of a morphism `f : V ⟶ W` agree exactly when `f` commutes with `ψ`, `φ` and the double
dual of `f`. -/
theorem matesAgree_congrRight_iff {V W : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C))
    (φ : W ≅ ((Wᘁ : C)ᘁ : C)) (f : V ⟶ W) :
    @MatesAgree C _ _ V (Vᘁ : C) W (Wᘁ : C) _ (exactPairingCongrRight ψ) _
        (exactPairingCongrRight φ) f ↔
      f ≫ φ.hom = ψ.hom ≫ (fᘁ)ᘁ := by
  have hl : @leftMate C _ _ V (Vᘁ : C) W (Wᘁ : C) (exactPairingCongrRight ψ)
      (exactPairingCongrRight φ) f =
        leftMate ((Vᘁ : C)ᘁ : C) (Vᘁ : C) ((Wᘁ : C)ᘁ : C) (Wᘁ : C) (ψ.inv ≫ f ≫ φ.hom) := by
    change (λ_ (Wᘁ : C)).inv ≫ (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ ψ.inv) ▷ (Wᘁ : C) ≫
        ((Vᘁ : C) ◁ f) ▷ (Wᘁ : C) ≫ (α_ (Vᘁ : C) W (Wᘁ : C)).hom ≫
        (Vᘁ : C) ◁ (φ.hom ▷ (Wᘁ : C) ≫ ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C)) ≫ (ρ_ (Vᘁ : C)).hom =
      (λ_ (Wᘁ : C)).inv ≫ η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ▷ (Wᘁ : C) ≫
        ((Vᘁ : C) ◁ (ψ.inv ≫ f ≫ φ.hom)) ▷ (Wᘁ : C) ≫
        (α_ (Vᘁ : C) ((Wᘁ : C)ᘁ : C) (Wᘁ : C)).hom ≫
        (Vᘁ : C) ◁ ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) ≫ (ρ_ (Vᘁ : C)).hom
    monoidal
  have hr : ∀ m : (Wᘁ : C) ⟶ (Vᘁ : C),
      rightMate (Wᘁ : C) ((Wᘁ : C)ᘁ : C) (Vᘁ : C) ((Vᘁ : C)ᘁ : C) m = mᘁ := fun _ => rfl
  change fᘁ = _ ↔ _
  rw [hl]
  constructor
  · intro h
    have h1 : (fᘁ)ᘁ = ψ.inv ≫ f ≫ φ.hom := by
      rw [h, ← hr, rightMate_leftMate]
    rw [h1, Iso.hom_inv_id_assoc]
  · intro h
    have h1 : ψ.inv ≫ f ≫ φ.hom = (fᘁ)ᘁ := by rw [h, Iso.inv_hom_id_assoc]
    rw [h1, ← hr, leftMate_rightMate]

/-- Every object of the spherical cover is isomorphic to the object given by a balanced
isomorphism of its underlying object with the double dual. -/
theorem exists_iso_ofIso (A : SphericalCover C) :
    ∃ (ψ : A.obj ≅ ((A.objᘁ : C)ᘁ : C)) (h : IsBalancedIso ψ), Nonempty (A ≅ ofIso ψ h) := by
  obtain ⟨X, X', p, q, hbal⟩ := A
  change ∃ (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (h : IsBalancedIso ψ), Nonempty (_ ≅ ofIso ψ h)
  -- the comparison of the two right duals `X'` and `Xᘁ` of `X`
  let e : X' ≅ (Xᘁ : C) :=
    { hom := rightMate X (Xᘁ : C) X X' (𝟙 X)
      inv := rightMate X X' X (Xᘁ : C) (𝟙 X)
      hom_inv_id := by
        rw [← CenterInduction.rightMate_comp, Category.comp_id, CenterInduction.rightMate_id]
      inv_hom_id := by
        rw [← CenterInduction.rightMate_comp, Category.comp_id, CenterInduction.rightMate_id] }
  -- the second pairing of `A`, carried to `Xᘁ`
  let q' : ExactPairing (Xᘁ : C) X := exactPairingCongrLeft e.symm
  have hq'ε : @ExactPairing.evaluation C _ _ (Xᘁ : C) X q' = X ◁ e.inv ≫ ε_ X' X := rfl
  have hq'η : @ExactPairing.coevaluation C _ _ (Xᘁ : C) X q' = η_ X' X ≫ e.hom ▷ X := rfl
  -- the comparison of the two right duals `X` and `Xᘁᘁ` of `Xᘁ`
  let ψ : X ≅ ((Xᘁ : C)ᘁ : C) :=
    { hom := rightMate (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X (𝟙 (Xᘁ : C))
      inv := rightMate (Xᘁ : C) X (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (𝟙 (Xᘁ : C))
      hom_inv_id := by
        rw [← CenterInduction.rightMate_comp, Category.comp_id, CenterInduction.rightMate_id]
      inv_hom_id := by
        rw [← CenterInduction.rightMate_comp, Category.comp_id, CenterInduction.rightMate_id] }
  have F1 : ψ.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = X ◁ e.inv ≫ ε_ X' X := by
    have := rightMate_evaluation (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X (𝟙 (Xᘁ : C))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, hq'ε] at this
    exact this
  have F2 : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv = η_ X' X ≫ e.hom ▷ X := by
    have := coevaluation_rightMate (Xᘁ : C) X (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (𝟙 (Xᘁ : C))
    rw [MonoidalCategory.id_whiskerRight, Category.comp_id, hq'η] at this
    exact this
  have F3 : η_ X (Xᘁ : C) ≫ X ◁ e.inv = η_ X X' := by
    have := coevaluation_rightMate X X' X (Xᘁ : C) (𝟙 X)
    rw [MonoidalCategory.id_whiskerRight, Category.comp_id] at this
    exact this
  have F4 : e.hom ▷ X ≫ ε_ X (Xᘁ : C) = ε_ X X' := by
    have := rightMate_evaluation X (Xᘁ : C) X X' (𝟙 X)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
    exact this
  have hψ : IsBalancedIso ψ := by
    intro f
    rw [quantumTrace_comp_hom_eq_rightTrace, quantumTrace_mate_inv_comp_eq_leftTrace]
    have hR : @rightTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψ) f =
        rightTrace X X' f := by
      change η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ ψ.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
        η_ X X' ≫ f ▷ X' ≫ ε_ X' X
      rw [F1, ← F3, Category.assoc, ← whisker_exchange_assoc]
    have hL : @leftTrace C _ _ X (Xᘁ : C) _ (exactPairingCongrRight ψ) f =
        leftTrace X X' f := by
      change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv) ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) =
        η_ X' X ≫ X' ◁ f ≫ ε_ X X'
      rw [F2, ← F4, Category.assoc, whisker_exchange_assoc]
    rw [hR, hL]
    exact hbal f
  refine ⟨ψ, hψ, ?_⟩
  have hfwd : @MatesAgree C _ _ X X' X (Xᘁ : C) p q _ (exactPairingCongrRight ψ) (𝟙 X) := by
    change rightMate X X' X (Xᘁ : C) (𝟙 X) = _
    refine @CenterInduction.eq_leftMate_of_coevaluation C _ _ X X' X (Xᘁ : C) q
      (exactPairingCongrRight ψ) (𝟙 X) e.inv ?_
    change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv) ≫ e.inv ▷ X = η_ X' X ≫ X' ◁ 𝟙 X
    rw [F2, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id]
  have hbwd : @MatesAgree C _ _ X (Xᘁ : C) X X' _ (exactPairingCongrRight ψ) p q (𝟙 X) :=
    @CenterInduction.matesAgree_id_symm C _ _ X X' p q (Xᘁ : C) _ (exactPairingCongrRight ψ) hfwd
  exact ⟨{ hom := ⟨𝟙 X, hfwd⟩
           inv := ⟨𝟙 X, hbwd⟩
           hom_inv_id := hom_ext (Category.comp_id _)
           inv_hom_id := hom_ext (Category.comp_id _) }⟩

/-- For isomorphisms `ψ : V ≅ Vᘁᘁ`, `φ : W ≅ Wᘁᘁ` and an isomorphism `τ : V ⊗ W ≅ (V ⊗ W)ᘁᘁ`
which the canonical comparison of double duals turns into `ψ ⊗ φ`, the two two-sided duals of
`V ⊗ W` are compatible: the tensor product `Wᘁ ⊗ Vᘁ` of the duals, with the tensor pairings,
and the dual `(V ⊗ W)ᘁ`, with the second pairing given by `τ`. -/
theorem matesAgree_id_tensor {V W : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) (φ : W ≅ ((Wᘁ : C)ᘁ : C))
    (τ : V ⊗ W ≅ (((V ⊗ W)ᘁ : C)ᘁ : C))
    (h : τ.hom ≫ doubleDualTensorHom V W = ψ.hom ⊗ₘ φ.hom) :
    @MatesAgree C _ _ (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) (V ⊗ W) ((V ⊗ W)ᘁ : C) _
      (@ExactPairing.tensor _ _ _ (Wᘁ : C) (Vᘁ : C) W V (exactPairingCongrRight φ)
        (exactPairingCongrRight ψ)) _ (exactPairingCongrRight τ) (𝟙 (V ⊗ W)) := by
  let pV : ExactPairing (Vᘁ : C) V := exactPairingCongrRight ψ
  let pW : ExactPairing (Wᘁ : C) W := exactPairingCongrRight φ
  let pT : ExactPairing ((V ⊗ W)ᘁ : C) (V ⊗ W) := exactPairingCongrRight τ
  have hεV : ε_ (Vᘁ : C) V = ψ.hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := rfl
  have hεW : ε_ (Wᘁ : C) W = φ.hom ▷ (Wᘁ : C) ≫ ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) := rfl
  have hεT : ε_ ((V ⊗ W)ᘁ : C) (V ⊗ W) =
      τ.hom ▷ ((V ⊗ W)ᘁ : C) ≫ ε_ ((V ⊗ W)ᘁ : C) (((V ⊗ W)ᘁ : C)ᘁ : C) := rfl
  have hE : ε_ ((Wᘁ : C) ⊗ (Vᘁ : C)) (V ⊗ W) =
      (ψ.hom ⊗ₘ φ.hom) ▷ ((Wᘁ : C) ⊗ (Vᘁ : C)) ≫
        ε_ ((Wᘁ : C) ⊗ (Vᘁ : C)) (((Vᘁ : C)ᘁ : C) ⊗ ((Wᘁ : C)ᘁ : C)) := by
    rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation, tensorHom_def', hεV, hεW]
    calc
      _ = 𝟙 _ ⊗≫ V ◁ ((φ.hom ▷ (Wᘁ : C)) ▷ (Vᘁ : C)) ⊗≫
            (V ◁ (ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) ▷ (Vᘁ : C)) ≫
              ψ.hom ▷ (𝟙_ C ⊗ (Vᘁ : C))) ⊗≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
        monoidal
      _ = 𝟙 _ ⊗≫ V ◁ ((φ.hom ▷ (Wᘁ : C)) ▷ (Vᘁ : C)) ⊗≫
            (ψ.hom ▷ ((((Wᘁ : C)ᘁ : C) ⊗ (Wᘁ : C)) ⊗ (Vᘁ : C)) ≫
              ((Vᘁ : C)ᘁ : C) ◁ (ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) ▷ (Vᘁ : C))) ⊗≫
            ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
        rw [whisker_exchange]
      _ = _ := by
        monoidal
  have hT : ε_ ((Wᘁ : C) ⊗ (Vᘁ : C)) (V ⊗ W) =
      (V ⊗ W) ◁ (rightDualTensorIso V W).inv ≫ ε_ ((V ⊗ W)ᘁ : C) (V ⊗ W) := by
    have hdd : doubleDualTensorHom V W ▷ ((Wᘁ : C) ⊗ (Vᘁ : C)) ≫
          ε_ ((Wᘁ : C) ⊗ (Vᘁ : C)) (((Vᘁ : C)ᘁ : C) ⊗ ((Wᘁ : C)ᘁ : C)) =
        (((V ⊗ W)ᘁ : C)ᘁ : C) ◁ (rightDualTensorIso V W).inv ≫
          ε_ ((V ⊗ W)ᘁ : C) (((V ⊗ W)ᘁ : C)ᘁ : C) :=
      RigidDuals.doubleDual_comparison_evaluation V W
    rw [hE, ← h, comp_whiskerRight, Category.assoc, hdd, hεT, ← Category.assoc,
      ← Category.assoc, whisker_exchange, Category.assoc]
  have hD : (rightDualTensorIso V W).hom ▷ (V ⊗ W) ≫ ε_ (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) =
      ε_ (V ⊗ W) ((V ⊗ W)ᘁ : C) :=
    RigidDuals.rightDualIso_hom_whiskerRight_evaluation
      (HasRightDual.exact (X := V ⊗ W))
      (ExactPairing.tensor (X₁ := V) (Y₁ := (Vᘁ : C)) (X₂ := W) (Y₂ := (Wᘁ : C)))
  have hr : (rightDualTensorIso V W).hom =
      rightMate (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) (V ⊗ W) ((V ⊗ W)ᘁ : C) (𝟙 (V ⊗ W)) := by
    apply CenterInduction.eq_rightMate_of_evaluation
    rw [hD, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hl : (rightDualTensorIso V W).hom =
      leftMate (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) (V ⊗ W) ((V ⊗ W)ᘁ : C) (𝟙 (V ⊗ W)) := by
    apply CenterInduction.eq_leftMate_of_evaluation
    rw [hT, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  exact hr.symm.trans hl

/-- The tensor product of the objects of the spherical cover given by balanced isomorphisms
`ψ : V ≅ Vᘁᘁ` and `φ : W ≅ Wᘁᘁ` is the object given by an isomorphism `τ : V ⊗ W ≅ (V ⊗ W)ᘁᘁ`
which the canonical comparison of double duals turns into `ψ ⊗ φ`: the identity of `V ⊗ W` is
an isomorphism of the spherical cover between them. -/
def tensorIsoOfIso {V W : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) (φ : W ≅ ((Wᘁ : C)ᘁ : C))
    (τ : V ⊗ W ≅ (((V ⊗ W)ᘁ : C)ᘁ : C)) (hψ : IsBalancedIso ψ) (hφ : IsBalancedIso φ)
    (h : τ.hom ≫ doubleDualTensorHom V W = ψ.hom ⊗ₘ φ.hom) :
    ofIso ψ hψ ⊗ ofIso φ hφ ≅ ofIso τ (hψ.tensor hφ h) where
  hom := ⟨𝟙 (V ⊗ W), matesAgree_id_tensor ψ φ τ h⟩
  inv := ⟨𝟙 (V ⊗ W),
    @CenterInduction.matesAgree_id_symm C _ _ (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) _
      (@ExactPairing.tensor _ _ _ (Wᘁ : C) (Vᘁ : C) W V (exactPairingCongrRight φ)
        (exactPairingCongrRight ψ)) ((V ⊗ W)ᘁ : C) _ (exactPairingCongrRight τ)
      (matesAgree_id_tensor ψ φ τ h)⟩
  hom_inv_id := hom_ext (Category.comp_id _)
  inv_hom_id := hom_ext (Category.comp_id _)

section Unit

/- The right dual `(𝟙_ C)ᘁ` of the unit object is the one chosen by the rigid structure, as for
every other object, and not the unit object itself (Mathlib's `hasRightDualUnit`). -/
attribute [local instance 2000] RightRigidCategory.rightDual

/-- The two two-sided duals of the unit object are compatible: the unit object itself, with the
unit pairings, and the dual `𝟙ᘁ`, with the second pairing given by the comparison `υ` of the
unit object with its double dual, the inverse of `TensorCat.doubleDualUnitIso`. -/
theorem matesAgree_id_unit (υ : 𝟙_ C ≅ (((𝟙_ C)ᘁ : C)ᘁ : C))
    (h : υ.hom = (doubleDualUnitIso C).inv) :
    @MatesAgree C _ _ (𝟙_ C) (𝟙_ C) (𝟙_ C) ((𝟙_ C)ᘁ : C) exactPairingUnit exactPairingUnit _
      (exactPairingCongrRight υ) (𝟙 (𝟙_ C)) := by
  let p : ExactPairing ((𝟙_ C)ᘁ : C) (𝟙_ C) := exactPairingCongrRight υ
  have hu : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  have hp : ε_ ((𝟙_ C)ᘁ : C) (𝟙_ C) =
      υ.hom ▷ ((𝟙_ C)ᘁ : C) ≫ ε_ ((𝟙_ C)ᘁ : C) (((𝟙_ C)ᘁ : C)ᘁ : C) := rfl
  have hυ : υ.hom = (unitIsoRightDual (C := C)).hom ≫ (unitIsoRightDual (C := C)).invᘁ := h
  have hr : (unitIsoRightDual (C := C)).inv =
      rightMate (𝟙_ C) (𝟙_ C) (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C)) := by
    apply CenterInduction.eq_rightMate_of_evaluation
    rw [hu, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← unitIsoRightDual_hom_whiskerRight_evaluation, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hl : (unitIsoRightDual (C := C)).inv =
      leftMate (𝟙_ C) (𝟙_ C) (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C)) := by
    apply CenterInduction.eq_leftMate_of_evaluation
    rw [hu, hp, hυ, MonoidalCategory.id_whiskerRight, Category.id_comp, comp_whiskerRight,
      Category.assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
      unitIsoRightDual_hom_whiskerRight_evaluation]
  exact hr.symm.trans hl

/-- The unit object of the spherical cover is the object given by the comparison `υ` of the unit
object with its double dual, the inverse of `TensorCat.doubleDualUnitIso`: the identity of the
unit object is an isomorphism of the spherical cover between them. -/
def unitIsoOfIso (υ : 𝟙_ C ≅ (((𝟙_ C)ᘁ : C)ᘁ : C)) (hυ : IsBalancedIso υ)
    (h : υ.hom = (doubleDualUnitIso C).inv) : 𝟙_ (SphericalCover C) ≅ ofIso υ hυ where
  hom := ⟨𝟙 (𝟙_ C), matesAgree_id_unit υ h⟩
  inv := ⟨𝟙 (𝟙_ C),
    @CenterInduction.matesAgree_id_symm C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit exactPairingUnit
      ((𝟙_ C)ᘁ : C) _ (exactPairingCongrRight υ) (matesAgree_id_unit υ h)⟩
  hom_inv_id := hom_ext (Category.comp_id _)
  inv_hom_id := hom_ext (Category.comp_id _)

end Unit

end SphericalCover

end TensorCat
