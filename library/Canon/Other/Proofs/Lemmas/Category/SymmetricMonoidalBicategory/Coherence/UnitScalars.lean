import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport

/-!
# Scalars of a symmetric monoidal bicategory

An endomorphism of the identity of the unit object acts on every 1-morphism. We record such an
action as a family of endomorphisms of the identities of all objects commuting with every
1-morphism. Every endomorphism of the identity of the square of the unit is a member of one.

## Main definitions

* `CentralEnds`: families of endomorphisms of identities commuting with every 1-morphism.
* `CentralEnds.act`: their action on invertible 2-cells.

## Main results

* `CentralEnds.tensorIso_act_unit`, `CentralEnds.tensorIso_unit_act`: the action commutes with
  tensoring with the identity of the unit.
* `exists_centralEnds`: each endomorphism at the square of the unit is a member of a family.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- An endomorphism of an identity acting from the source. -/
abbrev actLeft (u : 𝟙 a ≅ 𝟙 a) (f : a ⟶ b) : f ≅ f :=
  (λ_ f).symm ≪≫ whiskerRightIso u f ≪≫ λ_ f

/-- An endomorphism of an identity acting from the target. -/
abbrev actRight (f : a ⟶ b) (w : 𝟙 b ≅ 𝟙 b) : f ≅ f :=
  (ρ_ f).symm ≪≫ whiskerLeftIso f w ≪≫ ρ_ f

/-- An action from the source whiskered on the right. -/
theorem whiskerRightIso_actLeft (u : 𝟙 a ≅ 𝟙 a) (f : a ⟶ b) (g : b ⟶ c) :
    whiskerRightIso (actLeft u f) g = actLeft u (f ≫ g) := by
  ext; simp

/-- An action from the target whiskered on the left. -/
theorem whiskerLeftIso_actRight (f : a ⟶ b) (g : b ⟶ c) (w : 𝟙 c ≅ 𝟙 c) :
    whiskerLeftIso f (actRight g w) = actRight (f ≫ g) w := by
  ext; simp

/-- An action in the middle moves to the other factor. -/
theorem whiskerLeftIso_actLeft (f : a ⟶ b) (g : b ⟶ c) (w : 𝟙 b ≅ 𝟙 b) :
    whiskerLeftIso f (actLeft w g) = whiskerRightIso (actRight f w) g := by
  ext; simp

/-- An action from the source is natural. -/
theorem trans_actLeft (u : 𝟙 a ≅ 𝟙 a) {f g : a ⟶ b} (θ : f ≅ g) :
    θ ≪≫ actLeft u g = actLeft u f ≪≫ θ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [← leftUnitor_naturality θ.hom, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- An action from the target is natural. -/
theorem trans_actRight (w : 𝟙 b ≅ 𝟙 b) {f g : a ⟶ b} (θ : f ≅ g) :
    θ ≪≫ actRight g w = actRight f w ≪≫ θ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← rightUnitor_naturality θ.hom, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- Acting alike from both ends is kept by composition. -/
theorem actLeft_eq_actRight_comp {u : 𝟙 a ≅ 𝟙 a} {w : 𝟙 b ≅ 𝟙 b} {x : 𝟙 c ≅ 𝟙 c} {f : a ⟶ b}
    {g : b ⟶ c} (hf : actLeft u f = actRight f w) (hg : actLeft w g = actRight g x) :
    actLeft u (f ≫ g) = actRight (f ≫ g) x := by
  rw [← whiskerRightIso_actLeft, hf, ← whiskerLeftIso_actLeft, hg, whiskerLeftIso_actRight]

/-- Acting alike from both ends is kept along invertible 2-cells. -/
theorem actLeft_eq_actRight_of_iso {u : 𝟙 a ≅ 𝟙 a} {w : 𝟙 b ≅ 𝟙 b} {f g : a ⟶ b} (θ : f ≅ g)
    (hf : actLeft u f = actRight f w) : actLeft u g = actRight g w := by
  have e : θ ≪≫ actLeft u g = θ ≪≫ actRight g w := by rw [trans_actLeft, trans_actRight, hf]
  exact Iso.ext ((cancel_epi θ.hom).1 (congrArg Iso.hom e))

/-- An equivalence in front is cancelled. -/
theorem actLeft_eq_actRight_cancel {u : 𝟙 a ≅ 𝟙 a} {w : 𝟙 b ≅ 𝟙 b} {x : 𝟙 c ≅ 𝟙 c} {f : a ⟶ b}
    {f' : b ⟶ a} (i : WeakInverse f f') {g : b ⟶ c} (hf : actLeft u f = actRight f w)
    (hfg : actLeft u (f ≫ g) = actRight (f ≫ g) x) : actLeft w g = actRight g x := by
  refine Iso.ext (whiskerLeft_injective_of_iso i.counit ?_)
  have e : whiskerLeftIso f (actLeft w g) = whiskerLeftIso f (actRight g x) := by
    rw [whiskerLeftIso_actLeft, ← hf, whiskerRightIso_actLeft, hfg, whiskerLeftIso_actRight]
  exact congrArg Iso.hom e

/-- Acting from the target of an equivalence is injective. -/
theorem actRight_injective {f : a ⟶ b} {f' : b ⟶ a} (i : WeakInverse f f') {w x : 𝟙 b ≅ 𝟙 b}
    (h : actRight f w = actRight f x) : w = x := by
  refine Iso.ext (whiskerLeft_injective_of_iso i.counit ?_)
  simpa using congrArg Iso.hom h

/-- Acting from the source of an equivalence is injective. -/
theorem actLeft_injective {f : a ⟶ b} {f' : b ⟶ a} (i : WeakInverse f f') {u v : 𝟙 a ≅ 𝟙 a}
    (h : actLeft u f = actLeft v f) : u = v := by
  refine Iso.ext (whiskerRight_injective_of_iso i.unit.symm ?_)
  simpa using congrArg Iso.hom h

/-- Along an equivalence every endomorphism at the source acts as one at the target. -/
theorem exists_actRight_eq {f : a ⟶ b} {f' : b ⟶ a} (i : WeakInverse f f') (θ : f ≅ f) :
    ∃ w : 𝟙 b ≅ 𝟙 b, θ = actRight f w := by
  obtain ⟨x, hx⟩ := i.exists_whiskerLeft_eq ((ρ_ f).hom ≫ θ.hom ≫ (ρ_ f).inv)
  obtain ⟨y, hy⟩ := i.exists_whiskerLeft_eq ((ρ_ f).hom ≫ θ.inv ≫ (ρ_ f).inv)
  refine ⟨⟨x, y, ?_, ?_⟩, ?_⟩
  · exact whiskerLeft_injective_of_iso i.counit (by simp [hx, hy])
  · exact whiskerLeft_injective_of_iso i.counit (by simp [hx, hy])
  · ext; simp [hx]

section

variable {C : Type u} [Bicategory.{w, v} C]

/-- A pseudofunctor keeps the action from the source. -/
theorem map₂Iso_actLeft (F : B ⥤ᵖ C) (u : 𝟙 a ≅ 𝟙 a) (f : a ⟶ b) :
    F.map₂Iso (actLeft u f) =
      actLeft ((F.mapId a).symm ≪≫ F.map₂Iso u ≪≫ F.mapId a) (F.map f) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, BicatSquare.map₂_leftUnitor_inv]
  simp

/-- A pseudofunctor keeps the action from the target. -/
theorem map₂Iso_actRight (F : B ⥤ᵖ C) (f : a ⟶ b) (w : 𝟙 b ≅ 𝟙 b) :
    F.map₂Iso (actRight f w) =
      actRight (F.map f) ((F.mapId b).symm ≪≫ F.map₂Iso w ≪≫ F.mapId b) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, BicatSquare.map₂_rightUnitor_inv]
  simp

end

variable (B) in
/-- A family of endomorphisms of identities commuting with every 1-morphism. -/
structure CentralEnds where
  /-- The endomorphism at an object. -/
  app (a : B) : 𝟙 a ≅ 𝟙 a
  /-- It commutes with every 1-morphism. -/
  natural {a b : B} (f : a ⟶ b) : actLeft (app a) f = actRight f (app b)

namespace CentralEnds

variable (z : CentralEnds B)

/-- The inverse family. -/
def symm : CentralEnds B where
  app a := (z.app a).symm
  natural f := by
    have h := congrArg Iso.symm (z.natural f)
    ext
    simpa using congrArg Iso.hom h

/-- The action on an invertible 2-cell. -/
def act {f g : a ⟶ b} (η : f ≅ g) : f ≅ g := actLeft (z.app a) f ≪≫ η

/-- The action commutes with composition on the right. -/
theorem act_trans {f g k : a ⟶ b} (η : f ≅ g) (θ : g ≅ k) :
    z.act η ≪≫ θ = z.act (η ≪≫ θ) := Iso.trans_assoc _ _ _

/-- The action commutes with composition on the left. -/
theorem trans_act {f g k : a ⟶ b} (η : f ≅ g) (θ : g ≅ k) :
    η ≪≫ z.act θ = z.act (η ≪≫ θ) := by
  rw [act, act, ← Iso.trans_assoc, trans_actLeft, Iso.trans_assoc]

/-- The action commutes with whiskering on the right. -/
theorem whiskerRightIso_act {f g : a ⟶ b} (η : f ≅ g) (k : b ⟶ c) :
    whiskerRightIso (z.act η) k = z.act (whiskerRightIso η k) := by
  rw [act, act, ← whiskerRightIso_actLeft]
  ext; simp

/-- The action commutes with whiskering on the left. -/
theorem whiskerLeftIso_act (f : a ⟶ b) {g k : b ⟶ c} (η : g ≅ k) :
    whiskerLeftIso f (z.act η) = z.act (whiskerLeftIso f η) := by
  rw [act, act, ← whiskerRightIso_actLeft, z.natural f, ← whiskerLeftIso_actLeft]
  ext; simp

/-- The action on an inverse is that of the inverse family. -/
theorem symm_act {f g : a ⟶ b} (η : f ≅ g) : (z.act η).symm = z.symm.act η.symm := by
  rw [act, Iso.trans_symm, act, show (actLeft (z.app a) f).symm = actLeft (z.symm.app a) f from
    Iso.ext (by simp [symm]), trans_actLeft]

/-- A family undoes its inverse. -/
theorem act_symm_act {f g : a ⟶ b} (η : f ≅ g) : z.act (z.symm.act η) = η := by
  ext
  simp [act, symm]

/-- The inverse family undoes a family. -/
theorem symm_act_act {f g : a ⟶ b} (η : f ≅ g) : z.symm.act (z.act η) = η := by
  ext
  simp [act, symm]

end CentralEnds

variable [SymmetricMonoidalBicategory B]

/-- An action in the first factor acts on the product. -/
theorem tensorIso_actLeft {a' b' : B} (u : 𝟙 a ≅ 𝟙 a) (f : a ⟶ a') (g : b ⟶ b') :
    tensorIso (actLeft u f) (Iso.refl g) =
      actLeft ((tensorId a b).symm ≪≫ tensorIso u (Iso.refl (𝟙 b)) ≪≫ tensorId a b)
        (tensorHom f g) := by
  refine Eq.trans ?_ (map₂Iso_actLeft SymmetricMonoidalBicategoryData.tensor
    (Iso.prod u (Iso.refl (𝟙 b))) (f ×ₘ g))
  exact congrArg SymmetricMonoidalBicategoryData.tensor.map₂Iso
    (Iso.ext (Prod.ext (by simp) (by simp)))

/-- An action in the second factor acts on the product. -/
theorem tensorIso_refl_actLeft {a' b' : B} (w : 𝟙 b ≅ 𝟙 b) (f : a ⟶ a') (g : b ⟶ b') :
    tensorIso (Iso.refl f) (actLeft w g) =
      actLeft ((tensorId a b).symm ≪≫ tensorIso (Iso.refl (𝟙 a)) w ≪≫ tensorId a b)
        (tensorHom f g) := by
  refine Eq.trans ?_ (map₂Iso_actLeft (a := (a, b)) (b := (a', b'))
    SymmetricMonoidalBicategoryData.tensor (Iso.prod (Iso.refl (𝟙 a)) w) (f ×ₘ g))
  exact congrArg SymmetricMonoidalBicategoryData.tensor.map₂Iso
    (Iso.ext (Prod.ext (by simp) (by simp)))

/-- An endomorphism acts through the left unitor as its product with the unit. -/
theorem actLeft_leftUnitor (u : 𝟙 a ≅ 𝟙 a) :
    actLeft ((tensorId unit a).symm ≪≫ tensorIso (Iso.refl (𝟙 unit)) u ≪≫ tensorId unit a)
        (leftUnitor a).hom = actRight (leftUnitor a).hom u := by
  have h := isTransformation.leftUnitorNat_natural u.hom
  rw [isTransformation.leftUnitorNat_id] at h
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, comp_whiskerRight] at h ⊢
  rw [← cancel_mono (ρ_ (leftUnitor a).hom).inv, ← cancel_epi (λ_ (leftUnitor a).hom).hom,
    ← cancel_epi ((tensorId unit a).hom ▷ (leftUnitor a).hom)]
  simpa using h

/-- An endomorphism acts through the right unitor as its product with the unit. -/
theorem actLeft_rightUnitor (u : 𝟙 a ≅ 𝟙 a) :
    actLeft u (rightUnitor a).hom = actRight (rightUnitor a).hom
      ((tensorId a unit).symm ≪≫ tensorIso u (Iso.refl (𝟙 unit)) ≪≫ tensorId a unit) := by
  have h := isTransformation.rightUnitorNat_natural u.hom
  have k := congrArg Iso.hom (isTransformation.rightUnitorNat_id a)
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, Bicategory.whiskerLeft_comp] at h k ⊢
  replace k := (Iso.eq_comp_inv (whiskerLeftIso _ (tensorId a unit))).2 k
  simp only [whiskerLeftIso_inv, Category.assoc] at k
  rw [k] at h
  rw [← cancel_mono (ρ_ (rightUnitor a).hom).inv, ← cancel_epi (λ_ (rightUnitor a).hom).hom,
    ← cancel_mono ((rightUnitor a).hom ◁ (tensorId a unit).inv)]
  simpa using h

namespace CentralEnds

variable (z : CentralEnds B)

/-- The member at a product with the unit in front is the product. -/
theorem app_unit_tensor (a : B) :
    z.app (tensorObj unit a) =
      (tensorId unit a).symm ≪≫ tensorIso (Iso.refl (𝟙 unit)) (z.app a) ≪≫ tensorId unit a :=
  actLeft_injective (.ofEquivalence (leftUnitor a))
    ((z.natural _).trans (actLeft_leftUnitor (z.app a)).symm)

/-- The member at a product with the unit behind is the product. -/
theorem app_tensor_unit (a : B) :
    z.app (tensorObj a unit) =
      (tensorId a unit).symm ≪≫ tensorIso (z.app a) (Iso.refl (𝟙 unit)) ≪≫ tensorId a unit :=
  actRight_injective (.ofEquivalence (rightUnitor a))
    ((z.natural _).symm.trans (actLeft_rightUnitor (z.app a)))

/-- The action commutes with tensoring with the unit in front. -/
theorem tensorIso_unit_act {f g : a ⟶ b} (η : f ≅ g) :
    tensorIso (Iso.refl (𝟙 unit)) (z.act η) = z.act (tensorIso (Iso.refl (𝟙 unit)) η) := by
  rw [act, act, app_unit_tensor, ← tensorIso_refl_actLeft]
  ext
  simp
  erw [← SymmetricMonoidalBicategoryData.tensor.map₂_comp]
  simp

/-- The action commutes with tensoring with the unit behind. -/
theorem tensorIso_act_unit {f g : a ⟶ b} (η : f ≅ g) :
    tensorIso (z.act η) (Iso.refl (𝟙 unit)) = z.act (tensorIso η (Iso.refl (𝟙 unit))) := by
  rw [act, act, app_tensor_unit, ← tensorIso_actLeft]
  ext
  simp
  erw [← SymmetricMonoidalBicategoryData.tensor.map₂_comp]
  simp

end CentralEnds

/-- Every endomorphism at the square of the unit is a member of a central family. -/
theorem exists_centralEnds
    (u : 𝟙 (tensorObj (unit : B) unit) ≅ 𝟙 (tensorObj (unit : B) unit)) :
    ∃ z : CentralEnds B, z.app (tensorObj unit unit) = u := by
  obtain ⟨s, hs⟩ := exists_actRight_eq (.ofEquivalence (leftUnitor (unit : B)))
    (actLeft u (leftUnitor (unit : B)).hom)
  let E : ∀ a : B, 𝟙 (tensorObj unit a) ≅ 𝟙 (tensorObj unit a) := fun a =>
    (tensorId unit a).symm ≪≫ tensorIso s (Iso.refl (𝟙 a)) ≪≫ tensorId unit a
  choose e he using fun a : B => exists_actRight_eq (.ofEquivalence (leftUnitor a))
    (actLeft (E a) (leftUnitor a).hom)
  have hE : ∀ {a b : B} (f : a ⟶ b),
      actLeft (E a) (tensorHom (𝟙 unit) f) = actRight (tensorHom (𝟙 unit) f) (E b) :=
          fun {a b} f => by
    refine (map₂Iso_actLeft SymmetricMonoidalBicategoryData.tensor
      (Iso.prod s (Iso.refl (𝟙 a))) (𝟙 unit ×ₘ f)).symm.trans ?_
    refine Eq.trans ?_ (map₂Iso_actRight SymmetricMonoidalBicategoryData.tensor
      (𝟙 unit ×ₘ f) (Iso.prod s (Iso.refl (𝟙 b))))
    congr 1
    ext
    all_goals simp [unitors_equal, unitors_inv_equal]
  let z : CentralEnds B := ⟨e, fun {a b} f =>
    actLeft_eq_actRight_cancel (.ofEquivalence (leftUnitor a)) (he a)
      (actLeft_eq_actRight_of_iso (leftUnitorNat f) (actLeft_eq_actRight_comp (hE f) (he b)))⟩
  have h₁ := actLeft_eq_actRight_of_iso unitorsInverseIso
    (actLeft_eq_actRight_comp (actLeft_rightUnitor s) (he unit))
  have h₂ : s = e unit := by
    ext
    simpa [unitors_equal, unitors_inv_equal] using congrArg Iso.hom h₁
  exact ⟨z, actLeft_injective (.ofEquivalence (leftUnitor unit))
    ((z.natural _).trans ((congrArg (actRight _) h₂.symm).trans hs.symm))⟩

end Canon.SymmetricMonoidalBicategoryData
