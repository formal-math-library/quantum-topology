import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.NaturalityClosure

/-!
# Matched naturality squares along structure sentences

The squares of the braiding with an identity as one factor compose and cancel, and products with
the unit can be removed from them. They are matched at associators, and at left and right unitors
as soon as they are at the left unitor of the unit.

## Main results

* `isMatchedClass_braidingNat_associatorInv`, `isMatchedClass_braidingNat_associator`.
* `isMatchedClass_braidingNat_leftUnitor_id`,
  `isMatchedClass_braidingNat_rightUnitor`.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory SymmetricMonoidalPresentation

universe w v u t g

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {Q : SymmetricMonoidalPresentation.{t}} {I : Q.Model B}
  {G : List Q.Obj → List Q.Obj → Type g}
  {layerHom : ∀ {L L' : List Q.Obj}, G L L' → (nest I.obj L ⟶ nest I.obj L')}
  {R : LayerReading I.obj I.hom G layerHom}
  {P : ∀ {L L' : List Q.Obj} {p q : Layers G L L'},
    (p.eval I.obj layerHom ≅ q.eval I.obj layerHom) → Prop}
  [hR : R.IsSlidingReading P] {a a' a'' b b' c : ModelWords I}

omit hR in
/-- A class equal to a matched one is matched. -/
theorem IsMatchedClass.of_eq {f g : a ⟶ b} {η θ : f ⟶ g} (e : η = θ) [R.IsMatchedClass P θ] :
    R.IsMatchedClass P η :=
  e ▸ inferInstance

/-- The squares with an identity behind compose. -/
theorem isMatchedClass_braidingNat_comp_id (f : a ⟶ a') (f' : a' ⟶ a'') (c : ModelWords I)
    [R.IsMatchedClass P (braidingNat f (𝟙 c)).hom]
    [R.IsMatchedClass P (braidingNat f' (𝟙 c)).hom] :
    R.IsMatchedClass P (braidingNat (f ≫ f') (𝟙 c)).hom :=
  isMatchedClass_braidingNat_of_iso (Iso.refl (f ≫ f')) (λ_ (𝟙 c))

/-- The second factor of a composite can be removed. -/
theorem isMatchedClass_braidingNat_of_comp_id_right (f : a ⟶ a') (f' : a' ⟶ a'') (c : ModelWords I)
    [R.IsMatchedClass P (braidingNat (f ≫ f') (𝟙 c)).hom]
    [R.IsMatchedClass P (braidingNat f' (𝟙 c)).hom] (hf : R.HasMatchedInverse P f') :
    R.IsMatchedClass P (braidingNat f (𝟙 c)).hom := by
  have : R.IsMatchedClass P (braidingNat (f ≫ f') (𝟙 c ≫ 𝟙 c)).hom :=
    isMatchedClass_braidingNat_of_iso (Iso.refl (f ≫ f')) (λ_ (𝟙 c)).symm
  exact isMatchedClass_braidingNat_of_comp_right f f' (𝟙 c) (𝟙 c)
    ((hasMatchedInverse_id c).tensor hf)

/-- The first factor of a composite can be removed. -/
theorem isMatchedClass_braidingNat_of_comp_id_left (f : a ⟶ a') (f' : a' ⟶ a'') (c : ModelWords I)
    [R.IsMatchedClass P (braidingNat (f ≫ f') (𝟙 c)).hom]
    [R.IsMatchedClass P (braidingNat f (𝟙 c)).hom] (hf : R.HasMatchedInverse P f) :
    R.IsMatchedClass P (braidingNat f' (𝟙 c)).hom := by
  have : R.IsMatchedClass P (braidingNat (f ≫ f') (𝟙 c ≫ 𝟙 c)).hom :=
    isMatchedClass_braidingNat_of_iso (Iso.refl (f ≫ f')) (λ_ (𝟙 c)).symm
  have e := congrArg Iso.hom (isTransformation.braidingNat_comp f f' (𝟙 c) (𝟙 c))
  have k : R.IsMatchedClass P (BicatSquare.comp (braidingNat f (𝟙 c)) (braidingNat f' (𝟙 c)) ≪≫
      whiskerLeftIso _ (tensorComp (𝟙 c) f (𝟙 c) f')).hom := e ▸ inferInstance
  have k₁ := IsMatchedClass.of_comp_right (η := (BicatSquare.comp (braidingNat f (𝟙 c))
    (braidingNat f' (𝟙 c))).hom) inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  exact IsMatchedClass.of_whiskerLeft (hf.tensor (hasMatchedInverse_id c))
    (IsMatchedClass.of_comp_right inferInstance k₂)

/-- An inverse sentence is matched with a sentence. -/
theorem isMatchedClass_braidingNat_inverse {f : a ⟶ a'} {f' : a' ⟶ a} (i : WeakInverse f f')
    [R.IsMatchedClass P i.unit.hom] [R.IsMatchedClass P i.counit.hom] (c : ModelWords I)
    [R.IsMatchedClass P (braidingNat f (𝟙 c)).hom] :
    R.IsMatchedClass P (braidingNat f' (𝟙 c)).hom := by
  have : R.IsMatchedClass P (braidingNat (f' ≫ f) (𝟙 c)).hom :=
    isMatchedClass_braidingNat_of_iso i.counit.symm (Iso.refl (𝟙 c))
  exact isMatchedClass_braidingNat_of_comp_id_right f' f c (.of_weakInverse i)

section Syllepsis

variable [hσ : ∀ a b : ModelWords I, R.IsMatchedClass P (syllepsis a b).hom]

include hσ in
/-- An identity behind is matched when it is in front. -/
theorem isMatchedClass_braidingNat_idRight (g : a ⟶ a') (b : ModelWords I)
    [R.IsMatchedClass P (braidingNat (𝟙 b) g).hom] :
    R.IsMatchedClass P (braidingNat g (𝟙 b)).hom := by
  have e := isModification.syllepsis_natural (𝟙 b) g
  simp only [BicatSquare.IsCompatible] at e
  have k : R.IsMatchedClass P (tensorHom (𝟙 b) g ◁ (syllepsis b a').hom ≫
      (BicatSquare.paste (braidingNat (𝟙 b) g) (braidingNat g (𝟙 b))).hom) := e ▸ inferInstance
  have k₁ := IsMatchedClass.of_comp_left inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  have k₃ := IsMatchedClass.of_comp_left inferInstance k₂
  have k₄ := IsMatchedClass.of_comp_left inferInstance k₃
  exact IsMatchedClass.of_whiskerLeft (hasMatchedInverse_braiding_of_syllepsis b a)
    (IsMatchedClass.of_comp_right inferInstance k₄)

end Syllepsis

section HexagonatorReverse

variable [hσ : ∀ a b : ModelWords I, R.IsMatchedClass P (syllepsis a b).hom]
  [hS : ∀ a b c : ModelWords I, R.IsMatchedClass P (hexagonatorReverse a b c).hom]

include hS hσ in
/-- A product with an identity of the unit behind can be removed. -/
theorem isMatchedClass_braidingNat_of_unit_tensor (g : b ⟶ b') (c : ModelWords I)
    [R.IsMatchedClass P (braidingNat (tensorHom (𝟙 (unit : ModelWords I)) g) (𝟙 c)).hom] :
    R.IsMatchedClass P (braidingNat g (𝟙 c)).hom := by
  have e := isModification.hexagonatorReverse_natural (𝟙 (unit : ModelWords I)) g (𝟙 c)
  simp only [BicatSquare.IsCompatible] at e
  have k : R.IsMatchedClass P (tensorHom (𝟙 (unit : ModelWords I)) (tensorHom g (𝟙 c)) ◁
      (hexagonatorReverse unit b' c).hom ≫
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 _)) (braidingNat g (𝟙 c)))
        (BicatSquare.paste (associatorInvNat (𝟙 _) (𝟙 c) g)
          (BicatSquare.tensor (braidingNat (𝟙 _) (𝟙 c)) (BicatSquare.id g)))).hom) :=
    e ▸ inferInstance
  have k₁ := IsMatchedClass.of_comp_left inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  have k₃ := IsMatchedClass.of_whiskerRight
    ((hasMatchedInverse_associatorInv unit c b').comp
      ((hasMatchedInverse_braiding_of_syllepsis unit c).tensor (hasMatchedInverse_id b')))
    (IsMatchedClass.of_comp_right inferInstance k₂)
  have k₄ := IsMatchedClass.of_comp_left inferInstance k₃
  have k₅ : R.IsMatchedClass P (tensorHom₂ (BicatSquare.id (𝟙 (unit : ModelWords I))).hom
      (braidingNat g (𝟙 c)).hom) := IsMatchedClass.of_comp_right inferInstance k₄
  apply IsMatchedClass.of_unit_tensor
  let ζ := BicatSquare.id (𝟙 (unit : ModelWords I))
  have hz : tensorHom₂ (𝟙 (𝟙 (unit : ModelWords I))) (braidingNat g (𝟙 c)).hom =
      tensorHom₂ (λ_ (𝟙 (unit : ModelWords I))).inv (𝟙 _) ≫
        tensorHom₂ ζ.hom (braidingNat g (𝟙 c)).hom ≫
          tensorHom₂ (ζ.inv ≫ (λ_ (𝟙 (unit : ModelWords I))).hom) (𝟙 _) := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  rw [hz]
  exact inferInstance

omit hσ in
include hS in
set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 800000 in
-- The two pastings of the equation (SM3.ii) are long terms for instance search.
/-- The squares at inverse associators are matched. -/
theorem isMatchedClass_braidingNat_associatorInv (a b c d : ModelWords I) :
    R.IsMatchedClass P (braidingNat (associator a b c).inv (𝟙 d)).hom := by
  have e := sm3ii (B := ModelWords I) a b c d
  dsimp only [SM3ii] at e
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso] at e
  have k := IsMatchedClass.of_eq (R := R) (P := P) e
  have k₁ := IsMatchedClass.of_comp_left inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  have k₃ := IsMatchedClass.of_comp_left inferInstance k₂
  have k₄ := IsMatchedClass.of_comp_left inferInstance k₃
  have k₅ := IsMatchedClass.of_whiskerRight
    ((hasMatchedInverse_associatorInv d (tensorObj a b) c).comp
      ((hasMatchedInverse_associatorInv d a b).tensor (hasMatchedInverse_id c)))
    (IsMatchedClass.of_whiskerLeft (hasMatchedInverse_associatorInv a (tensorObj b c) d)
      (IsMatchedClass.of_whiskerLeft
        ((hasMatchedInverse_id a).tensor (hasMatchedInverse_associatorInv b c d))
        (IsMatchedClass.of_comp_right inferInstance k₄)))
  exact k₅.inverse (Iso.inv_hom_id _)

omit hσ in
include hS in
/-- The squares at associators are matched. -/
theorem isMatchedClass_braidingNat_associator (a b c d : ModelWords I) :
    R.IsMatchedClass P (braidingNat (associator a b c).hom (𝟙 d)).hom :=
  have := isMatchedClass_braidingNat_associatorInv (R := R) (P := P) a b c d
  isMatchedClass_braidingNat_inverse (WeakInverse.ofEquivalence (associator a b c)).symm d

include hS hσ in
/-- The squares at left unitors are matched when they are at the left unitor of the unit. -/
theorem isMatchedClass_braidingNat_leftUnitor_id
    (h₁ : ∀ c : ModelWords I, R.IsMatchedClass P (braidingNat
      (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom (𝟙 c)).hom)
    (b c : ModelWords I) :
    R.IsMatchedClass P
      (braidingNat (SymmetricMonoidalBicategoryData.leftUnitor b).hom (𝟙 c)).hom := by
  let l := fun x : ModelWords I => (SymmetricMonoidalBicategoryData.leftUnitor x).hom
  have := h₁ c
  have := isMatchedClass_braidingNat_tensor (R := R) (P := P) (l unit) (𝟙 b) c
  have : R.IsMatchedClass P
      (braidingNat ((associator unit unit b).hom ≫ l (tensorObj unit b)) (𝟙 c)).hom :=
    isMatchedClass_braidingNat_of_iso (leftUnit unit b) (Iso.refl (𝟙 c))
  have := isMatchedClass_braidingNat_associator (R := R) (P := P) unit unit b c
  have : R.IsMatchedClass P (braidingNat (l (tensorObj unit b)) (𝟙 c)).hom :=
    isMatchedClass_braidingNat_of_comp_id_left (associator unit unit b).hom _ c
      (hasMatchedInverse_associator unit unit b)
  let i : tensorHom (𝟙 unit) (l b) ≅ l (tensorObj unit b) :=
    cancelEquivalence (SymmetricMonoidalBicategoryData.leftUnitor b) (leftUnitorNat (l b))
  have : R.IsMatchedClass P (braidingNat (tensorHom (𝟙 unit) (l b)) (𝟙 c)).hom :=
    isMatchedClass_braidingNat_of_iso i.symm (Iso.refl (𝟙 c))
  exact isMatchedClass_braidingNat_of_unit_tensor (l b) c

include hS hσ in
/-- The squares at right unitors are matched when they are at the left unitor of the unit. -/
theorem isMatchedClass_braidingNat_rightUnitor
    (h₁ : ∀ c : ModelWords I, R.IsMatchedClass P (braidingNat
      (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom (𝟙 c)).hom)
    (a c : ModelWords I) :
    R.IsMatchedClass P
      (braidingNat (SymmetricMonoidalBicategoryData.rightUnitor a).hom (𝟙 c)).hom := by
  let T := tensorHom (𝟙 a) (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom
  have := h₁ c
  have := isMatchedClass_braidingNat_tensor (R := R) (P := P) (𝟙 a)
    (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom c
  have := isMatchedClass_braidingNat_associator (R := R) (P := P) a unit unit c
  have : R.IsMatchedClass P (braidingNat ((associator a unit unit).hom ≫ T) (𝟙 c)).hom :=
    isMatchedClass_braidingNat_comp_id _ _ c
  have : R.IsMatchedClass P (braidingNat
      (tensorHom (SymmetricMonoidalBicategoryData.rightUnitor a).hom (𝟙 (unit : ModelWords I)) ≫
        (associator a unit unit).hom ≫ T) (𝟙 c)).hom :=
    isMatchedClass_braidingNat_of_iso (middleUnit a unit).symm (Iso.refl (𝟙 c))
  have : R.IsMatchedClass P (braidingNat
      (tensorHom (SymmetricMonoidalBicategoryData.rightUnitor a).hom (𝟙 (unit : ModelWords I)))
      (𝟙 c)).hom :=
    isMatchedClass_braidingNat_of_comp_id_right _ ((associator a unit unit).hom ≫ T) c
      ((hasMatchedInverse_associator a unit unit).comp
        ((hasMatchedInverse_id a).tensor (hasMatchedInverse_leftUnitor unit)))
  exact isMatchedClass_braidingNat_of_tensor_unit _ c

end HexagonatorReverse

end Canon.SymmetricMonoidalComputad.LayerReading
