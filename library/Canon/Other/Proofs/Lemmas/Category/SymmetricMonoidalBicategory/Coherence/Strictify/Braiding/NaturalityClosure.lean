import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.MatchedClasses

/-!
# Closure of matched naturality squares of the braiding

Where the hexagonators and the syllepsis are matched, the pairs of sentences whose square of the
braiding is matched are closed under matched cells, composition, cancellation and tensor products,
and an identity may change sides.

## Main results

* `isMatchedClass_braidingNat_comp`, `isMatchedClass_braidingNat_split`.
* `isMatchedClass_braidingNat_idLeft`: the identity changes sides through the syllepsis.
* `isMatchedClass_braidingNat_tensor`, `isMatchedClass_braidingNat_idTensor`.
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
  [hR : R.IsSlidingReading P] {a a' a'' b b' b'' c d : ModelWords I}

/-- A cell tensored with the unit is matched only if it is matched. -/
theorem IsMatchedClass.of_tensor_unit {f g : a ⟶ a'} {η : f ⟶ g}
    (hη : R.IsMatchedClass P (tensorHom₂ η (𝟙 (𝟙 (unit : ModelWords I))))) :
    R.IsMatchedClass P η := by
  have e := isTransformation.rightUnitorNat_natural η
  have k : R.IsMatchedClass P (η ▷ (SymmetricMonoidalBicategoryData.rightUnitor a').hom ≫
      (rightUnitorNat g).hom) := e ▸ inferInstance
  exact IsMatchedClass.of_whiskerRight (hasMatchedInverse_rightUnitor a')
    (IsMatchedClass.of_comp_right (isMatchedClass_rightUnitorNat g) k)

/-- A cell with the unit tensored in front is matched only if it is matched. -/
theorem IsMatchedClass.of_unit_tensor {f g : a ⟶ a'} {η : f ⟶ g}
    (hη : R.IsMatchedClass P (tensorHom₂ (𝟙 (𝟙 (unit : ModelWords I))) η)) :
    R.IsMatchedClass P η := by
  have e := isTransformation.leftUnitorNat_natural η
  have k : R.IsMatchedClass P ((leftUnitorNat f).hom ≫
      (SymmetricMonoidalBicategoryData.leftUnitor a).hom ◁ η) := e ▸ inferInstance
  exact IsMatchedClass.of_whiskerLeft (hasMatchedInverse_leftUnitor a)
    (IsMatchedClass.of_comp_left (isMatchedClass_leftUnitorNat f) k)

instance isMatchedClass_associatorInvNat {c' : ModelWords I} (f : a ⟶ a') (g : b ⟶ b')
    (k : c ⟶ c') : R.IsMatchedClass P (associatorInvNat f g k).hom :=
  inferInstanceAs (R.IsMatchedClass P (BicatSquare.mate (associatorNat f g k)).hom)

/-- The square of the braiding changes along matched cells. -/
theorem isMatchedClass_braidingNat_of_iso {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} (i : f ≅ f₁) (j : g ≅ g₁)
    [R.IsMatchedClass P i.hom] [R.IsMatchedClass P j.hom]
    [R.IsMatchedClass P (braidingNat f g).hom] : R.IsMatchedClass P (braidingNat f₁ g₁).hom := by
  have e := isTransformation.braidingNat_natural i.hom j.hom
  refine IsMatchedClass.of_comp_left
    (η := (whiskerRightIso (tensorIso i j) (braiding a' b')).hom) inferInstance ?_
  exact (show (whiskerRightIso (tensorIso i j) (braiding a' b')).hom ≫
    (braidingNat f₁ g₁).hom = _ from e).symm ▸ inferInstance

/-- The square of the braiding at identities is matched. -/
instance isMatchedClass_braidingNat_id (a b : ModelWords I) :
    R.IsMatchedClass P (braidingNat (𝟙 a) (𝟙 b)).hom := by
  have e := congrArg Iso.hom (isTransformation.braidingNat_id a b)
  refine IsMatchedClass.of_comp_right
    (θ := (whiskerLeftIso (braiding a b) (tensorId b a)).hom) inferInstance ?_
  rw [Iso.trans_hom] at e
  exact e.symm ▸ inferInstance

/-- The square of the braiding at composites is matched when it is at the factors. -/
instance isMatchedClass_braidingNat_comp (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') [R.IsMatchedClass P (braidingNat f g).hom]
    [R.IsMatchedClass P (braidingNat f' g').hom] :
    R.IsMatchedClass P (braidingNat (f ≫ f') (g ≫ g')).hom := by
  have e := congrArg Iso.hom (isTransformation.braidingNat_comp f f' g g')
  refine IsMatchedClass.of_comp_left
    (η := (whiskerRightIso (tensorComp f g f' g') (braiding a'' b'')).hom) inferInstance ?_
  rw [Iso.trans_hom] at e
  exact e.symm ▸ inferInstance

/-- The square of the braiding at a pair is matched when it is with either one replaced by an
identity. -/
theorem isMatchedClass_braidingNat_split (f : a ⟶ a') (g : b ⟶ b')
    [R.IsMatchedClass P (braidingNat f (𝟙 b)).hom]
    [R.IsMatchedClass P (braidingNat (𝟙 a') g).hom] :
    R.IsMatchedClass P (braidingNat f g).hom :=
  isMatchedClass_braidingNat_of_iso (ρ_ f) (λ_ g)

/-- A second factor of a composite can be removed. -/
theorem isMatchedClass_braidingNat_of_comp_right (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') [R.IsMatchedClass P (braidingNat (f ≫ f') (g ≫ g')).hom]
    [R.IsMatchedClass P (braidingNat f' g').hom] (hg : R.HasMatchedInverse P (tensorHom g' f')) :
    R.IsMatchedClass P (braidingNat f g).hom := by
  have e := congrArg Iso.hom (isTransformation.braidingNat_comp f f' g g')
  have k : R.IsMatchedClass P (BicatSquare.comp (braidingNat f g) (braidingNat f' g') ≪≫
      whiskerLeftIso _ (tensorComp g f g' f')).hom := e ▸ inferInstance
  have k₁ := IsMatchedClass.of_comp_right (η := (BicatSquare.comp (braidingNat f g)
    (braidingNat f' g')).hom) inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  have k₃ := IsMatchedClass.of_comp_left inferInstance k₂
  have k₄ := IsMatchedClass.of_comp_left inferInstance k₃
  exact IsMatchedClass.of_whiskerRight hg (IsMatchedClass.of_comp_right inferInstance k₄)

section Syllepsis

variable [hσ : ∀ a b : ModelWords I, R.IsMatchedClass P (syllepsis a b).hom]

include hσ in
/-- A braiding has a matched inverse. -/
theorem hasMatchedInverse_braiding_of_syllepsis (a b : ModelWords I) :
    R.HasMatchedInverse P (braiding a b) :=
  .of_weakInverse (braidingInverse a b)

include hσ in
/-- An identity in front is matched when it is behind. -/
theorem isMatchedClass_braidingNat_idLeft (g : a ⟶ a') (b : ModelWords I)
    [R.IsMatchedClass P (braidingNat g (𝟙 b)).hom] :
    R.IsMatchedClass P (braidingNat (𝟙 b) g).hom := by
  have e := isModification.syllepsis_natural g (𝟙 b)
  simp only [BicatSquare.IsCompatible] at e
  have k : R.IsMatchedClass P (tensorHom g (𝟙 b) ◁ (syllepsis a' b).hom ≫
      (BicatSquare.paste (braidingNat g (𝟙 b)) (braidingNat (𝟙 b) g)).hom) := e ▸ inferInstance
  have k₁ := IsMatchedClass.of_comp_left inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  have k₃ := IsMatchedClass.of_comp_left inferInstance k₂
  have k₄ := IsMatchedClass.of_comp_left inferInstance k₃
  exact IsMatchedClass.of_whiskerLeft (hasMatchedInverse_braiding_of_syllepsis a b)
    (IsMatchedClass.of_comp_right inferInstance k₄)

end Syllepsis

section HexagonatorReverse

variable [hS : ∀ a b c : ModelWords I, R.IsMatchedClass P (hexagonatorReverse a b c).hom]

include hS in
/-- A product in front is matched when its factors are. -/
theorem isMatchedClass_braidingNat_tensor (f : a ⟶ a') (g : b ⟶ b') (c : ModelWords I)
    [R.IsMatchedClass P (braidingNat f (𝟙 c)).hom]
    [R.IsMatchedClass P (braidingNat g (𝟙 c)).hom] :
    R.IsMatchedClass P (braidingNat (tensorHom f g) (𝟙 c)).hom := by
  have e := isModification.hexagonatorReverse_natural f g (𝟙 c)
  simp only [BicatSquare.IsCompatible] at e
  have k : R.IsMatchedClass P ((BicatSquare.paste (associatorInvNat f g (𝟙 c))
      (BicatSquare.paste (braidingNat (tensorHom f g) (𝟙 c))
        (associatorInvNat (𝟙 c) f g))).hom ≫ (hexagonatorReverse a b c).hom ▷ _) :=
    e ▸ inferInstance
  have k₁ := IsMatchedClass.of_comp_right inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  have k₃ := IsMatchedClass.of_comp_left inferInstance k₂
  have k₄ := IsMatchedClass.of_comp_left inferInstance k₃
  have k₅ := IsMatchedClass.of_whiskerLeft (hasMatchedInverse_associatorInv a b c)
    (IsMatchedClass.of_comp_right inferInstance k₄)
  have k₆ := IsMatchedClass.of_comp_left inferInstance k₅
  exact IsMatchedClass.of_whiskerRight (hasMatchedInverse_associatorInv c a' b')
    (IsMatchedClass.of_comp_right inferInstance k₆)

variable [hσ : ∀ a b : ModelWords I, R.IsMatchedClass P (syllepsis a b).hom]

include hS hσ in
/-- A product with an identity of the unit in front can be removed. -/
theorem isMatchedClass_braidingNat_of_tensor_unit (f : a ⟶ a') (c : ModelWords I)
    [R.IsMatchedClass P (braidingNat (tensorHom f (𝟙 (unit : ModelWords I))) (𝟙 c)).hom] :
    R.IsMatchedClass P (braidingNat f (𝟙 c)).hom := by
  have e := isModification.hexagonatorReverse_natural f (𝟙 (unit : ModelWords I)) (𝟙 c)
  simp only [BicatSquare.IsCompatible] at e
  have k : R.IsMatchedClass P (tensorHom f (tensorHom (𝟙 (unit : ModelWords I)) (𝟙 c)) ◁
      (hexagonatorReverse a' unit c).hom ≫
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (braidingNat (𝟙 _) (𝟙 c)))
        (BicatSquare.paste (associatorInvNat f (𝟙 c) (𝟙 _))
          (BicatSquare.tensor (braidingNat f (𝟙 c)) (BicatSquare.id (𝟙 _))))).hom) :=
    e ▸ inferInstance
  have k₁ := IsMatchedClass.of_comp_left inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  have k₃ := IsMatchedClass.of_comp_left inferInstance k₂
  have k₄ := IsMatchedClass.of_comp_left inferInstance k₃
  have k₅ := IsMatchedClass.of_comp_right inferInstance k₄
  have k₆ := IsMatchedClass.of_whiskerLeft
    ((hasMatchedInverse_id a).tensor (hasMatchedInverse_braiding_of_syllepsis unit c)) k₅
  have k₇ := IsMatchedClass.of_comp_left inferInstance k₆
  have k₈ := IsMatchedClass.of_comp_left inferInstance k₇
  have k₉ := IsMatchedClass.of_comp_left inferInstance k₈
  have k₁₀ := IsMatchedClass.of_whiskerLeft (hasMatchedInverse_associatorInv a c unit)
    (IsMatchedClass.of_comp_right inferInstance k₉)
  have k₁₁ := IsMatchedClass.of_comp_left inferInstance k₁₀
  have k₁₂ : R.IsMatchedClass P (tensorHom₂ (braidingNat f (𝟙 c)).hom
      (BicatSquare.id (𝟙 (unit : ModelWords I))).hom) :=
    IsMatchedClass.of_comp_right inferInstance k₁₁
  apply IsMatchedClass.of_tensor_unit
  let ζ := BicatSquare.id (𝟙 (unit : ModelWords I))
  have hz : tensorHom₂ (braidingNat f (𝟙 c)).hom (𝟙 (𝟙 (unit : ModelWords I))) =
      tensorHom₂ (𝟙 _) (λ_ (𝟙 (unit : ModelWords I))).inv ≫
        tensorHom₂ (braidingNat f (𝟙 c)).hom ζ.hom ≫
          tensorHom₂ (𝟙 _) (ζ.inv ≫ (λ_ (𝟙 (unit : ModelWords I))).hom) := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  rw [hz]
  exact inferInstance

end HexagonatorReverse

section HexagonatorForward

variable [hF : ∀ a b c : ModelWords I, R.IsMatchedClass P (hexagonatorForward a b c).hom]

include hF in
/-- An identity of a product behind is matched when those of its factors are. -/
theorem isMatchedClass_braidingNat_idTensor (f : a ⟶ a') (b c : ModelWords I)
    [R.IsMatchedClass P (braidingNat f (𝟙 b)).hom]
    [R.IsMatchedClass P (braidingNat f (𝟙 c)).hom] :
    R.IsMatchedClass P (braidingNat f (𝟙 (tensorObj b c))).hom := by
  have e := isModification.hexagonatorForward_natural f (𝟙 b) (𝟙 c)
  simp only [BicatSquare.IsCompatible] at e
  have k : R.IsMatchedClass P ((BicatSquare.paste (associatorNat f (𝟙 b) (𝟙 c))
      (BicatSquare.paste (braidingNat f (tensorHom (𝟙 b) (𝟙 c)))
        (associatorNat (𝟙 b) (𝟙 c) f))).hom ≫ (hexagonatorForward a b c).hom ▷ _) :=
    e ▸ inferInstance
  have k₁ := IsMatchedClass.of_comp_right inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  have k₃ := IsMatchedClass.of_comp_left inferInstance k₂
  have k₄ := IsMatchedClass.of_comp_left inferInstance k₃
  have k₅ := IsMatchedClass.of_whiskerLeft (hasMatchedInverse_associator a b c)
    (IsMatchedClass.of_comp_right inferInstance k₄)
  have k₆ := IsMatchedClass.of_comp_left inferInstance k₅
  have k₇ : R.IsMatchedClass P (braidingNat f (tensorHom (𝟙 b) (𝟙 c))).hom :=
    IsMatchedClass.of_whiskerRight (hasMatchedInverse_associator b c a')
      (IsMatchedClass.of_comp_right inferInstance k₆)
  exact isMatchedClass_braidingNat_of_iso (Iso.refl f) (tensorId b c)

end HexagonatorForward

end Canon.SymmetricMonoidalComputad.LayerReading
