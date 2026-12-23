import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.UnitScalars
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Inverses
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.NaturalityUnit

/-!
# The syllepsis is matched

The equations (SM6.ii) and (SM7) reduce the syllepsis of two words to those of letters and the
unit. At two units, (SM6.ii) makes it twice itself while naturality at the left unitor makes it
once, so the scalar by which it differs from a matched cell is matched.

## Main results

* `isMatchedClass_syllepsis`.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open SymmetricMonoidalPresentation

universe w v u t

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {Q : SymmetricMonoidalPresentation.{t}} {I : Q.Model B} {G : List Q.Obj → List Q.Obj → Type t}
  {layerHom : ∀ {L L' : List Q.Obj}, G L L' → (nest I.obj L ⟶ nest I.obj L')}
  {P : ∀ {L L' : List Q.Obj} {p q : Layers G L L'},
    (p.eval I.obj layerHom ≅ q.eval I.obj layerHom) → Prop}
  {gen : ∀ {a b : Word Q.Obj}, Q.Hom a b → ∀ l : List Q.Obj, Layers G (a.flatten l) (b.flatten l)}
  {genSquare : ∀ {a b : Word Q.Obj} (h : Q.Hom a b) (l : List Q.Obj),
      BicatSquare (a.reading I.obj l) (b.reading I.obj l) (tensorHom (I.hom h) (𝟙 (nest I.obj l)))
        ((gen h l).eval I.obj layerHom)}
  [hR : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsSlidingReading P]
  (hinv : ∀ (x y : Q.Obj) (l : List Q.Obj), P ((Move.involution x y l).eval I.obj layerHom))

include hR hinv

/-- The syllepsis of the opposite pair is matched with that of a pair. -/
theorem IsMatchedClass.syllepsis_symm {a b : ModelWords I}
    (hab : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (syllepsis a b).hom) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (syllepsis b a).hom := by
  have h := SymmetricMonoidalBicategory.sm7 a b
  simp only [SM7, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerRightIso_hom, Category.assoc] at h
  replace h := (congrArg (fun η => (LayerReading.ofGenerators (obj := I.obj) gen
    genSquare).IsMatchedClass P η) h).mp inferInstance
  replace h := IsMatchedClass.of_comp_left (by infer_instance) h
  repeat first
    | replace h := IsMatchedClass.of_comp_left (by infer_instance) h
    | replace h := IsMatchedClass.of_comp_right (by infer_instance) h
  exact IsMatchedClass.of_whiskerLeft (hasMatchedInverse_braiding hinv a b) h

omit hinv in
/-- The syllepsis of the unit with a letter is matched. -/
theorem isMatchedClass_syllepsis_unit_letter (x : Q.Obj) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (syllepsis (unit : ModelWords I) (ClassWords.mk (.of x))).hom := by
  have := isMatchedClass_braidingUnitSplit_letter (gen := gen) (genSquare := genSquare) (P := P) x
  have h := isMatchedClass_unitBraidingSplit (gen := gen) (genSquare := genSquare) (P := P) x
  simp only [unitBraidingSplit, WeakInverse.isoInv,
    Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Bicategory.whiskerLeft_comp] at h
  repeat first
    | replace h := IsMatchedClass.of_comp_left (by infer_instance) h
    | replace h := IsMatchedClass.of_comp_right (by infer_instance) h
  exact (IsMatchedClass.of_whiskerRight
    ((hasMatchedInverse_leftUnitor _).comp (hasMatchedInverse_rightUnitor _)) h).inverse
      (Iso.inv_hom_id _)

/-- The syllepsis with a product in the first place is matched when those with the factors are. -/
theorem isMatchedClass_syllepsis_tensor (a b c : ModelWords I)
    [(LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (syllepsis c a).hom]
    [(LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (syllepsis c b).hom] :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (syllepsis (tensorObj a b) c).hom := by
  have h := isMatchedClass_hexagonatorReverse (P := P) (gen := gen) (genSquare := genSquare) a b c
  rw [SymmetricMonoidalBicategory.sm6ii a b c] at h
  simp only [WeakInverse.isoInv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight] at h
  repeat first
    | replace h := IsMatchedClass.of_comp_left (by infer_instance) h
    | replace h := IsMatchedClass.of_comp_right (by infer_instance) h
  replace h := IsMatchedClass.of_whiskerRight
    (((hasMatchedInverse_id a).tensor (hasMatchedInverse_braiding hinv b c)).comp
      ((hasMatchedInverse_associatorInv a c b).comp
        ((hasMatchedInverse_braiding hinv a c).tensor (hasMatchedInverse_id b)))) h
  exact (IsMatchedClass.of_whiskerRight (hasMatchedInverse_associator a b c)
    (IsMatchedClass.of_whiskerLeft (hasMatchedInverse_associatorInv a b c) h)).inverse
      (Iso.inv_hom_id _)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 4000000 in
-- The equation (SM6.ii) unfolds to a long pasting.
/-- The syllepsis of two units is matched. -/
theorem isMatchedClass_syllepsis_unit :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (syllepsis (unit : ModelWords I) unit).hom := by
  have := isMatchedClass_braidingUnitSplit_unit (gen := gen) (genSquare := genSquare) (P := P)
  have hr : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (rightUnitorUnitIso (B := ModelWords I)).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_inv]
    infer_instance
  let e : SymmetricMonoidalBicategoryData.braiding (unit : ModelWords I) unit ≅ 𝟙 _ :=
    braidingUnitSplit unit ≪≫ whiskerLeftIso _ rightUnitorUnitIso.symm ≪≫
      (SymmetricMonoidalBicategoryData.rightUnitor (unit : ModelWords I)).counit
  let σ₀ : 𝟙 (tensorObj (unit : ModelWords I) unit) ≅ _ := (whiskerRightIso e _ ≪≫ λ_ _ ≪≫ e).symm
  have hσ₀ : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P σ₀.hom :=
    inferInstance
  obtain ⟨z, hz⟩ := exists_centralEnds (syllepsis (unit : ModelWords I) unit ≪≫ σ₀.symm)
  have hσ : syllepsis (unit : ModelWords I) unit = z.act σ₀ := by
    ext
    simp [CentralEnds.act, hz, unitors_equal, unitors_inv_equal]
  -- The braiding is natural at the left unitor of the unit, in either variable.
  have : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitIso (unit : ModelWords I)).hom :=
    isMatchedClass_braidingUnitIso_of_braidingUnitSplit _
  have := isMatchedClass_braidingNat_unit_leftUnitor (unit : ModelWords I) this
  have := isMatchedClass_braidingNat_tensor_leftUnitor (gen := gen) (genSquare := genSquare)
    (P := P) (unit : ModelWords I) unit
  have := isMatchedClass_braidingUnitIso_of_nat (tensorObj (unit : ModelWords I) unit)
    (hasMatchedInverse_braiding (gen := gen) (genSquare := genSquare) hinv _ _)
  let l := (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom
  have hl := isMatchedClass_braidingNat_unit (gen := gen) (genSquare := genSquare) (P := P) l
  -- By naturality the syllepsis at the square of the unit differs by the same scalar.
  have k : whiskerLeftIso (tensorHom l (𝟙 unit)) (syllepsis (unit : ModelWords I) unit) ≪≫
        BicatSquare.paste (braidingNat l (𝟙 unit)) (braidingNat (𝟙 unit) l) =
      BicatSquare.id (tensorHom l (𝟙 unit)) ≪≫ whiskerRightIso (syllepsis _ _) _ :=
    Iso.ext (SymmetricMonoidalBicategory.isModification.syllepsis_natural l (𝟙 unit))
  rw [hσ, z.whiskerLeftIso_act, z.act_trans] at k
  replace k := congrArg z.symm.act k
  rw [z.symm_act_act, ← z.symm.trans_act, ← z.symm.whiskerRightIso_act] at k
  have hk := congrArg Iso.hom k
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] at hk
  replace hk := (congrArg (fun η => (LayerReading.ofGenerators (obj := I.obj) gen
    genSquare).IsMatchedClass P η) hk).mp inferInstance
  repeat first
    | replace hk := IsMatchedClass.of_comp_left (by infer_instance) hk
    | replace hk := IsMatchedClass.of_comp_right (by infer_instance) hk
  have hτ₀ := IsMatchedClass.of_whiskerRight
    ((hasMatchedInverse_leftUnitor (unit : ModelWords I)).tensor (hasMatchedInverse_id _)) hk
  have hτ := (z.act_symm_act
    (syllepsis (tensorObj (unit : ModelWords I) unit) unit)).symm
  generalize z.symm.act (syllepsis (tensorObj (unit : ModelWords I) unit) unit) = τ₀ at hτ hτ₀
  -- So (SM6.ii) leaves that scalar.
  have h := isMatchedClass_hexagonatorReverse (P := P) (gen := gen) (genSquare := genSquare)
    (unit : ModelWords I) unit unit
  rw [SymmetricMonoidalBicategory.sm6ii (unit : ModelWords I) unit unit] at h
  simp only [WeakInverse.isoInv,
    hσ, hτ, CentralEnds.symm_act,
    CentralEnds.act_trans, CentralEnds.trans_act, CentralEnds.whiskerLeftIso_act,
    CentralEnds.whiskerRightIso_act, CentralEnds.tensorIso_act_unit,
    CentralEnds.tensorIso_unit_act, CentralEnds.symm_act_act] at h
  simp only [CentralEnds.act, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight] at h
  repeat first
    | replace h := IsMatchedClass.of_comp_left (by infer_instance) h
    | replace h := IsMatchedClass.of_comp_right (by infer_instance) h
  have := IsMatchedClass.of_whiskerRight
    ((hasMatchedInverse_associatorInv _ _ _).comp
      ((hasMatchedInverse_braiding hinv _ _).comp (hasMatchedInverse_associatorInv _ _ _))) h
  have hn := congrArg Iso.hom (z.natural
    (SymmetricMonoidalBicategoryData.leftUnitor (tensorObj (unit : ModelWords I) unit)).hom)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hn
  replace hn := (congrArg (fun η => (LayerReading.ofGenerators (obj := I.obj) gen
    genSquare).IsMatchedClass P η) hn).mp inferInstance
  repeat first
    | replace hn := IsMatchedClass.of_comp_left (by infer_instance) hn
    | replace hn := IsMatchedClass.of_comp_right (by infer_instance) hn
  have := IsMatchedClass.of_whiskerLeft (hasMatchedInverse_leftUnitor _) hn
  rw [hσ]
  simp only [CentralEnds.act, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  infer_instance

/-- The syllepsis is matched. -/
theorem isMatchedClass_syllepsis : ∀ a b : ModelWords I,
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P (syllepsis a b).hom
  | ⟨v⟩, ⟨w⟩ => by
    suffices h : ∀ v w : Word Q.Obj,
        (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
          (syllepsis (ClassWords.mk v : ModelWords I) (ClassWords.mk w)).hom from h v w
    clear v w
    intro v
    induction v with
    | tensor p q hp hq =>
      intro w
      have := IsMatchedClass.syllepsis_symm hinv (hp w)
      have := IsMatchedClass.syllepsis_symm hinv (hq w)
      exact isMatchedClass_syllepsis_tensor hinv (⟨p⟩ : ModelWords I) ⟨q⟩ ⟨w⟩
    | unit =>
      intro w
      induction w with
      | unit => exact isMatchedClass_syllepsis_unit hinv
      | of x => exact isMatchedClass_syllepsis_unit_letter x
      | tensor p q hp hq =>
        exact IsMatchedClass.syllepsis_symm hinv
          (isMatchedClass_syllepsis_tensor hinv (⟨p⟩ : ModelWords I) ⟨q⟩ unit)
    | of x =>
      intro w
      induction w with
      | unit =>
        exact IsMatchedClass.syllepsis_symm hinv (isMatchedClass_syllepsis_unit_letter x)
      | of y => exact isMatchedClass_syllepsis_letters hinv x y
      | tensor p q hp hq =>
        exact IsMatchedClass.syllepsis_symm hinv
          (isMatchedClass_syllepsis_tensor hinv (⟨p⟩ : ModelWords I) ⟨q⟩ (ClassWords.mk (.of x)))

end Canon.SymmetricMonoidalComputad.LayerReading
