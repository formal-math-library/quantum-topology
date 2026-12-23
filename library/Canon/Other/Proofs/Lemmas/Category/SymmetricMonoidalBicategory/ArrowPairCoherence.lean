import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ArrowPair

/-!
# Images of coherence cells among pairs of 2-cells

For homomorphism data into squares and pairs of 2-cells whose comparison cells are compatible,
the equations (HTA1), (HTA2), (BHA1) and (SHA1) each contain the image of one coherence cell
among cells known to be compatible, so that image is compatible too.
-/

universe w v u w₀ v₀ u₀

namespace Canon.ArrowPair

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {B : Type u₀} [Bicategory.{w₀, v₀} B] [SymmetricMonoidalBicategoryData B] {C : Type u}
  [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]

/-- Homomorphism data into pairs whose comparison cells are compatible. -/
class IsCompatibleData (F : SymmetricMonoidalHomomorphismData B (ArrowPair C)) : Prop where
  /-- The comparisons at identities are compatible. -/
  mapId : ∀ a : B, IsCompatiblePair (F.mapId a).hom
  /-- The comparisons at composites are compatible. -/
  mapComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), IsCompatiblePair (F.mapComp f g).hom
  /-- The squares of `χ` are compatible. -/
  tensorComparisonNat : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
    IsCompatiblePair (F.tensorComparisonNat f g).hom
  /-- The cells `ω` are compatible. -/
  associativityCell : ∀ a b c : B, IsCompatiblePair (F.associativityCell a b c).hom
  /-- The cells `γ` are compatible. -/
  leftUnitCell : ∀ a : B, IsCompatiblePair (F.leftUnitCell a).hom
  /-- The cells `δ` are compatible. -/
  rightUnitCell : ∀ a : B, IsCompatiblePair (F.rightUnitCell a).hom
  /-- The cells `u` are compatible. -/
  braidingCell : ∀ a b : B, IsCompatiblePair (F.braidingCell a b).hom

variable {F : SymmetricMonoidalHomomorphismData B (ArrowPair C)} [IsCompatibleData F]

/-- The comparisons at identities are compatible. -/
instance mapId_hom (a : B) : IsCompatiblePair (F.mapId a).hom := IsCompatibleData.mapId a

/-- The comparisons at composites are compatible. -/
instance mapComp_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    IsCompatiblePair (F.mapComp f g).hom :=
  IsCompatibleData.mapComp f g

/-- The squares of `χ` are compatible. -/
instance tensorComparisonNat_hom {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    IsCompatiblePair (F.tensorComparisonNat f g).hom :=
  IsCompatibleData.tensorComparisonNat f g

/-- The cells `ω` are compatible. -/
instance associativityCell_hom (a b c : B) : IsCompatiblePair (F.associativityCell a b c).hom :=
  IsCompatibleData.associativityCell a b c

/-- The cells `γ` are compatible. -/
instance leftUnitCell_hom (a : B) : IsCompatiblePair (F.leftUnitCell a).hom :=
  IsCompatibleData.leftUnitCell a

/-- The cells `δ` are compatible. -/
instance rightUnitCell_hom (a : B) : IsCompatiblePair (F.rightUnitCell a).hom :=
  IsCompatibleData.rightUnitCell a

/-- The cells `u` are compatible. -/
instance braidingCell_hom (a b : B) : IsCompatiblePair (F.braidingCell a b).hom :=
  IsCompatibleData.braidingCell a b

set_option maxHeartbeats 2000000 in
-- The pasting in (HTA1) is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- Under (HTA1) the image of the pentagonator is compatible. -/
theorem isCompatiblePair_map₂_pentagonator {a b c d : B} (h : F.HTA1 a b c d) :
    IsCompatiblePair (F.map₂ (pentagonator a b c d).hom) := by
  dsimp only [SymmetricMonoidalHomomorphismData.HTA1, bicategoricalComp] at h
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, id_whiskerRight,
    whiskerLeft_comp, Category.assoc, Category.id_comp, Category.comp_id] at h
  have hr := (congrArg IsCompatiblePair h).mp inferInstance
  simp only [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at hr
  exact ((hr.of_whiskerLeft (((WeakInverse.ofEquivalence
    (F.tensorComparison a b)).tensorRight (F.obj c)).tensorRight (F.obj d)).counit).of_whiskerLeft
      ((WeakInverse.ofEquivalence
        (F.tensorComparison (tensorObj a b) c)).tensorRight (F.obj d)).counit).of_whiskerLeft
          (F.tensorComparison (tensorObj (tensorObj a b) c) d).counit

set_option maxHeartbeats 2000000 in
-- The pasting in (HTA2) is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- Under (HTA2) the image of the middle unit cell is compatible. -/
theorem isCompatiblePair_map₂_middleUnit {a b : B} (h : F.HTA2 a b) :
    IsCompatiblePair (F.map₂ (middleUnit a b).hom) := by
  dsimp only [SymmetricMonoidalHomomorphismData.HTA2, bicategoricalComp] at h
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, id_whiskerRight,
    whiskerLeft_comp, Category.assoc, Category.id_comp, Category.comp_id] at h
  have hr := (congrArg IsCompatiblePair h).mp inferInstance
  simp only [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at hr
  exact hr.of_whiskerLeft (F.tensorComparison a b).counit

set_option maxHeartbeats 2000000 in
-- The pasting in (BHA1) is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- Under (BHA1) the image of the inverse hexagonator `R` is compatible. -/
theorem isCompatiblePair_map₂_hexagonatorForward {a b c : B} (h : F.BHA1 a b c) :
    IsCompatiblePair (F.map₂ (hexagonatorForward a b c).inv) := by
  dsimp only [SymmetricMonoidalHomomorphismData.BHA1, bicategoricalComp] at h
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, id_whiskerRight,
    whiskerLeft_comp, Category.assoc, Category.id_comp, Category.comp_id] at h
  have hr := (congrArg IsCompatiblePair h).mp inferInstance
  simp only [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at hr
  exact (hr.of_whiskerLeft ((WeakInverse.ofEquivalence
    (F.tensorComparison a b)).tensorRight (F.obj c)).counit).of_whiskerLeft
      (F.tensorComparison (tensorObj a b) c).counit

set_option maxHeartbeats 2000000 in
-- The pasting in (SHA1) is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- Under (SHA1) the image of the syllepsis is compatible. -/
theorem isCompatiblePair_map₂_syllepsis {a b : B} (h : F.SHA1 a b) :
    IsCompatiblePair (F.map₂ (syllepsis a b).hom) := by
  dsimp only [SymmetricMonoidalHomomorphismData.SHA1, bicategoricalComp] at h
  simp only [BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom,
    id_whiskerRight,
    whiskerLeft_comp, Category.assoc, Category.id_comp, Category.comp_id] at h
  have hr := (congrArg IsCompatiblePair h).mp inferInstance
  simp only [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at hr
  exact hr.of_whiskerLeft (F.tensorComparison a b).counit

end Canon.ArrowPair
