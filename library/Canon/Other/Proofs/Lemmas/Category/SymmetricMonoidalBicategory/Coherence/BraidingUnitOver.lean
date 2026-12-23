import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LeftUnitPentagon
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.UnitCubes

/-!
# The braiding with the unit over the factor

A braiding with the unit followed by the left unitor is the inverse of the right unitor, and the
hexagonator with a unit in the middle lies over the two remaining factors.

## Main definitions

* `braidingOver`: the braiding with the unit over the factor.

## Main results

* `isOver_hexagonatorForward_unit_unit`: the hexagonator with two units, over the factor.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

section

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- A 2-cell cancelled against an equivalence gives the cell back. -/
theorem cancelEquivalence_whiskerRight {f g : a ⟶ b} (e : b ≌ c) (p : f ≫ e.hom ≅ g ≫ e.hom) :
    (cancelEquivalence e p).hom ▷ e.hom = p.hom := by
  have hη : e.unit.hom ▷ e.hom = 𝟙 _ ⊗≫ e.hom ◁ e.counit.inv ⊗≫ 𝟙 _ := by
    calc e.unit.hom ▷ e.hom = leftZigzag e.unit.hom e.counit.hom ⊗≫ e.hom ◁ e.counit.inv ⊗≫
          𝟙 _ := by
          rw [show leftZigzag e.unit.hom e.counit.hom ⊗≫ e.hom ◁ e.counit.inv ⊗≫ 𝟙 _ =
            e.unit.hom ▷ e.hom ⊗≫ e.hom ◁ (e.counit.hom ≫ e.counit.inv) ⊗≫ 𝟙 _ by
              simp only [leftZigzag, Bicategory.whiskerLeft_comp]; bicategory]
          rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [e.left_triangle_hom]; bicategory
  have hη' : e.unit.inv ▷ e.hom = 𝟙 _ ⊗≫ e.hom ◁ e.counit.hom ⊗≫ 𝟙 _ := by
    calc e.unit.inv ▷ e.hom = e.unit.inv ▷ e.hom ⊗≫ leftZigzag e.unit.hom e.counit.hom ⊗≫
          𝟙 _ := by rw [e.left_triangle_hom]; bicategory
      _ = (e.unit.inv ≫ e.unit.hom) ▷ e.hom ⊗≫ e.hom ◁ e.counit.hom ⊗≫ 𝟙 _ := by
          simp only [leftZigzag, comp_whiskerRight]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  simp only [cancelEquivalence, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (e.unit.hom ▷ e.hom) ⊗≫ p.hom ▷ (e.inv ≫ e.hom) ⊗≫
          g ◁ (e.unit.inv ▷ e.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((f ≫ e.hom) ◁ e.counit.inv ≫ p.hom ▷ (e.inv ≫ e.hom)) ⊗≫
          (g ≫ e.hom) ◁ e.counit.hom ⊗≫ 𝟙 _ := by rw [hη, hη']; bicategory
    _ = 𝟙 _ ⊗≫ p.hom ⊗≫ (g ≫ e.hom) ◁ (e.counit.inv ≫ e.counit.hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A left inverse obtained from an equivalence cancels back to the cell it comes from. -/
theorem equivalence_whiskerLeft_cancel (e : a ≌ b) {X : b ⟶ a} (I : e.hom ≫ X ≅ 𝟙 a) :
    e.hom ◁ ((λ_ X).symm ≪≫ whiskerRightIso e.counit.symm X ≪≫ α_ e.inv e.hom X ≪≫
        whiskerLeftIso e.inv I ≪≫ ρ_ e.inv).hom ≫ e.unit.inv = I.hom := by
  have z := isZigzag_equivalence e
  simp only [IsZigzag, Iso.symm_hom] at z
  have hη : e.hom ◁ e.counit.inv = 𝟙 _ ⊗≫ e.unit.hom ▷ e.hom ⊗≫ 𝟙 _ := by
    calc e.hom ◁ e.counit.inv = 𝟙 _ ⊗≫ (e.unit.hom ≫ e.unit.inv) ▷ e.hom ⊗≫
          e.hom ◁ e.counit.inv ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ e.unit.hom ▷ e.hom ⊗≫
            (e.unit.inv ▷ e.hom ≫ (λ_ e.hom).hom) ⊗≫ e.hom ◁ e.counit.inv ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ e.unit.hom ▷ e.hom ⊗≫ e.hom ◁ (e.counit.hom ≫ e.counit.inv) ⊗≫ 𝟙 _ := by
          rw [z]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (e.hom ◁ e.counit.inv) ▷ X ⊗≫ (e.hom ≫ e.inv) ◁ I.hom ⊗≫ e.unit.inv := by
          bicategory
    _ = 𝟙 _ ⊗≫ (e.unit.hom ▷ (e.hom ≫ X) ≫ (e.hom ≫ e.inv) ◁ I.hom) ⊗≫ e.unit.inv := by
          rw [hη]; bicategory
    _ = 𝟙 _ ⊗≫ I.hom ⊗≫ (e.unit.hom ≫ e.unit.inv) := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A 2-cell with a unit tensored on is determined by that. -/
theorem tensorHom₂_untensorUnit {a b : M} {f g : a ⟶ b}
    (p : tensorHom f (𝟙 unit) ≅ tensorHom g (𝟙 unit)) :
    tensorHom₂ (untensorUnit p).hom (𝟙 (𝟙 (unit : M))) = p.hom := by
  refine whiskerLeft_injective_of_iso (rightUnitor a).counit ?_
  rw [← cancel_epi (rightUnitorNat f).hom, ← cancel_mono (rightUnitorNat g).inv]
  have h := cancelEquivalence_whiskerRight (rightUnitor b)
    (rightUnitorNat f ≪≫ whiskerLeftIso _ p ≪≫ (rightUnitorNat g).symm)
  have n : BicatSquare.IsNatural (rightUnitorNat f) (rightUnitorNat g) (untensorUnit p).hom
      (tensorHom₂ (untensorUnit p).hom (𝟙 (𝟙 (unit : M)))) :=
    isTransformation.rightUnitorNat_natural (untensorUnit p).hom
  simp only [BicatSquare.IsNatural] at n
  rw [← n]
  simpa [untensorUnit] using h

/-- The braiding with the unit lies over the factor as the inverse of its right unitor. -/
abbrev braidingOver (x : M) : braiding x unit ≫ (leftUnitor x).hom ≅ (rightUnitor x).inv :=
  (λ_ _).symm ≪≫ whiskerRightIso (rightUnitor x).counit.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (braidingUnitIso x) ≪≫ ρ_ _

/-- The braiding with the unit over the factor cancels to the braiding with the unit between the
unitors. -/
theorem braidingOver_cancel (x : M) :
    (rightUnitor x).hom ◁ (braidingOver x).hom ≫ (rightUnitor x).unit.inv =
      (braidingUnitIso x).hom := by
  exact equivalence_whiskerLeft_cancel (rightUnitor x) (braidingUnitIso x)

open BicatOver in
/-- The braiding with the unit over the factor, tensored with a unit, is the middle unit cell
behind the cell from which the braiding with the unit is derived. -/
theorem exists_tensorRight_braidingOver (x : M) :
    ∃ q : (associator x unit unit).hom ≫ tensorHom (𝟙 x) (leftUnitor unit).hom ≅
        tensorHom (braiding x unit ≫ (leftUnitor x).hom) (𝟙 unit),
      BicatOver.tensorRight (braidingOver x) unit =
          compTensorRight (braiding x unit) (leftUnitor x).hom unit ≪≫ q.symm ≪≫
            middleUnitOver x unit ∧
        q.hom ▷ braiding x unit =
          (α_ (associator x unit unit).hom (tensorHom (𝟙 x) (leftUnitor unit).hom)
              (braiding x unit) ≪≫
            whiskerLeftIso (associator x unit unit).hom
              (braidingNat (𝟙 x) (leftUnitor unit).hom) ≪⊗≫
            whiskerLeftIso ((associator x unit unit).hom ≫ braiding x (tensorObj unit unit))
              (leftUnit unit x) ≪⊗≫
            whiskerRightIso (hexagonatorForward x unit unit)
              (leftUnitor (tensorObj unit x)).hom ≪⊗≫
            whiskerLeftIso (tensorHom (braiding x unit) (𝟙 unit) ≫ (associator unit x unit).hom)
              (leftUnitorNat (braiding x unit)) ≪⊗≫
            whiskerLeftIso (tensorHom (braiding x unit) (𝟙 unit))
              (whiskerRightIso (leftUnit x unit).symm (braiding x unit)) ≪⊗≫
            whiskerRightIso (compTensorRight (braiding x unit) (leftUnitor x).hom unit)
              (braiding x unit)).hom := by
  refine ⟨_, ?_, cancelEquivalence_whiskerRight
    { hom := braiding x unit
      inv := braiding unit x
      unit := syllepsis x unit
      counit := adjointifyCounit (syllepsis x unit) (syllepsis unit x).symm
      left_triangle := adjointifyCounit_left_triangle _ _ } _⟩
  ext
  refine whiskerLeft_injective_of_iso
    ((WeakInverse.ofEquivalence (rightUnitor x)).tensorRight unit).counit ?_
  rw [← cancel_mono (cancelTensorRight (rightUnitor x).unit.symm (unit : M)).hom]
  rw [tensorRight_whiskerLeft_cancel (braidingOver_cancel x) unit]
  simp only [braidingUnitIso]
  erw [tensorHom₂_untensorUnit]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, comp₃TensorRight]
  rw [← middleUnitOver_cancel]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      Category.comp_id,
    Bicategory.whiskerLeft_comp, compTensorRight, cancelTensorRight, Iso.trans_inv, Iso.symm_inv,
    Iso.trans_hom, Iso.symm_hom]

open BicatOver in
/-- The hexagonator with two units lies over the braided factor. -/
theorem isOver_hexagonatorForward_unit_unit (x : M) :
    IsOver (hexagonatorForward x unit unit).hom
      (comp (postComp (middleUnitOver x unit) (braiding x unit))
        (comp (braidingNat (𝟙 x) (leftUnitor unit).hom).symm
          (leftUnitOver unit x)))
      (comp (postComp (BicatOver.tensorRight (braidingOver x) unit) (braiding x unit))
        (comp (postComp (leftUnitOver x unit) (braiding x unit))
          (leftUnitorNat (braiding x unit)))) := by
  obtain ⟨q, hT, hq⟩ := exists_tensorRight_braidingOver x
  rw [hT]
  simp only [IsOver]
  generalize middleUnitOver x unit = m
  generalize compTensorRight (braiding x unit) (leftUnitor x).hom unit = k at hq ⊢
  simp only [leftUnitOver]
  generalize braidingNat (𝟙 x) (leftUnitor (unit : M)).hom = N at hq ⊢
  generalize leftUnit (unit : M) x = L at hq ⊢
  generalize leftUnit x (unit : M) = L' at hq ⊢
  generalize leftUnitorNat (braiding x unit) = n at hq ⊢
  generalize hexagonatorForward x unit unit = R at hq ⊢
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso,
    whiskerRightIso] at hq ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ (associator x unit unit).hom ◁ braiding x (tensorObj unit unit) ◁ L.inv ⊗≫
          (associator x unit unit).hom ◁ N.inv ⊗≫
          (q.hom ≫ q.inv ≫ m.hom) ▷ braiding x unit := by
        rw [Iso.hom_inv_id_assoc]; bicategory
    _ = 𝟙 _ ⊗≫ (associator x unit unit).hom ◁ braiding x (tensorObj unit unit) ◁ L.inv ⊗≫
          (associator x unit unit).hom ◁ N.inv ⊗≫
          (q.hom ▷ braiding x unit) ⊗≫ (q.inv ≫ m.hom) ▷ braiding x unit := by bicategory
    _ = 𝟙 _ ⊗≫ (associator x unit unit).hom ◁ braiding x (tensorObj unit unit) ◁ L.inv ⊗≫
          (associator x unit unit).hom ◁ (N.inv ≫ N.hom) ⊗≫
          (associator x unit unit).hom ◁ braiding x (tensorObj unit unit) ◁ L.hom ⊗≫
          R.hom ▷ (leftUnitor (tensorObj unit x)).hom ⊗≫
          tensorHom (braiding x unit) (𝟙 unit) ◁ (associator unit x unit).hom ◁ n.hom ⊗≫
          tensorHom (braiding x unit) (𝟙 unit) ◁ L'.inv ▷ braiding x unit ⊗≫
          k.hom ▷ braiding x unit ⊗≫ (q.inv ≫ m.hom) ▷ braiding x unit := by
        rw [hq]; bicategory
    _ = 𝟙 _ ⊗≫ (associator x unit unit).hom ◁ braiding x (tensorObj unit unit) ◁
            (L.inv ≫ L.hom) ⊗≫
          R.hom ▷ (leftUnitor (tensorObj unit x)).hom ⊗≫
          tensorHom (braiding x unit) (𝟙 unit) ◁ (associator unit x unit).hom ◁ n.hom ⊗≫
          tensorHom (braiding x unit) (𝟙 unit) ◁ L'.inv ▷ braiding x unit ⊗≫
          k.hom ▷ braiding x unit ⊗≫ (q.inv ≫ m.hom) ▷ braiding x unit := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Canon.SymmetricMonoidalBicategoryData
