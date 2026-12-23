import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchangeToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.HexagonUnitOver

/-!
# The exchange with the unit over the other two factors

An exchange with the unit, followed by the left unitor, is the composite of the middle unit cell,
the braiding with the unit and the left unit cell over the other two factors.

## Main definitions

* `swapUnitOver`: the exchange with the unit over the other two factors.

## Main results

* `swapHeadLeftUnitor_eq_swapUnitOver`: it is the cell of a slide past the unit.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- The triangle identity passes to a composite of two inverses. -/
theorem isZigzag_comp {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b} {i : WeakInverse f f'}
    {j : WeakInverse g g'} (hi : IsZigzag i.unit.symm i.counit)
    (hj : IsZigzag j.unit.symm j.counit) :
    IsZigzag (i.comp j).unit.symm (i.comp j).counit := by
  simp only [IsZigzag, Iso.symm_hom] at hi hj ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (j.unit.inv ▷ (f' ≫ f)) ▷ g ⊗≫ (i.unit.inv ▷ f ≫ (λ_ f).hom) ▷ g ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ f ◁ ((j.unit.inv ▷ (f' ≫ f) ≫ 𝟙 b ◁ i.counit.hom) ▷ g) ⊗≫ 𝟙 _ := by
      rw [hi]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ ((g ≫ g') ◁ i.counit.hom) ▷ g ⊗≫
          f ◁ (j.unit.inv ▷ g ≫ (λ_ g).hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hj]; bicategory

namespace BicatOver

/-- The comparison of two inverses lies over the comparison of their 1-morphisms. -/
theorem isOver_isoInv {f g : a ⟶ b} {f' g' : b ⟶ a} (i : WeakInverse f f') (j : WeakInverse g g')
    (p : f ≅ g) (hj : IsZigzag j.unit.symm j.counit) :
    IsOver (WeakInverse.isoInv i j p).hom i.counit (whiskerLeftIso g' p ≪≫ j.counit) := by
  simp only [IsZigzag, Iso.symm_hom] at hj
  have hg : j.unit.hom ▷ g ⊗≫ g ◁ j.counit.hom = 𝟙 _ ⊗≫ 𝟙 g ⊗≫ 𝟙 _ := by
    calc _ = j.unit.hom ▷ g ⊗≫ ((α_ g g' g).hom ≫ g ◁ j.counit.hom ≫ (ρ_ g).hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = (j.unit.hom ≫ j.unit.inv) ▷ g ⊗≫ 𝟙 _ := by rw [← hj]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  simp only [IsOver, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ f' ◁ j.unit.hom ▷ f ⊗≫ f' ◁ p.inv ▷ (g' ≫ f) ⊗≫
          (i.counit.hom ▷ (g' ≫ f) ≫ 𝟙 b ◁ (g' ◁ p.hom ≫ j.counit.hom)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ j.unit.hom ▷ f ⊗≫
          f' ◁ (p.inv ▷ (g' ≫ f) ≫ f ◁ (g' ◁ p.hom ≫ j.counit.hom)) ⊗≫ i.counit.hom := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ (j.unit.hom ▷ f ≫ (g ≫ g') ◁ p.hom) ⊗≫ f' ◁ g ◁ j.counit.hom ⊗≫
          f' ◁ p.inv ⊗≫ i.counit.hom := by
      rw [← whisker_exchange p.inv]; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ p.hom ⊗≫ f' ◁ (j.unit.hom ▷ g ⊗≫ g ◁ j.counit.hom) ⊗≫
          f' ◁ p.inv ⊗≫ i.counit.hom := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ (p.hom ≫ p.inv) ⊗≫ i.counit.hom := by rw [hg]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end BicatOver

namespace SymmetricMonoidalBicategoryData

open CategoryTheory.Prod SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The exchange with the unit over the other two factors. -/
abbrev swapUnitOver (x z : M) :
    swapHead x unit z ≫ (leftUnitor (tensorObj x z)).hom ≅
      tensorHom (𝟙 x) (leftUnitor z).hom :=
  BicatOver.comp
    (BicatOver.inv (WeakInverse.ofEquivalence (associator x unit z)) (middleUnitOver x z))
    (BicatOver.comp (BicatOver.tensorRight (braidingOver x) z) (leftUnitOver x z))

/-- The inserted unit of a middle unit cell, over the other two factors. -/
theorem isOver_tensorLeftUnitorInv (x z : M) :
    BicatOver.IsOver (tensorLeftUnitorInv x z).hom
      (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).counit
      (BicatOver.comp (cancelTensorRight (rightUnitor x).unit.symm z) (middleUnitOver x z)) := by
  have hz := isZigzag_tensorLeft x (leftUnitor z)
  have hm := middleUnitOver_cancel x z
  delta tensorLeftUnitorInv
  generalize cancelTensorRight (rightUnitor x).unit.symm z = κ at hm ⊢
  generalize WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z)) = i at hz ⊢
  simp only [IsZigzag] at hz
  simp only [BicatOver.IsOver, Iso.trans_hom, whiskerLeftIso_hom]
  rw [hm]
  generalize middleUnit x z = μ
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso,
    whiskerRightIso] at hz ⊢
  calc
    _ = 𝟙 _ ⊗≫ μ.inv ▷ (tensorHom (𝟙 x) (leftUnitor z).inv ≫ tensorHom (𝟙 x) (leftUnitor z).hom) ⊗≫
          (tensorHom (rightUnitor x).hom (𝟙 z) ≫ (associator x unit z).hom) ◁
            (i.unit.inv ▷ tensorHom (𝟙 x) (leftUnitor z).hom ≫ (λ_ _).hom) ⊗≫ μ.hom := by
      bicategory
    _ = 𝟙 _ ⊗≫ (μ.inv ▷ (tensorHom (𝟙 x) (leftUnitor z).inv ≫
            tensorHom (𝟙 x) (leftUnitor z).hom) ≫
          (tensorHom (rightUnitor x).hom (𝟙 z) ≫ (associator x unit z).hom ≫
            tensorHom (𝟙 x) (leftUnitor z).hom) ◁ i.counit.hom) ⊗≫ μ.hom := by
      rw [hz]; bicategory
    _ = i.counit.hom ⊗≫ (μ.inv ≫ μ.hom) := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The braiding with the unit after the right unitor, over the factor. -/
theorem isOver_rightUnitorBraiding (x : M) :
    BicatOver.IsOver (rightUnitorBraiding x).hom
      (BicatOver.comp (rightUnitor x).unit.symm (braidingOver x)) (leftUnitor x).counit := by
  have hb := braidingOver_cancel x
  have hz := (leftUnitor x).left_triangle_hom
  simp only [leftZigzag] at hz
  generalize braidingOver x = bo at hb ⊢
  simp only [BicatOver.IsOver, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [hb, rightUnitorBraiding]
  generalize braidingUnitIso x = b
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ ((rightUnitor x).hom ≫ braiding x unit) ◁
            (leftUnitor x).unit.hom ▷ (leftUnitor x).hom ⊗≫
          (b.hom ▷ ((leftUnitor x).inv ≫ (leftUnitor x).hom) ≫
            𝟙 x ◁ (leftUnitor x).counit.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((rightUnitor x).hom ≫ braiding x unit) ◁
          ((leftUnitor x).unit.hom ▷ (leftUnitor x).hom ⊗≫
            (leftUnitor x).hom ◁ (leftUnitor x).counit.hom) ⊗≫ b.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hz]; bicategory

/-- A cell over an object tensored on the right cancels to the cancellation. -/
theorem tensorRight_trans_tensorId {p q : M} {f : p ⟶ q} {g : q ⟶ p} (e : f ≫ g ≅ 𝟙 p) (z : M) :
    BicatOver.tensorRight e z ≪≫ tensorId p z = cancelTensorRight e z := by
  rw [tensorRight_eq]
  ext
  simp

/-- The exchange with an inserted unit lies over the other two factors. -/
theorem isOver_leftUnitorInvSwapHead (x z : M) :
    BicatOver.IsOver (leftUnitorInvSwapHead x z).hom
      (BicatOver.comp (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).counit
        (swapUnitOver x z))
      (leftUnitor (tensorObj x z)).counit := by
  let ia := WeakInverse.ofEquivalence (associator x unit z)
  let m := middleUnitOver x z
  let bo := BicatOver.tensorRight (braidingOver x) z
  let LU := leftUnitOver x z
  let κ := cancelTensorRight (rightUnitor x).unit.symm z
  let εw := (leftUnitor (tensorObj x z)).counit
  let j := (WeakInverse.ofEquivalence (associator unit x z)).comp
    (.ofEquivalence (leftUnitor (tensorObj x z)))
  have hj : IsZigzag j.unit.symm j.counit :=
    isZigzag_comp (isZigzag_equivalence _) (isZigzag_equivalence _)
  have Ta := (BicatOver.isOver_compTensorRight z (rightUnitor x).unit.symm
    (braidingOver x)).trans_iso (tensorId x z)
  have Tb := ((isOver_rightUnitorBraiding x).tensorRight z).trans_iso (tensorId x z)
  rw [BicatOver.comp_trans, tensorRight_trans_tensorId] at Ta
  rw [tensorRight_trans_tensorId (leftUnitor x).counit] at Tb
  have Tc := BicatOver.isOver_isoInv ((WeakInverse.ofEquivalence (leftUnitor x)).tensorRight z) j
    (leftUnit x z) hj
  have eT : whiskerLeftIso ((leftUnitor (tensorObj x z)).inv ≫ (associator unit x z).inv)
      (leftUnit x z) ≪≫ j.counit =
      BicatOver.comp εw (BicatOver.inv (WeakInverse.ofEquivalence (associator unit x z)) LU) := by
    simp only [j, εw, LU, leftUnitOver]
    generalize leftUnit x z = L
    generalize (leftUnitor (tensorObj x z)).counit = ε
    ext
    dsimp [BicatOver.inv, whiskerLeftIso, whiskerRightIso]
    generalize (associator unit x z).counit = α₀
    bicategory
  rw [eT] at Tc
  have T₂ := Ta.trans (Tb.trans Tc)
  have S₁ := (isOver_tensorLeftUnitorInv x z).whiskerRight (swapUnitOver x z)
  have S₂ := BicatOver.isOver_associator κ m
    (BicatOver.comp (BicatOver.inv ia m) (BicatOver.comp bo LU))
  have S₃ := ((BicatOver.isOver_associator m (BicatOver.inv ia m)
      (BicatOver.comp bo LU)).inv_cells.trans
    (((BicatOver.isOver_unit ia m (by
        have hz := isZigzag_equivalence (associator x unit z)
        simp only [IsZigzag, Iso.symm_hom] at hz
        exact hz)).whiskerRight (BicatOver.comp bo LU)).trans
      (BicatOver.isOver_leftUnitor _))).whiskerLeft κ
  have S₄ := BicatOver.isOver_associator κ bo LU
  have S₅ := T₂.whiskerRight LU
  have S₆ := (BicatOver.isOver_associator εw
      (BicatOver.inv (WeakInverse.ofEquivalence (associator unit x z)) LU) LU).trans
    (((BicatOver.isOver_counit (WeakInverse.ofEquivalence (associator unit x z))
      LU).whiskerLeft εw).trans (BicatOver.isOver_rightUnitor εw))
  convert S₁.trans (S₂.trans (S₃.trans (S₄.inv_cells.trans (S₅.trans S₆)))) using 1
  rw [leftUnitorInvSwapHead]
  generalize tensorLeftUnitorInv x z = TL
  generalize (compTensorRight (rightUnitor x).hom (braiding x unit) z) = C
  generalize WeakInverse.isoInv ((WeakInverse.ofEquivalence (leftUnitor x)).tensorRight z) j
    (leftUnit x z) = I
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The cell by which a factor slides past the unit is the exchange with the unit over the other
two factors. -/
theorem swapHeadLeftUnitor_eq_swapUnitOver (x z : M) :
    swapHeadLeftUnitor x z = swapUnitOver x z := by
  have h := isOver_leftUnitorInvSwapHead x z
  have hz := isZigzag_tensorLeft x (leftUnitor z)
  rw [swapHeadLeftUnitor]
  generalize leftUnitorInvSwapHead x z = μ at h ⊢
  generalize swapUnitOver x z = S at h ⊢
  generalize (leftUnitor (tensorObj x z)).counit = ε at h ⊢
  generalize WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z)) = i at hz h ⊢
  simp only [IsZigzag] at hz
  simp only [BicatOver.IsOver, Iso.trans_hom, whiskerLeftIso_hom] at h
  ext
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso,
    whiskerRightIso] at hz ⊢
  calc
    _ = 𝟙 _ ⊗≫ i.unit.hom ▷ (swapHead x unit z ≫ (leftUnitor (tensorObj x z)).hom) ⊗≫
          tensorHom (𝟙 x) (leftUnitor z).hom ◁
            (μ.hom ▷ (leftUnitor (tensorObj x z)).hom ≫ ε.hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (i.unit.hom ▷ (swapHead x unit z ≫ (leftUnitor (tensorObj x z)).hom) ≫
            (tensorHom (𝟙 x) (leftUnitor z).hom ≫ tensorHom (𝟙 x) (leftUnitor z).inv) ◁ S.hom) ⊗≫
          tensorHom (𝟙 x) (leftUnitor z).hom ◁ i.counit.hom ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ S.hom ⊗≫ i.unit.hom ▷ tensorHom (𝟙 x) (leftUnitor z).hom ⊗≫
          ((α_ _ _ _).hom ≫ tensorHom (𝟙 x) (leftUnitor z).hom ◁ i.counit.hom ≫ (ρ_ _).hom) ⊗≫
            𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ S.hom ⊗≫ (i.unit.hom ≫ i.unit.inv) ▷ tensorHom (𝟙 x) (leftUnitor z).hom ⊗≫
          𝟙 _ := by
      rw [← hz]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end SymmetricMonoidalBicategoryData

end Canon
