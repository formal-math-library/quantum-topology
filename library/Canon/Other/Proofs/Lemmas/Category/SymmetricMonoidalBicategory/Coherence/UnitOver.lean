import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeChart
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorOver

/-!
# Associators with a unit, over the products without it

The associators with a unit in the first two places lie over the products without the unit by the
left and middle unit 2-cells. The equation (SM2.i) says that the pentagonator with a unit in the
second place lies over the product of the other three factors.

## Main definitions

* `leftUnitOver`, `middleUnitOver`: the cells of the two associators.

## Main results

* `isOver_pentagonator_middleUnit`: the equation (SM2.i) over an object.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M]

section

variable [SymmetricMonoidalBicategoryData M]

/-- The associator with a unit in the first place, over the product of the other two. -/
abbrev leftUnitOver (b c : M) :
    (associator unit b c).hom ≫ (leftUnitor (tensorObj b c)).hom ≅
      tensorHom (leftUnitor b).hom (𝟙 c) :=
  (leftUnit b c).symm

/-- The associator with a unit in the second place, over the product of the other two. -/
abbrev middleUnitOver (a b : M) :
    (associator a unit b).hom ≫ tensorHom (𝟙 a) (leftUnitor b).hom ≅
      tensorHom (rightUnitor a).inv (𝟙 b) :=
  (rightUnitorInvTensor a b).symm

end

/-- A pasting equation tensored on the right. -/
theorem map_whiskerLeft_cancel {N : Type*} [Bicategory N] (F : M ⥤ᵖ N) {x y z : M} {p : x ⟶ y}
    {p' : y ⟶ x} {f : y ⟶ z} {g : z ⟶ x} {m : f ≫ g ≅ p'} {κ : p ≫ p' ≅ 𝟙 x}
    {μ : p ≫ f ≫ g ≅ 𝟙 x} (h : p ◁ m.hom ≫ κ.hom = μ.hom) :
    F.map p ◁ (BicatOver.map F m).hom ≫ (F.mapComp p p').inv ≫ F.map₂ κ.hom ≫ (F.mapId x).hom =
      F.map p ◁ (F.mapComp f g).inv ≫ (F.mapComp p (f ≫ g)).inv ≫ F.map₂ μ.hom ≫
        (F.mapId x).hom := by
  rw [← h]
  simp

variable [SymmetricMonoidalBicategory M]

/-- A cell over an object tensored on the right is the comparison of composites followed by the
tensored cell. -/
theorem tensorRight_eq {x y z : M} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (m : f ≫ g ≅ h) (d : M) :
    BicatOver.tensorRight m d = compTensorRight f g d ≪≫ tensorIso m (Iso.refl _) := by
  ext
  simp
  erw [← HomFunctor.tensorHom₂_comp]
  simp

/-- A pasting equation with a cancellation, tensored on the right. -/
theorem tensorRight_whiskerLeft_cancel {x y z : M} {p : x ⟶ y} {p' : y ⟶ x} {f : y ⟶ z}
    {g : z ⟶ x} {m : f ≫ g ≅ p'} {κ : p ≫ p' ≅ 𝟙 x} {μ : p ≫ f ≫ g ≅ 𝟙 x}
    (h : p ◁ m.hom ≫ κ.hom = μ.hom) (d : M) :
    tensorHom p (𝟙 d) ◁ (BicatOver.tensorRight m d).hom ≫ (cancelTensorRight κ d).hom =
      (comp₃TensorRight p f g d).hom ≫ tensorHom₂ μ.hom (𝟙 (𝟙 d)) ≫ (tensorId x d).hom := by
  have k := map_whiskerLeft_cancel (SymmetricMonoidalHomomorphism.rightTensoring d) h
  rw [rightTensoring_mapId] at k
  rw [tensorRight_eq]
  simp only [cancelTensorRight, comp₃TensorRight, SymmetricMonoidalHomomorphism.compTensorRight_eq]
  exact k.trans (Category.assoc _ _ _).symm

/-- The middle unit cell is the cell of the associator followed by cancelling the right unitor. -/
theorem middleUnitOver_cancel (a b : M) :
    tensorHom (rightUnitor a).hom (𝟙 b) ◁ (middleUnitOver a b).hom ≫
        (cancelTensorRight (rightUnitor a).unit.symm b).hom = (middleUnit a b).hom := by
  have z := isZigzag_cancelTensorRight (isZigzag_equivalence (rightUnitor a)) b
  simp only [IsZigzag] at z
  simp only [middleUnitOver, rightUnitorInvTensor, cancelTensorRight] at z ⊢
  generalize compTensorRight (rightUnitor a).hom (rightUnitor a).inv b ≪≫ _ = η at z ⊢
  generalize compTensorRight (rightUnitor a).inv (rightUnitor a).hom b ≪≫ _ = ε at z ⊢
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (rightUnitor a).hom (𝟙 b) ◁ ε.inv ▷
            ((associator a unit b).hom ≫ tensorHom (𝟙 a) (leftUnitor b).hom) ⊗≫
          ((tensorHom (rightUnitor a).hom (𝟙 b) ≫ tensorHom (rightUnitor a).inv (𝟙 b)) ◁
            (middleUnit a b).hom ≫ η.hom ▷ 𝟙 (tensorObj a b)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (rightUnitor a).hom (𝟙 b) ◁ ε.inv ▷
            ((associator a unit b).hom ≫ tensorHom (𝟙 a) (leftUnitor b).hom) ⊗≫
          (η.hom ▷ tensorHom (rightUnitor a).hom (𝟙 b) ≫ (λ_ _).hom) ▷
            ((associator a unit b).hom ≫ tensorHom (𝟙 a) (leftUnitor b).hom) ⊗≫
          (middleUnit a b).hom := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (rightUnitor a).hom (𝟙 b) ◁ (ε.inv ≫ ε.hom) ▷
            ((associator a unit b).hom ≫ tensorHom (𝟙 a) (leftUnitor b).hom) ⊗≫
          (middleUnit a b).hom := by rw [z]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

open BicatOver in
/-- The pentagonator with a unit in the second place lies over the product of the other three
factors, by (SM2.i). -/
theorem isOver_pentagonator_middleUnit (a c d : M) :
    IsOver (pentagonator a unit c d).hom
      (comp (postComp (BicatOver.tensorRight (middleUnitOver a c) d) (associator a c d).hom)
        (comp (associatorNatSecond a (leftUnitor c).hom d).symm
          (BicatOver.tensorLeft a (leftUnitOver c d))))
      (comp (associatorNatFirst (rightUnitor a).inv c d).symm
        (middleUnitOver a (tensorObj c d))) := by
  let α := (associator a c d).hom
  have i := ((WeakInverse.ofEquivalence (rightUnitor a)).tensorRight c).tensorRight d
  refine whiskerLeft_injective_of_iso i.counit ?_
  let κ := cancelTensorRight (cancelTensorRight (rightUnitor a).unit.symm c) d
  rw [← cancel_mono ((α_ _ _ α).inv ≫ κ.hom ▷ α ≫ (λ_ α).hom)]
  have key := associatorNatFirst_cancel (rightUnitor a).unit.symm c d
  have hm := middleUnitOver_cancel a (tensorObj c d)
  have hm₂ := tensorRight_whiskerLeft_cancel (middleUnitOver_cancel a c) d
  have e : SM2i a c d := SymmetricMonoidalBicategory.sm2i a c d
  simp only [SM2i] at e
  simp only [BicatSquare.IsNatural] at key
  have hl : (BicatOver.tensorLeft a (leftUnitOver c d)).hom =
      (compTensorLeft a (associator unit c d).hom (leftUnitor (tensorObj c d)).hom).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) (leftUnit c d).inv := by
    simp
    erw [← HomFunctor.tensorHom₂_comp]
    simp
  rw [← hl] at e
  clear hl
  simp only [κ, α] at hm₂ ⊢
  generalize BicatOver.tensorLeft a (leftUnitOver c d) = L at *
  generalize BicatOver.tensorRight (middleUnitOver a c) d = m₂ at *
  generalize cancelTensorRight (cancelTensorRight (rightUnitor a).unit.symm c) d = κ₂ at *
  generalize pentagonator a unit c d = π at *
  generalize associatorNatFirst (rightUnitor a).hom c d = F at *
  generalize associatorNatFirst (rightUnitor a).inv c d = F' at *
  generalize associatorNatSecond a (leftUnitor c).hom d = S at *
  generalize middleUnitOver a (tensorObj c d) = m₁ at *
  generalize middleUnit a (tensorObj c d) = μ at *
  generalize comp₃TensorRight (tensorHom (rightUnitor a).hom (𝟙 c)) (associator a unit c).hom
    (tensorHom (𝟙 a) (leftUnitor c).hom) d = C at *
  generalize cancelTensorRight (rightUnitor a).unit.symm (tensorObj c d) = κ₁ at *
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d) ◁
            π.hom ▷ tensorHom (𝟙 a) (leftUnitor (tensorObj c d)).hom ⊗≫
          tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d) ◁
            (associator (tensorObj a unit) c d).hom ◁ m₁.hom ⊗≫
          (tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d) ◁ F'.inv ⊗≫
            (κ₂.hom ▷
              (associator a c d).hom ≫ (λ_ _).hom ≫ (ρ_ _).inv)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d) ◁
            π.hom ▷ tensorHom (𝟙 a) (leftUnitor (tensorObj c d)).hom ⊗≫
          ((tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d) ≫
              (associator (tensorObj a unit) c d).hom) ◁ m₁.hom ≫
            F.hom ▷ tensorHom (rightUnitor a).inv (𝟙 (tensorObj c d))) ⊗≫
          (associator a c d).hom ◁ κ₁.hom ⊗≫ 𝟙 _ := by
      erw [key]
      simp [bicategoricalComp]
    _ = 𝟙 _ ⊗≫ tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d) ◁
            π.hom ▷ tensorHom (𝟙 a) (leftUnitor (tensorObj c d)).hom ⊗≫
          F.hom ▷ ((associator a unit (tensorObj c d)).hom ≫
            tensorHom (𝟙 a) (leftUnitor (tensorObj c d)).hom) ⊗≫
          (associator a c d).hom ◁ (tensorHom (rightUnitor a).hom (𝟙 (tensorObj c d)) ◁ m₁.hom ≫
            κ₁.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d) ≫
          tensorHom (associator a unit c).hom (𝟙 d) ≫ (associator a (tensorObj unit c) d).hom ≫
            tensorHom (𝟙 a) (associator unit c d).hom ≫
            tensorHom (𝟙 a) (leftUnitor (tensorObj c d)).hom) ⊗≫
          tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d) ◁
            π.hom ▷ tensorHom (𝟙 a) (leftUnitor (tensorObj c d)).hom ⊗≫
          F.hom ▷ ((associator a unit (tensorObj c d)).hom ≫
            tensorHom (𝟙 a) (leftUnitor (tensorObj c d)).hom) ⊗≫
          (associator a c d).hom ◁ μ.hom ⊗≫ 𝟙 (associator a c d).hom) ⊗≫ 𝟙 _ := by
      rw [hm]
      bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d) ◁
            (tensorHom (associator a unit c).hom (𝟙 d) ◁
              (associator a (tensorObj unit c) d).hom ◁ L.hom) ⊗≫
          tensorHom (tensorHom (rightUnitor a).hom (𝟙 c)) (𝟙 d) ◁
            tensorHom (associator a unit c).hom (𝟙 d) ◁ S.inv ⊗≫
          (C.hom ≫ tensorHom₂ (middleUnit a c).hom (𝟙 (𝟙 d)) ≫ (tensorId (tensorObj a c) d).hom) ▷
            (associator a c d).hom ⊗≫ 𝟙 _ := by
      erw [e]
      bicategory
    _ = _ := by
      rw [← hm₂]
      bicategory

end Canon.SymmetricMonoidalBicategoryData
