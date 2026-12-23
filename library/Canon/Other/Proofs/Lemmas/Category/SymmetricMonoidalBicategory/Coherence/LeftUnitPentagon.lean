import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Pentagon
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.PentagonOver

/-!
# The pentagonator with a unit in the first place

The equation (SM1) with a unit in the second of five places and the equation (SM2.i) show that the
pentagonator with a unit in the first place lies over the product of the other three factors.
This is the equation (SM2.iii) of the left unit 2-cells.

## Main results

* `isOver_pentagonator_leftUnit`: the equation (SM2.iii) over an object.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- (SM2.i) with the target moved along a 1-morphism. -/
theorem isOver_middleUnit_postComp (a e d : M) {T : M} (K : tensorObj a (tensorObj e d) ⟶ T) :
    BicatOver.IsOver (pentagonator a unit e d).hom
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorRight (middleUnitOver a e) d)
          ((associator a e d).hom ≫ K))
        (BicatOver.comp
          (BicatOver.postComp (associatorNatSecond a (leftUnitor e).hom d).symm K ≪≫ α_ _ _ _)
          (BicatOver.postComp (BicatOver.tensorLeft a (leftUnitOver e d)) K)))
      (BicatOver.comp
        (BicatOver.postComp (associatorNatFirst (rightUnitor a).inv e d).symm K ≪≫ α_ _ _ _)
        (BicatOver.postComp (middleUnitOver a (tensorObj e d)) K)) := by
  have h := (isOver_pentagonator_middleUnit a e d).postComp K
  rw [BicatOver.postComp_comp, BicatOver.postComp_comp, BicatOver.postComp_comp,
    BicatOver.postComp_postComp,
    BicatOver.conj_trans (BicatOver.postComp (associatorNatSecond a (leftUnitor e).hom d).symm K)
      (α_ _ _ _),
    BicatOver.conj_trans (BicatOver.postComp (associatorNatFirst (rightUnitor a).inv e d).symm K)
      (α_ _ _ _),
    ← BicatOver.conj_refl (BicatOver.postComp (BicatOver.tensorLeft a (leftUnitOver e d)) K),
    ← BicatOver.conj_refl (BicatOver.postComp (middleUnitOver a (tensorObj e d)) K),
    BicatOver.comp_conj, BicatOver.comp_conj, BicatOver.comp_conj] at h
  exact h.of_conj

/-- A cell tensored on the right with its target moved, at a composite target. -/
theorem postComp_tensorRight_conj {p q r : M} {f : p ⟶ q} {P : p ⟶ r} {Q : q ⟶ r} (m : f ≫ Q ≅ P)
    {r' : M} (k : r ⟶ r') (d : M) {T : M} (K : tensorObj r' d ⟶ T) :
    BicatOver.postComp (BicatOver.tensorRight (BicatOver.postComp m k) d) K =
      BicatOver.conj
        ((α_ _ _ K).symm ≪≫ whiskerRightIso (compTensorRight P k d) K)
        ((α_ _ _ K).symm ≪≫ whiskerRightIso (compTensorRight Q k d) K)
        (BicatOver.postComp (BicatOver.tensorRight m d) (tensorHom k (𝟙 d) ≫ K)) := by
  rw [BicatOver.tensorRight_postComp]
  generalize compTensorRight P k d = eP
  generalize compTensorRight Q k d = eQ
  generalize BicatOver.tensorRight m d = m'
  ext
  simp

/-- The face at the product of the first three factors. -/
theorem isOver_middleUnit_tensorRight (a b c d : M) {T : M}
    (K : tensorObj (tensorObj a (tensorObj b c)) d ⟶ T) :
    BicatOver.IsOver ((comp₃TensorRight _ _ _ d).hom ≫
        tensorHom₂ (pentagonator a unit b c).hom (𝟙 (𝟙 d)) ≫ (compTensorRight _ _ d).inv)
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorRight (BicatOver.tensorRight (middleUnitOver a b) c) d)
          (tensorHom (associator a b c).hom (𝟙 d) ≫ K))
        (BicatOver.comp
          (BicatOver.postComp
            (BicatOver.tensorRight (associatorNatSecond a (leftUnitor b).hom c).symm d ≪≫
              (compTensorRight _ _ d).symm) K ≪≫ α_ _ _ _)
          (BicatOver.postComp (BicatOver.tensorRight (BicatOver.tensorLeft a (leftUnitOver b c)) d)
            K)))
      (BicatOver.comp
        (BicatOver.postComp
          (BicatOver.tensorRight (associatorNatFirst (rightUnitor a).inv b c).symm d ≪≫
            (compTensorRight _ _ d).symm) K ≪≫ α_ _ _ _)
        (BicatOver.postComp (BicatOver.tensorRight (middleUnitOver a (tensorObj b c)) d) K)) := by
  have h := ((isOver_pentagonator_middleUnit a b c).tensorRightComp₃ d).postComp K
  rw [BicatOver.postComp_comp, BicatOver.postComp_comp, BicatOver.postComp_comp,
    postComp_tensorRight_conj,
    BicatOver.postComp_split
      (BicatOver.tensorRight (associatorNatSecond a (leftUnitor b).hom c).symm d)
      (compTensorRight _ _ d) K,
    BicatOver.postComp_split
      (BicatOver.tensorRight (associatorNatFirst (rightUnitor a).inv b c).symm d)
      (compTensorRight _ _ d) K,
    ← BicatOver.conj_refl
      (BicatOver.postComp (BicatOver.tensorRight (BicatOver.tensorLeft a (leftUnitOver b c)) d) K),
    ← BicatOver.conj_refl
      (BicatOver.postComp (BicatOver.tensorRight (middleUnitOver a (tensorObj b c)) d) K),
    BicatOver.comp_conj, BicatOver.comp_conj, BicatOver.comp_conj] at h
  exact h.of_conj

/-- The face of the associator at the first three factors. -/
theorem isOver_middleUnit_first (a b c d : M) :
    BicatOver.IsOver (associatorNatFirst (associator a unit b).hom c d).hom
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorRight (BicatOver.tensorRight (middleUnitOver a b) c) d)
          (tensorHom (associator a b c).hom (𝟙 d) ≫ (associator a (tensorObj b c) d).hom ≫
            tensorHom (𝟙 a) (associator b c d).hom))
        (BicatOver.postComp (associatorNatFirst (tensorHom (𝟙 a) (leftUnitor b).hom) c d).symm
            (associator a b (tensorObj c d)).hom ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (pentagonator a b c d).symm))
      (BicatOver.comp
        (BicatOver.postComp (associatorNatFirst (tensorHom (rightUnitor a).inv (𝟙 b)) c d).symm
            (associator a b (tensorObj c d)).hom ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (pentagonator a b c d).symm)
        (BicatOver.postComp (BicatOver.tensorRight (middleUnitOver a b) (tensorObj c d))
          (associator a b (tensorObj c d)).hom)) := by
  have h := ((isOver_associatorNatFirst (middleUnitOver a b) c d).postComp
    (associator a b (tensorObj c d)).hom).conj
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (pentagonator a b c d).symm) (Iso.refl _)
  rw [BicatOver.postComp_comp, BicatOver.postComp_comp] at h
  rw [← BicatOver.comp_conj _ (α_ (tensorHom (tensorHom (tensorHom (𝟙 a) (leftUnitor b).hom) (𝟙 c))
      (𝟙 d)) _ _ ≪≫ whiskerLeftIso _ (pentagonator a b c d).symm)] at h
  rw [← BicatOver.comp_conj _ (Iso.refl _), BicatOver.postComp_postComp_iso,
    BicatOver.conj_left, BicatOver.conj_left,
    BicatOver.conj_refl] at h
  exact h

/-- The face of the associator at the middle three factors. -/
theorem isOver_leftUnit_second (a b c d : M) {T : M}
    (K : tensorObj a (tensorObj (tensorObj b c) d) ⟶ T) :
    BicatOver.IsOver (associatorNatSecond a (associator unit b c).hom d).hom
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorRight (BicatOver.tensorLeft a (leftUnitOver b c)) d)
          ((associator a (tensorObj b c) d).hom ≫ K))
        (BicatOver.postComp (associatorNatSecond a (leftUnitor (tensorObj b c)).hom d).symm K ≪≫
          α_ _ _ _))
      (BicatOver.comp
        (BicatOver.postComp (associatorNatSecond a (tensorHom (leftUnitor b).hom (𝟙 c)) d).symm K ≪≫
          α_ _ _ _)
        (BicatOver.postComp (BicatOver.tensorLeft a (BicatOver.tensorRight (leftUnitOver b c) d))
          K)) := by
  have h := (isOver_associatorNatSecond a (leftUnitOver b c) d).postComp K
  rw [BicatOver.postComp_comp, BicatOver.postComp_comp, BicatOver.postComp_postComp,
    BicatOver.conj_trans
      (BicatOver.postComp (associatorNatSecond a (leftUnitor (tensorObj b c)).hom d).symm K)
      (α_ _ _ _),
    BicatOver.conj_trans
      (BicatOver.postComp (associatorNatSecond a (tensorHom (leftUnitor b).hom (𝟙 c)) d).symm K)
      (α_ _ _ _),
    ← BicatOver.conj_refl
      (BicatOver.postComp (BicatOver.tensorLeft a (BicatOver.tensorRight (leftUnitOver b c) d)) K),
    BicatOver.comp_conj, BicatOver.comp_conj] at h
  exact h.of_conj

/-- The equation (SM1) with a unit in the second place, read over the other four factors. -/
theorem isOver_tensorLeft_pentagonator (a b c d : M) :
    BicatOver.IsOver ((compTensorLeft a _ _).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) (pentagonator unit b c d).inv ≫ (compTensorLeft a _ _).inv)
      (BicatOver.comp
        (BicatOver.tensorLeft a (associatorNatFirst (leftUnitor b).hom c d).symm ≪≫
          (compTensorLeft a _ _).symm)
        (BicatOver.tensorLeft a (leftUnitOver b (tensorObj c d))))
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorLeft a (BicatOver.tensorRight (leftUnitOver b c) d))
          (tensorHom (𝟙 a) (associator b c d).hom))
        (whiskerRightIso (compTensorLeft a (associator unit (tensorObj b c) d).hom
            (tensorHom (𝟙 unit) (associator b c d).hom)).symm _ ≪≫
          BicatOver.comp
            (BicatOver.postComp (BicatOver.tensorLeft a (leftUnitOver (tensorObj b c) d))
              (tensorHom (𝟙 a) (associator b c d).hom))
            (BicatOver.tensorLeft a (leftUnitorNat (associator b c d).hom) ≪≫
              (compTensorLeft a _ _).symm))) := by
  let P₂ := tensorHom (𝟙 a) (associator b c d).hom
  let P₁ := (associator a (tensorObj b c) d).hom ≫ P₂
  let P₀ := tensorHom (associator a b c).hom (𝟙 d) ≫ P₁
  have F₁ := isOver_middleUnit_tensorRight a b c d P₁
  have F₂ := isOver_middleUnit_postComp a (tensorObj b c) d P₂
  have F₃ := (isOver_pentagonator_middleUnit a b (tensorObj c d))
  have F₄ := isOver_associatorNatThird_middle a (associator b c d).hom
  have F₅ := isOver_leftUnit_second a b c d P₂
  have F₆ := isOver_middleUnit_first a b c d
  have F₇ := isOver_pentagonator_second a (leftUnitor b).hom c d
  have F₈ := isOver_pentagonator_first (rightUnitor a).inv b c d
  let P₄ := (associator a b (tensorObj c d)).hom
  let u₁ := BicatOver.postComp
    (BicatOver.tensorRight (BicatOver.tensorRight (middleUnitOver a b) c) d) P₀
  let u₂ := BicatOver.postComp
      (BicatOver.tensorRight (associatorNatSecond a (leftUnitor b).hom c).symm d ≪≫
        (compTensorRight _ _ d).symm) P₁ ≪≫ α_ _ _ _
  let u₃ := BicatOver.postComp
    (BicatOver.tensorRight (BicatOver.tensorLeft a (leftUnitOver b c)) d) P₁
  let e₃₄ := BicatOver.postComp
    (associatorNatSecond a (leftUnitor (tensorObj b c)).hom d).symm P₂ ≪≫ α_ _ _ _
  let e₂ := BicatOver.postComp
    (associatorNatSecond a (tensorHom (leftUnitor b).hom (𝟙 c)) d).symm P₂ ≪≫ α_ _ _ _
  let z₄ := BicatOver.postComp
    (BicatOver.tensorLeft a (BicatOver.tensorRight (leftUnitOver b c) d)) P₂
  let u₅ := BicatOver.postComp (BicatOver.tensorLeft a (leftUnitOver (tensorObj b c) d)) P₂
  let u₆ := BicatOver.tensorLeft a (leftUnitorNat (associator b c d).hom) ≪≫
    (compTensorLeft a _ _).symm
  let u₅₆ := whiskerRightIso (compTensorLeft a (associator unit (tensorObj b c) d).hom
      (tensorHom (𝟙 unit) (associator b c d).hom)).symm _ ≪≫ BicatOver.comp u₅ u₆
  let u₂₃ := whiskerRightIso (compTensorRight (associator a (tensorObj unit b) c).hom
      (tensorHom (𝟙 a) (associator unit b c).hom) d).symm _ ≪≫ BicatOver.comp u₂ u₃
  let v₀ := BicatOver.postComp
      (associatorNatFirst (tensorHom (rightUnitor a).inv (𝟙 b)) c d).symm P₄ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (pentagonator a b c d).symm
  let x₃ := (associatorNatFirst (rightUnitor a).inv b (tensorObj c d)).symm
  let w₀ := BicatOver.postComp
      (BicatOver.tensorRight (associatorNatFirst (rightUnitor a).inv b c).symm d ≪≫
        (compTensorRight _ _ d).symm) P₁ ≪≫ α_ _ _ _
  let w₁ := BicatOver.postComp
    (BicatOver.tensorRight (middleUnitOver a (tensorObj b c)) d) P₁
  let w₃ := middleUnitOver a (tensorObj b (tensorObj c d))
  have sm := isCompatible_pentagonator_further a unit b c d
  simp only [BicatSquare.IsCompatible] at sm
  have T : BicatOver.IsOver (BicatSquare.paste
      (u := tensorHom (associator (tensorObj a unit) b c).hom (𝟙 d))
      (v := (associator (tensorObj a unit) b (tensorObj c d)).hom)
      (pentagonator (tensorObj a unit) b c d).symm (furtherFacePair a unit b c d)).hom
      (BicatOver.comp v₀ (BicatOver.comp x₃ w₃))
      (BicatOver.comp (BicatOver.comp w₀ w₁) (BicatOver.comp e₃₄ u₅₆)) := by
    simp only [furtherFacePair, furtherChartIso, BicatSquare.paste, BicatSquare.changeSides,
      BicatSquare.comp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_inv, id_whiskerRight, Category.id_comp]
    refine (BicatOver.isOver_associator v₀ x₃ w₃).inv_cells.trans
      ((F₈.inv_cells.whiskerRight w₃).trans ((BicatOver.isOver_associator _ _ _).trans
        ((BicatOver.IsOver.whiskerLeft w₀ (BicatOver.IsOver.trans
          (s := BicatOver.comp w₁ (BicatOver.comp (BicatOver.comp e₃₄ u₅) u₆)) ?_ ?_)).trans
          (BicatOver.isOver_associator w₀ w₁ (BicatOver.comp e₃₄ u₅₆)).inv_cells)))
    rotate_left
    · exact ((BicatOver.isOver_associator _ _ _).trans
        ((BicatOver.isOver_whiskerRight_symm
          (η := compTensorLeft a (associator unit (tensorObj b c) d).hom
            (tensorHom (𝟙 unit) (associator b c d).hom))
          (BicatOver.comp u₅ u₆)).whiskerLeft e₃₄)).whiskerLeft w₁
    · exact (BicatOver.isOver_associator _ _ _).trans ((F₄.whiskerLeft _).trans
        ((BicatOver.isOver_associator _ _ _).inv_cells.trans
          ((F₂.inv_cells.whiskerRight u₆).trans (BicatOver.isOver_associator _ _ _))))
  have eS : (BicatSquare.tensor (u := (associator (tensorObj a unit) b c).hom)
        (v := chartTriple a unit b c) (f := tensorHom (associator a unit b).hom (𝟙 c))
        (g := (associator a unit (tensorObj b c)).hom) (pentagonator a unit b c)
        (BicatSquare.id (𝟙 d))).hom =
      (compTensorRight (tensorHom (associator a unit b).hom (𝟙 c))
          (chartTriple a unit b c) d).hom ≫
        tensorHom₂ (pentagonator a unit b c).hom (𝟙 _) ≫
        (compTensorRight (associator (tensorObj a unit) b c).hom
          (associator a unit (tensorObj b c)).hom d).inv := by
    rw [tensor_id_eq_map, BicatSquare.mapPseudofunctor_hom]
    rfl
  have hη : BicatOver.IsOver (BicatSquare.tensor (u := (associator (tensorObj a unit) b c).hom)
        (v := chartTriple a unit b c) (f := tensorHom (associator a unit b).hom (𝟙 c))
        (g := (associator a unit (tensorObj b c)).hom) (pentagonator a unit b c)
        (BicatSquare.id (𝟙 d))).hom (BicatOver.comp u₁ u₂₃) (BicatOver.comp w₀ w₁) := by
    refine BicatOver.IsOver.of_trans_left (η := _ ◁ (compTensorRight _ _ d).hom) ?_
      ((BicatOver.isOver_whiskerRight_symm (BicatOver.comp u₂ u₃)).whiskerLeft u₁)
    rw [eS]
    have k := F₁
    change BicatOver.IsOver ((_ ◁ _ ≫ _) ≫ _) _ _ at k
    rw [Category.assoc] at k
    exact k
  have hs := sm ▸ (F₃.whiskerLeft v₀).trans T
  have S := hs.of_trans_right (hη.whiskerRight (BicatOver.comp e₃₄ u₅₆))
  simp only [furtherFace, furtherFaceTail, BicatSquare.changeEdge, BicatSquare.paste,
    BicatSquare.comp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at S
  have S₁ := (((S.of_trans_left (BicatOver.isOver_associator _ _ _).inv_cells).of_trans_left
    (F₆.inv_cells.whiskerRight _)).of_trans_left (BicatOver.isOver_associator _ _ _))
  have S₂ := ((S₁.of_trans_right (BicatOver.isOver_associator _ _ _).inv_cells).of_whiskerLeft
      ((((WeakInverse.ofEquivalence (associator a unit b)).tensorRight c).tensorRight d))
    ).of_trans_right
      ((BicatOver.isOver_whiskerRight_symm
        (η := compTensorRight (associator a (tensorObj unit b) c).hom
          (tensorHom (𝟙 a) (associator unit b c).hom) d)
        (BicatOver.comp u₂ u₃)).whiskerRight (BicatOver.comp e₃₄ u₅₆))
  have S₃ := ((((S₂.of_trans_left (BicatOver.isOver_associator _ _ _).inv_cells).of_trans_left
    (F₇.inv_cells.whiskerRight _)).of_trans_left (BicatOver.isOver_associator _ _ _)
      ).of_trans_right (BicatOver.isOver_associator _ _ _).inv_cells).of_whiskerLeft
        ((WeakInverse.ofEquivalence (associator a (tensorObj unit b) c)).tensorRight d)
  have S₄ := ((S₃.of_trans_left (BicatOver.isOver_associator _ _ _)).of_trans_right
    ((BicatOver.isOver_associator e₂ z₄ u₅₆).inv_cells.trans
      ((F₅.inv_cells.whiskerRight u₅₆).trans (BicatOver.isOver_associator _ _ _)))).of_whiskerLeft
        (WeakInverse.ofEquivalence (associator a (tensorObj (tensorObj unit b) c) d))
  convert S₄ using 1
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv]
  congr 1
  erw [← reassoc_of% (tensorHom₂_comp _ _ _ _), ← reassoc_of% (tensorHom₂_comp _ _ _ _)]
  simp [unitors_equal]

open BicatOver in
/-- The pentagonator with a unit in the first place lies over the product of the other three
factors: the equation (SM2.iii). -/
theorem isOver_pentagonator_leftUnit (b c d : M) :
    IsOver (pentagonator unit b c d).hom
      (comp (postComp (BicatOver.tensorRight (leftUnitOver b c) d) (associator b c d).hom)
        (comp (postComp (leftUnitOver (tensorObj b c) d) (associator b c d).hom)
          (leftUnitorNat (associator b c d).hom)))
      (comp (associatorNatFirst (leftUnitor b).hom c d).symm
        (leftUnitOver b (tensorObj c d))) := by
  refine IsOver.of_tensorLeftComp₃ ?_
  let A := leftUnitOver (tensorObj b c) d
  let N := leftUnitorNat (associator b c d).hom
  have e₂₃ := (isOver_compTensorLeft (unit : M)
    (postComp A (associator b c d).hom) N).eq_trans (η := compTensorLeft _ _ _)
  rw [tensorLeft_postComp, conj_trans (BicatOver.tensorLeft unit N) (compTensorLeft _ _ _).symm,
    Iso.symm_symm_eq, comp_conj, whiskerRight_conj] at e₂₃
  rw [e₂₃, tensorLeft_postComp,
    conj_trans (BicatOver.tensorLeft unit (associatorNatFirst (leftUnitor b).hom c d).symm)
      (compTensorLeft _ _ _).symm, Iso.symm_symm_eq,
    ← conj_refl (BicatOver.tensorLeft unit (leftUnitOver b (tensorObj c d))),
    comp_conj, comp_conj]
  refine IsOver.conj _ _ ?_
  convert IsOver.inv_cells (η := compTensorLeft (unit : M) _ _ ≪≫
      tensorIso (Iso.refl (𝟙 (unit : M))) (pentagonator unit b c d).symm ≪≫
        (compTensorLeft (unit : M) _ _).symm)
    (isOver_tensorLeft_pentagonator (unit : M) b c d) using 1
  simp

end Canon.SymmetricMonoidalBicategoryData
