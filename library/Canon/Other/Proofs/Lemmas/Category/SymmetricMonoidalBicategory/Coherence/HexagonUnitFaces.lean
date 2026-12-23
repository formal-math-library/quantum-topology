import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidingUnitOver

/-!
# The faces of the equation (SM3.i) at two units

With two units among its four factors, each cell of the equation (SM3.i) other than the
hexagonators to be computed lies over the product of the other factors.

## Main results

* `isOver_associatorNat_leftUnit`: the associator squares behind a unit.
* `isOver_braidingNat`, `isOver_comp₃TensorLeft_leftUnitor`: braidings and left unitors at
  composites.
* `isOver_hexagonatorForward_natural_unit`: the hexagonator at the left unitor of the unit.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The associator squares behind a unit lie over the product of the other two factors. -/
theorem isOver_associatorNat_leftUnit {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    BicatOver.IsOver (associatorNat (𝟙 (unit : M)) f g).hom
      (BicatOver.comp (BicatSquare.tensor (leftUnitorNat f) (BicatSquare.id g))
        (leftUnitOver a' b'))
      (BicatOver.comp (BicatOver.postComp (leftUnitOver a b) (tensorHom f g))
        (leftUnitorNat (tensorHom f g))) := by
  have k := isModification.leftUnit_natural f g
  simp only [BicatSquare.IsCompatible] at k
  simp only [BicatOver.IsOver, leftUnitOver]
  generalize BicatSquare.tensor (leftUnitorNat f) (BicatSquare.id g) = T at k ⊢
  generalize associatorNat (𝟙 (unit : M)) f g = A at k ⊢
  generalize leftUnitorNat (tensorHom f g) = N at k ⊢
  generalize leftUnit a b = L, leftUnit a' b' = L' at k ⊢
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom] at k ⊢
  rw [← cancel_mono (L.hom ▷ tensorHom f g)]
  simp only [Category.assoc]
  rw [← k]
  simp

/-- The squares of the braidings with a fixed factor lie over an object with their 1-morphisms. -/
theorem isOver_braidingNat (x : M) {p q t : M} {h : p ⟶ q} {X : q ⟶ t} {Y : p ⟶ t}
    (m : h ≫ X ≅ Y) :
    BicatOver.IsOver (braidingNat (𝟙 x) h).hom
      (BicatOver.comp (BicatOver.postComp (BicatOver.tensorLeft x m) (braiding x t))
        (braidingNat (𝟙 x) X).symm)
      (BicatOver.comp (braidingNat (𝟙 x) Y).symm (BicatOver.tensorRight m x)) := by
  refine BicatOver.isOver_square (αp := braiding x p) (αq := braiding x q) (αx := braiding x t)
    (S := braidingNat (𝟙 x) h) (T := braidingNat (𝟙 x) X) (W := braidingNat (𝟙 x) Y) ?_
  have h₁ := BicatSquare.isNatural_changeSides
    ((braidingNat (𝟙 x) h).comp (braidingNat (𝟙 x) X))
    (tensorComp (𝟙 x) h (𝟙 x) X) (tensorComp h (𝟙 x) X (𝟙 x))
  rw [← isTransformation.braidingNat_comp'] at h₁
  have h₂ : BicatSquare.IsNatural _ _ _ _ :=
    isTransformation.braidingNat_natural (λ_ (𝟙 x)).hom m.hom
  convert h₁.trans h₂ using 1
  all_goals simp

/-- A 2-cell behind a unit lies over the product of its target with it. -/
theorem isOver_tensorHom₂_leftUnitor {p q : M} {f f' : p ⟶ q} (η : f ≅ f') :
    BicatOver.IsOver (tensorHom₂ (𝟙 (𝟙 (unit : M))) η.hom) (leftUnitorNat f)
      (leftUnitorNat f' ≪≫ whiskerLeftIso _ η.symm) := by
  simp only [BicatOver.IsOver, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [reassoc_of% (isTransformation.leftUnitorNat_natural η.hom), whiskerLeft_hom_inv]
  simp

/-- The comparison of composites behind a unit lies over the composite. -/
theorem isOver_compTensorLeft_leftUnitor {p q r : M} (f : p ⟶ q) (g : q ⟶ r) :
    BicatOver.IsOver (compTensorLeft unit f g).hom
      (BicatOver.comp (BicatOver.postComp (leftUnitorNat f) g ≪≫ α_ _ _ _) (leftUnitorNat g))
      (leftUnitorNat (f ≫ g)) := by
  have k := isTransformation.leftUnitorNat_comp f g
  have k' := congrArg Iso.hom k
  simp only [BicatOver.IsOver, Iso.trans_hom, whiskerRightIso_hom] at k' ⊢
  rw [k']
  simp

/-- Three 1-morphisms behind a unit lie over their composite. -/
theorem isOver_comp₃TensorLeft_leftUnitor {p q r t : M} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ t) :
    BicatOver.IsOver (comp₃TensorLeft unit f g h).hom
      (BicatOver.comp (BicatOver.postComp (leftUnitorNat f) (g ≫ h) ≪≫ α_ _ _ _)
        (BicatOver.comp (BicatOver.postComp (leftUnitorNat g) h ≪≫ α_ _ _ _) (leftUnitorNat h)))
      (leftUnitorNat (f ≫ g ≫ h)) :=
  ((isOver_compTensorLeft_leftUnitor g h).whiskerLeft _).trans
    (isOver_compTensorLeft_leftUnitor f (g ≫ h))

/-- A square tensored on the right is a cell over an object. -/
theorem tensor_id_eq {p p' q q' : M} {u : p ⟶ q} {v : p' ⟶ q'} {f : p ⟶ p'} {g : q ⟶ q'}
    (s : BicatSquare u v f g) (d : M) :
    BicatSquare.tensor s (BicatSquare.id (𝟙 d)) =
      BicatOver.tensorRight s d ≪≫ (compTensorRight u g d).symm := by
  ext
  simp
  erw [← reassoc_of% (tensorHom₂_comp _ _ _ _)]
  simp

open BicatOver in
/-- The face of the braiding with a product at a unit and a factor, seen further on. -/
theorem isOver_braidingNat_leftUnit (x z : M) {T : M}
    (K : tensorObj (tensorObj unit z) x ⟶ T) :
    IsOver (braidingNat (𝟙 x) (associator unit unit z).hom).hom
      (comp (postComp (BicatOver.tensorLeft x (leftUnitOver unit z))
          (braiding x (tensorObj unit z) ≫ K))
        (postComp (braidingNat (𝟙 x) (leftUnitor (tensorObj unit z)).hom).symm K ≪≫ α_ _ _ _))
      (comp
        (postComp (braidingNat (𝟙 x) (tensorHom (leftUnitor unit).hom (𝟙 z))).symm K ≪≫ α_ _ _ _)
        (postComp (BicatOver.tensorRight (leftUnitOver unit z) x) K)) := by
  have h := (isOver_braidingNat x (leftUnitOver unit z)).postComp K
  rw [postComp_comp, postComp_comp, postComp_postComp,
    conj_trans (postComp (braidingNat (𝟙 x) (leftUnitor (tensorObj unit z)).hom).symm K)
      (α_ _ _ _),
    conj_trans (postComp (braidingNat (𝟙 x) (tensorHom (leftUnitor unit).hom (𝟙 z))).symm K)
      (α_ _ _ _),
    ← conj_refl (postComp (BicatOver.tensorRight (leftUnitOver unit z) x) K),
    comp_conj, comp_conj] at h
  exact h.of_conj

open BicatOver in
/-- The face of the pentagonator with units in the second and third places, seen further on. -/
theorem isOver_pentagonator_units (x z : M) {T : M}
    (K : tensorObj x (tensorObj unit z) ⟶ T) :
    IsOver (pentagonator x unit unit z).hom
      (comp (postComp (BicatOver.tensorRight (middleUnitOver x unit) z)
          ((associator x unit z).hom ≫ K))
        (comp (postComp (associatorNatSecond x (leftUnitor unit).hom z).symm K ≪≫ α_ _ _ _)
          (postComp (BicatOver.tensorLeft x (leftUnitOver unit z)) K)))
      (comp (postComp (associatorNatFirst (rightUnitor x).inv unit z).symm K ≪≫ α_ _ _ _)
        (postComp (middleUnitOver x (tensorObj unit z)) K)) := by
  have h := (isOver_pentagonator_middleUnit x unit z).postComp K
  rw [postComp_comp, postComp_comp, postComp_comp, postComp_postComp,
    conj_trans (postComp (associatorNatSecond x (leftUnitor unit).hom z).symm K) (α_ _ _ _),
    conj_trans (postComp (associatorNatFirst (rightUnitor x).inv unit z).symm K) (α_ _ _ _),
    ← conj_refl (postComp (BicatOver.tensorLeft x (leftUnitOver unit z)) K),
    ← conj_refl (postComp (middleUnitOver x (tensorObj unit z)) K),
    comp_conj, comp_conj, comp_conj] at h
  exact h.of_conj

open BicatOver in
/-- The face of the associator square at the braiding with the unit, seen further on. -/
theorem isOver_associatorNatFirst_braiding (x z : M) {T : M}
    (K : tensorObj x (tensorObj unit z) ⟶ T) :
    IsOver (associatorNatFirst (braiding x unit) unit z).hom
      (comp (postComp (BicatOver.tensorRight (BicatOver.tensorRight (braidingOver x) unit) z)
          ((associator x unit z).hom ≫ K))
        (postComp (associatorNatFirst (leftUnitor x).hom unit z).symm K ≪≫ α_ _ _ _))
      (comp (postComp (associatorNatFirst (rightUnitor x).inv unit z).symm K ≪≫ α_ _ _ _)
        (postComp (BicatOver.tensorRight (braidingOver x) (tensorObj unit z)) K)) := by
  have h := (isOver_associatorNatFirst (braidingOver x) unit z).postComp K
  rw [postComp_comp, postComp_comp, postComp_postComp,
    conj_trans (postComp (associatorNatFirst (leftUnitor x).hom unit z).symm K) (α_ _ _ _),
    conj_trans (postComp (associatorNatFirst (rightUnitor x).inv unit z).symm K) (α_ _ _ _),
    ← conj_refl (postComp (BicatOver.tensorRight (braidingOver x) (tensorObj unit z)) K),
    comp_conj, comp_conj] at h
  exact h.of_conj

open BicatOver in
/-- The face of the pentagonator with a unit in the first place, seen further on. -/
theorem isOver_pentagonator_leftUnit_postComp (b c d : M) {T : M}
    (K : tensorObj b (tensorObj c d) ⟶ T) :
    IsOver (pentagonator unit b c d).hom
      (comp (postComp (BicatOver.tensorRight (leftUnitOver b c) d)
          ((associator b c d).hom ≫ K))
        (comp (postComp (leftUnitOver (tensorObj b c) d) ((associator b c d).hom ≫ K))
          (postComp (leftUnitorNat (associator b c d).hom) K ≪≫ α_ _ _ _)))
      (comp (postComp (associatorNatFirst (leftUnitor b).hom c d).symm K ≪≫ α_ _ _ _)
        (postComp (leftUnitOver b (tensorObj c d)) K)) := by
  have h := (isOver_pentagonator_leftUnit b c d).postComp K
  rw [postComp_comp, postComp_comp, postComp_comp, postComp_postComp, postComp_postComp,
    conj_trans (postComp (leftUnitorNat (associator b c d).hom) K) (α_ _ _ _),
    conj_trans (postComp (associatorNatFirst (leftUnitor b).hom c d).symm K) (α_ _ _ _),
    ← conj_refl (postComp (leftUnitOver b (tensorObj c d)) K),
    comp_conj, comp_conj, comp_conj] at h
  exact h.of_conj

open BicatOver in
/-- The associator square at a 1-morphism in its first place, between products of identities. -/
theorem associatorNatFirst_symm_conj {p q : M} (f : p ⟶ q) (c d : M) :
    BicatOver.conj (Iso.refl _)
        (tensorIso (Iso.refl f) (tensorId c d)) (associatorNat f (𝟙 c) (𝟙 d)).symm =
      (associatorNatFirst f c d).symm := by
  ext
  simp

/-- The braiding of two factors behind the left unitor, in its two forms. -/
theorem tensor_id_braidingNat_id_symm (x z : M) :
    BicatOver.conj
        (whiskerRightIso (tensorIso (Iso.refl (leftUnitor (unit : M)).hom) (tensorId x z)) _)
        (tensorIso (Iso.refl (leftUnitor (unit : M)).hom) (tensorId z x))
        (BicatSquare.tensor (BicatSquare.id (leftUnitor (unit : M)).hom)
          (braidingNat (𝟙 x) (𝟙 z))).symm =
      whiskerRightIso (tensorIso (tensorId (unit : M) unit).symm (Iso.refl _)) _ ≪≫
        BicatSquare.tensor (leftUnitorNat (𝟙 (unit : M)))
          (BicatSquare.id (braiding x z)) := by
  rw [isTransformation.braidingNat_id', isTransformation.leftUnitorNat_id']
  ext
  simp
  have el : ∀ {p q r : M × M} (f : p ⟶ q) {g g' : q ⟶ r} (η : g ⟶ g'),
      tensor.map f ◁ tensor.map₂ η =
        (tensor.mapComp f g).inv ≫ tensor.map₂ (f ◁ η) ≫ (tensor.mapComp f g').hom := by
    intros; simp
  have er : ∀ {p q r : M × M} {f f' : p ⟶ q} (η : f ⟶ f') (g : q ⟶ r),
      tensor.map₂ η ▷ tensor.map g =
        (tensor.mapComp f g).inv ≫ tensor.map₂ (η ▷ g) ≫ (tensor.mapComp f' g).hom := by
    intros; simp
  erw [el, er, er]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  repeat erw [← tensor.map₂_comp_assoc]
  congr 3
  apply Prod.ext <;> simp

open BicatOver in
/-- The hexagonator is natural at the left unitor of the unit, read over the three factors. -/
theorem isOver_hexagonatorForward_natural_unit (x z : M) :
    IsOver (hexagonatorForward x (tensorObj unit unit) z).hom
      (comp (postComp (associatorNatSecond x (leftUnitor (unit : M)).hom z).symm
            (braiding x (tensorObj unit z) ≫ (associator unit z x).hom) ≪≫ α_ _ _ _)
          (comp (postComp (braidingNat (𝟙 x) (tensorHom (leftUnitor unit).hom (𝟙 z))).symm
              (associator unit z x).hom ≪≫ α_ _ _ _)
            (associatorNatFirst (leftUnitor (unit : M)).hom z x).symm) ≪≫
        whiskerLeftIso _ (hexagonatorForward x unit z))
      (comp (postComp (BicatOver.tensorRight (braidingNat (𝟙 x) (leftUnitor (unit : M)).hom).symm z
              ≪≫ (compTensorRight _ _ z).symm)
            ((associator unit x z).hom ≫ tensorHom (𝟙 unit) (braiding x z)) ≪≫ α_ _ _ _)
        (comp (postComp (associatorNatFirst (leftUnitor (unit : M)).hom x z).symm
            (tensorHom (𝟙 unit) (braiding x z)) ≪≫ α_ _ _ _)
          (whiskerRightIso (tensorIso (tensorId (unit : M) unit).symm (Iso.refl _)) _ ≪≫
            BicatSquare.tensor (leftUnitorNat (𝟙 (unit : M)))
              (BicatSquare.id (braiding x z))))) := by
  have h := IsOver.trans_iso_symm (e := whiskerLeftIso _ (hexagonatorForward x unit z))
    (isOver_of_isCompatible
      (isModification.hexagonatorForward_natural (𝟙 x) (leftUnitor (unit : M)).hom (𝟙 z)))
  have h' := h.conj (Iso.refl _) (tensorIso (Iso.refl (leftUnitor (unit : M)).hom) (tensorId z x))
  rw [paste_symm_eq, paste_symm_eq, paste_symm_eq, paste_symm_eq, comp_trans,
    tensor_id_symm_eq] at h'
  convert h' using 1
  · rw [comp_trans, ← conj_refl ((postComp (associatorNatSecond x (leftUnitor (unit : M)).hom
        z).symm (braiding x (tensorObj unit z) ≫ (associator unit z x).hom) ≪≫ α_ _ _ _) ≪≫ _),
      ← associatorNatFirst_symm_conj, ← conj_refl (postComp (braidingNat (𝟙 x)
        (tensorHom (leftUnitor unit).hom (𝟙 z))).symm (associator unit z x).hom ≪≫ α_ _ _ _),
      comp_conj, comp_conj]
    simp only [conj_refl]
  · rw [← tensor_id_braidingNat_id_symm, ← associatorNatFirst_symm_conj, postComp_conj_right,
      ← conj_refl (postComp (BicatOver.tensorRight (braidingNat (𝟙 x)
        (leftUnitor (unit : M)).hom).symm z ≪≫ (compTensorRight _ _ z).symm) _ ≪≫ α_ _ _ _),
      comp_conj, comp_conj]
    simp only [conj_refl]

open BicatOver in
/-- The face of the associator square at a braiding behind two units. -/
theorem isOver_associatorNatThird_units (x z : M) :
    IsOver (associatorNatThird (unit : M) unit (braiding x z)).hom
      (comp (whiskerRightIso (tensorIso (tensorId (unit : M) unit).symm (Iso.refl _)) _ ≪≫
          BicatSquare.tensor (leftUnitorNat (𝟙 (unit : M))) (BicatSquare.id (braiding x z)))
        (leftUnitOver unit (tensorObj z x)))
      (comp (postComp (leftUnitOver unit (tensorObj x z)) (tensorHom (𝟙 unit) (braiding x z)))
        (leftUnitorNat (tensorHom (𝟙 unit) (braiding x z)))) := by
  have e : IsOver (tensorIso (tensorId (unit : M) unit).symm (Iso.refl (braiding x z))).hom
      (whiskerRightIso (tensorIso (tensorId (unit : M) unit).symm (Iso.refl _)) _ ≪≫
        BicatSquare.tensor (leftUnitorNat (𝟙 (unit : M))) (BicatSquare.id (braiding x z)))
      (BicatSquare.tensor (leftUnitorNat (𝟙 (unit : M))) (BicatSquare.id (braiding x z))) := by
    simp [IsOver]
  exact (e.whiskerRight _).trans (isOver_associatorNat_leftUnit (𝟙 (unit : M)) (braiding x z))

open BicatOver in
/-- The face of the associator square at the braiding with the unit behind a unit. -/
theorem isOver_associatorNatSecond_braiding (x z : M) {T : M}
    (C : tensorObj (tensorObj unit x) z ⟶ T) :
    IsOver (associatorNatSecond (unit : M) (braiding x unit) z).hom
      (comp (postComp (BicatOver.tensorRight (leftUnitorNat (braiding x unit)) z ≪≫
            (compTensorRight _ _ z).symm) C ≪≫ α_ _ _ _)
        (postComp (leftUnitOver (tensorObj unit x) z) C))
      (comp (postComp (leftUnitOver (tensorObj x unit) z) (tensorHom (braiding x unit) (𝟙 z) ≫ C))
        (postComp (leftUnitorNat (tensorHom (braiding x unit) (𝟙 z))) C ≪≫ α_ _ _ _)) := by
  have h := (isOver_associatorNat_leftUnit (braiding x unit) (𝟙 z)).postComp C
  rw [tensor_id_eq, postComp_comp, postComp_comp, postComp_postComp,
    conj_trans (postComp (BicatOver.tensorRight (leftUnitorNat (braiding x unit)) z ≪≫
      (compTensorRight _ _ z).symm) C) (α_ _ _ _),
    conj_trans (postComp (leftUnitorNat (tensorHom (braiding x unit) (𝟙 z))) C) (α_ _ _ _),
    ← conj_refl (postComp (leftUnitOver (tensorObj unit x) z) C), comp_conj, comp_conj] at h
  exact h.of_conj

open BicatOver in
/-- The hexagonator with two units, tensored with a further factor and seen further on. -/
theorem isOver_hexagonatorForward_units_tensor (x z : M) {T : M}
    (C : tensorObj (tensorObj unit x) z ⟶ T) :
    IsOver ((comp₃TensorRight (associator x unit unit).hom (braiding x (tensorObj unit unit))
          (associator unit unit x).hom z).hom ≫
        tensorHom₂ (hexagonatorForward x unit unit).hom (𝟙 (𝟙 z)) ≫
        (comp₃TensorRight (tensorHom (braiding x unit) (𝟙 unit)) (associator unit x unit).hom
          (tensorHom (𝟙 unit) (braiding x unit)) z).inv)
      (comp (postComp (BicatOver.tensorRight (middleUnitOver x unit) z)
          (tensorHom (braiding x unit) (𝟙 z) ≫ C))
        (comp (postComp (BicatOver.tensorRight (braidingNat (𝟙 x) (leftUnitor unit).hom).symm z ≪≫
              (compTensorRight _ _ z).symm) C ≪≫ α_ _ _ _)
          (postComp (BicatOver.tensorRight (leftUnitOver unit x) z) C)))
      (comp (postComp (BicatOver.tensorRight (BicatOver.tensorRight (braidingOver x) unit) z)
          (tensorHom (braiding x unit) (𝟙 z) ≫ C))
        (comp (postComp (BicatOver.tensorRight (leftUnitOver x unit) z)
            (tensorHom (braiding x unit) (𝟙 z) ≫ C))
          (postComp (BicatOver.tensorRight (leftUnitorNat (braiding x unit)) z ≪≫
              (compTensorRight _ _ z).symm) C ≪≫ α_ _ _ _))) := by
  have h := (((isOver_comp₃TensorRight z (postComp (middleUnitOver x unit) (braiding x unit))
      (braidingNat (𝟙 x) (leftUnitor unit).hom).symm (leftUnitOver unit x)).trans
        (((isOver_hexagonatorForward_unit_unit x).tensorRight z).trans
          (isOver_comp₃TensorRight z (postComp (BicatOver.tensorRight (braidingOver x) unit)
              (braiding x unit)) (postComp (leftUnitOver x unit) (braiding x unit))
            (leftUnitorNat (braiding x unit))).inv_cells))).postComp C
  rw [postComp_comp, postComp_comp, postComp_comp, postComp_comp, postComp_tensorRight_conj,
    postComp_tensorRight_conj, postComp_tensorRight_conj,
    postComp_split (BicatOver.tensorRight (braidingNat (𝟙 x) (leftUnitor (unit : M)).hom).symm z)
      (compTensorRight _ (braiding x unit) z),
    postComp_split (BicatOver.tensorRight (leftUnitorNat (braiding x unit)) z)
      (compTensorRight _ (braiding x unit) z),
    ← conj_refl (postComp (BicatOver.tensorRight (leftUnitOver unit x) z) C),
    comp_conj, comp_conj, comp_conj, comp_conj] at h
  exact h.of_conj

end Canon.SymmetricMonoidalBicategoryData
