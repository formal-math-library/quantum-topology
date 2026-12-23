import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism
import Canon.Other.Proofs.Lemmas.Category.IdentitySlide
import Canon.Other.Proofs.Lemmas.Category.TensorSquare

/-!
# The identity homomorphism of a symmetric monoidal bicategory

The identity pseudofunctor, with identity comparisons of tensor products and of units, is a
symmetric monoidal homomorphism. Its 2-cells slide tensor products of identities through the
associator, the unitors and the braiding.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  IdentitySlide

universe w v u

namespace SymmetricMonoidalHomomorphism

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The tensor product of identity 2-cells is an identity. -/
theorem tensorHom₂_id {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    tensorHom₂ (𝟙 f) (𝟙 g) = 𝟙 (tensorHom f g) :=
  tensor.map₂_id _

/-- The tensor product of two identity squares is the identity square, up to the comparison of
tensor products of identities. -/
theorem tensor_id_square {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    (BicatSquare.tensor (BicatSquare.id f) (BicatSquare.id g)).hom =
      tensorHom f g ◁ (tensorId a' b').hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (tensorId a b).inv ▷ tensorHom f g := by
  have h₁ := tensor.map₂_right_unitor (f ×ₘ g : (a, b) ⟶ (a', b'))
  have h₂ : tensor.map₂Iso (λ_ (f ×ₘ g : (a, b) ⟶ (a', b'))) =
      tensor.mapComp (𝟙 (a, b)) (f ×ₘ g) ≪≫ whiskerRightIso (tensor.mapId (a, b)) _ ≪≫ λ_ _ :=
    Iso.ext (tensor.map₂_left_unitor _)
  have h₃ : tensor.map₂ (λ_ (f ×ₘ g : (a, b) ⟶ (a', b'))).inv =
      (λ_ _).inv ≫ (tensor.mapId (a, b)).inv ▷ _ ≫ (tensor.mapComp (𝟙 (a, b)) (f ×ₘ g)).inv :=
    (congrArg Iso.inv h₂).trans (by simp)
  change (tensor.mapComp (f ×ₘ g) (𝟙 (a', b'))).inv ≫
      tensor.map₂ ((ρ_ (f ×ₘ g)).hom ≫ (λ_ (f ×ₘ g : (a, b) ⟶ (a', b'))).inv) ≫
        (tensor.mapComp (𝟙 (a, b)) (f ×ₘ g)).hom = _
  rw [tensor.map₂_comp, h₁, h₃]
  simp

/-- The associativity cell between identity comparisons of tensor products. -/
abbrev idAssociativityCell (x y z : M) :
    (associator x y z).hom ≫ tensorHom (𝟙 x) (𝟙 (tensorObj y z)) ≫
        𝟙 (tensorObj x (tensorObj y z)) ≅
      tensorHom (𝟙 (tensorObj x y)) (𝟙 z) ≫ 𝟙 (tensorObj (tensorObj x y) z) ≫
        (associator x y z).hom :=
  whiskerLeftIso _ (whiskerRightIso (tensorId _ _) _ ≪≫ λ_ _) ≪≫ ρ_ _ ≪≫
    (λ_ _).symm ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (tensorId _ _).symm _

/-- The associativity cells of identity comparisons form a modification. -/
theorem idAssociativityCell_natural {x x' y y' z z' : M} (f : x ⟶ x') (g : y ⟶ y')
    (h : z ⟶ z') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorNat f g h)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (BicatSquare.id (tensorHom g h)))
          (BicatSquare.id (tensorHom f (tensorHom g h)))))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (tensorHom f g)) (BicatSquare.id h))
        (BicatSquare.paste (BicatSquare.id (tensorHom (tensorHom f g) h)) (associatorNat f g h)))
      (idAssociativityCell x y z) (idAssociativityCell x' y' z') := by
  simp only [BicatSquare.IsCompatible]
  rw [show BicatSquare.tensor (BicatSquare.id f) (BicatSquare.id (tensorHom g h)) =
      whiskerLeftIso _ (tensorId x' (tensorObj y' z')) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (tensorId x (tensorObj y z)).symm _ from
      Iso.ext (tensor_id_square f (tensorHom g h)),
    show BicatSquare.tensor (BicatSquare.id (tensorHom f g)) (BicatSquare.id h) =
      whiskerLeftIso _ (tensorId (tensorObj x' y') z') ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (tensorId (tensorObj x y) z).symm _ from
      Iso.ext (tensor_id_square (tensorHom f g) h)]
  refine Eq.trans ?_ (Eq.trans (square_conjugate (associatorNat f g h) (tensorId (tensorObj x y) z)
    (tensorId (tensorObj x' y') z') (tensorId x (tensorObj y z))
    (tensorId x' (tensorObj y' z'))) ?_)
  · dsimp only [Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso, idAssociativityCell,
      BicatSquare.paste, BicatSquare.id, Iso.trans, Iso.symm]
    bicategory
  · dsimp only [Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso, idAssociativityCell,
      BicatSquare.paste, BicatSquare.id, Iso.trans, Iso.symm]
    bicategory

/-- The left unit cell between identity comparisons. -/
abbrev idLeftUnitCell (x : M) :
    tensorHom (𝟙 (SymmetricMonoidalBicategoryData.unit : M)) (𝟙 x) ≫
        𝟙 (tensorObj SymmetricMonoidalBicategoryData.unit x) ≫ (leftUnitor x).hom ≅
      (leftUnitor x).hom :=
  whiskerRightIso (tensorId _ _) _ ≪≫ λ_ _ ≪≫ λ_ _

/-- The left unit cells of identity comparisons form a modification. -/
theorem idLeftUnitCell_natural {x x' : M} (f : x ⟶ x') :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : M)))
          (BicatSquare.id f))
        (BicatSquare.paste (BicatSquare.id (tensorHom (𝟙 _) f)) (leftUnitorNat f)))
      (leftUnitorNat f) (idLeftUnitCell x) (idLeftUnitCell x') := by
  simp only [BicatSquare.IsCompatible]
  rw [show BicatSquare.tensor (BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : M)))
      (BicatSquare.id f) = whiskerLeftIso _ (tensorId _ x') ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (tensorId _ x).symm _ from Iso.ext (tensor_id_square _ f)]
  refine Eq.trans
    (congrArg (tensorHom (𝟙 _) f ◁ (idLeftUnitCell x').hom ≫ ·)
      (insert_remove (leftUnitorNat f).hom (tensorId _ x)).symm) ?_
  dsimp only [Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso, idLeftUnitCell,
    BicatSquare.paste, BicatSquare.id, Iso.trans, Iso.symm]
  bicategory

/-- The right unit cell between identity comparisons. -/
abbrev idRightUnitCell (x : M) :
    (rightUnitor x).hom ≅ (rightUnitor x).hom ≫
      tensorHom (𝟙 x) (𝟙 (SymmetricMonoidalBicategoryData.unit : M)) ≫
        𝟙 (tensorObj x SymmetricMonoidalBicategoryData.unit) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerRightIso (tensorId _ _).symm _)

/-- The right unit cells of identity comparisons form a modification. -/
theorem idRightUnitCell_natural {x x' : M} (f : x ⟶ x') :
    BicatSquare.IsCompatible (rightUnitorNat f)
      (BicatSquare.paste (rightUnitorNat f) (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id f)
          (BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : M))))
        (BicatSquare.id (tensorHom f (𝟙 _)))))
      (idRightUnitCell x) (idRightUnitCell x') := by
  simp only [BicatSquare.IsCompatible]
  rw [show BicatSquare.tensor (BicatSquare.id f)
      (BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : M))) =
        whiskerLeftIso _ (tensorId x' _) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
          whiskerRightIso (tensorId x _).symm _ from Iso.ext (tensor_id_square f _)]
  refine Eq.trans ?_ (congrArg (· ≫ (idRightUnitCell x).hom ▷ tensorHom f (𝟙 _))
    (insert_remove_right (rightUnitorNat f).hom (tensorId x' _)))
  dsimp only [Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso, idRightUnitCell,
    BicatSquare.paste, BicatSquare.id, Iso.trans, Iso.symm]
  bicategory

omit [SymmetricMonoidalBicategory M] in
/-- Identity squares compose to the identity square, naturally in the composite. -/
theorem id_squares_comp {a b c : M} (F : a ⟶ b) (G : b ⟶ c) {H : a ⟶ c} (t : F ≫ G ⟶ H) :
    t ▷ 𝟙 c ≫ (ρ_ H).hom ≫ (λ_ H).inv =
      (BicatSquare.comp (BicatSquare.id F) (BicatSquare.id G)).hom ≫ 𝟙 a ◁ t := by
  dsimp only [Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso, BicatSquare.comp,
    BicatSquare.id, Iso.trans, Iso.symm]
  bicategory

omit [SymmetricMonoidalBicategory M] in
/-- The identity pseudofunctor sends a square to itself. -/
theorem mapPseudofunctor_id {a a' b b' : M} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'}
    {g : b ⟶ b'} (s : BicatSquare u v f g) :
    BicatSquare.mapPseudofunctor (Pseudofunctor.id M) s = s :=
  Iso.ext ((Category.id_comp _).trans (Category.comp_id _))

/-- The square of the identity comparison of units is the identity square. -/
theorem unitorSquare_id :
    unitorSquare (Pseudofunctor.id M)
        (Bicategory.Equivalence.id (SymmetricMonoidalBicategoryData.unit : M)).hom =
      BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : M)) := by
  refine Iso.ext ?_
  change (λ_ (𝟙 _)).hom ≫ (ρ_ (𝟙 _)).inv ≫ 𝟙 _ ◁ 𝟙 (𝟙 _) =
    (ρ_ (𝟙 (SymmetricMonoidalBicategoryData.unit : M))).hom ≫ (λ_ (𝟙 _)).inv
  bicategory

variable (M) in
/-- The data of the identity homomorphism: all comparisons are identities. -/
abbrev idData : SymmetricMonoidalHomomorphismData M M where
  toPseudofunctor := Pseudofunctor.id M
  tensorComparison _ _ := Bicategory.Equivalence.id _
  tensorComparisonNat f g := BicatSquare.id (tensorHom f g)
  unitComparison := Bicategory.Equivalence.id _
  associativityCell := idAssociativityCell
  leftUnitCell := idLeftUnitCell
  rightUnitCell := idRightUnitCell
  braidingCell _ _ := λ_ _ ≪≫ (ρ_ _).symm
  tensorComparisonNat_natural η θ := by
    change tensorHom₂ η θ ▷ 𝟙 _ ≫ ((ρ_ _).hom ≫ (λ_ _).inv) =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ tensorHom₂ η θ
    bicategory
  tensorComparisonNat_id a b := by
    refine Iso.ext ?_
    change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ ((tensorId a b).hom ≫ 𝟙 _) =
      (tensorHom₂ (𝟙 _) (𝟙 _) ≫ (tensorId a b).hom) ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
    simp only [tensorHom₂_id, Category.id_comp, Category.comp_id]
    bicategory
  tensorComparisonNat_comp f f' g g' := by
    refine Iso.ext ?_
    change ((tensorComp f g f' g').hom ≫ tensorHom₂ (𝟙 _) (𝟙 _)) ▷ 𝟙 _ ≫
        ((ρ_ _).hom ≫ (λ_ _).inv) =
      (BicatSquare.comp (BicatSquare.id (tensorHom f g))
        (BicatSquare.id (tensorHom f' g'))).hom ≫
        𝟙 _ ◁ (𝟙 _ ≫ (tensorComp f g f' g').hom)
    simp only [tensorHom₂_id, Category.id_comp, Category.comp_id]
    exact id_squares_comp (tensorHom f g) (tensorHom f' g') (tensorComp f g f' g').hom
  associativityCell_natural f g h := by
    rw [mapPseudofunctor_id]
    exact idAssociativityCell_natural f g h
  leftUnitCell_natural f := by
    rw [mapPseudofunctor_id, unitorSquare_id]
    exact idLeftUnitCell_natural f
  rightUnitCell_natural f := by
    rw [mapPseudofunctor_id, unitorSquare_id]
    exact idRightUnitCell_natural f
  braidingCell_natural f g := by
    rw [mapPseudofunctor_id]
    change tensorHom f g ◁ _ ≫ _ = _ ≫ _ ▷ tensorHom g f
    dsimp only [Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso, BicatSquare.paste,
      BicatSquare.id, Iso.trans, Iso.symm]
    bicategory

/-! ### Cells of identity comparisons as slides -/

/-- Tensoring on the left with an identity, as a pseudofunctor. -/
abbrev leftTensoring (c : M) : M ⥤ᵖ M :=
  (Bicategory.Prod.sectR c M).toPseudofunctor.comp SymmetricMonoidalBicategoryData.tensor

/-- Tensoring on the right with an identity, as a pseudofunctor. -/
abbrev rightTensoring (c : M) : M ⥤ᵖ M :=
  (Bicategory.Prod.sectL M c).toPseudofunctor.comp SymmetricMonoidalBicategoryData.tensor

/-- The comparison of composites of `c ⊗ -`. -/
theorem compTensorLeft_eq (c : M) {a₁ a₂ a₃ : M} (f : a₁ ⟶ a₂) (f' : a₂ ⟶ a₃) :
    compTensorLeft c f f' = ((leftTensoring c).mapComp f f').symm := by
  refine Iso.ext ?_
  change (tensorComp (𝟙 c) f (𝟙 c) f').hom ≫ tensorHom₂ (λ_ (𝟙 c)).hom (𝟙 _) =
    (tensorComp (𝟙 c) f (𝟙 c) f').hom ≫ tensorHom₂ (ρ_ (𝟙 c)).hom (𝟙 _)
  rw [unitors_equal]

/-- The comparison of composites of `- ⊗ c`. -/
theorem compTensorRight_eq {a₁ a₂ a₃ : M} (f : a₁ ⟶ a₂) (f' : a₂ ⟶ a₃) (c : M) :
    compTensorRight f f' c = ((rightTensoring c).mapComp f f').symm :=
  rfl

/-- The associativity cell between identity comparisons is a slide. -/
theorem idAssociativityCell_hom (x y z : M) :
    (idAssociativityCell x y z).hom =
      (slide (associator x y z).hom (pairIso (tensorId x (tensorObj y z)) (Iso.refl _))
          (pairIso (tensorId (tensorObj x y) z) (Iso.refl _))).hom ≫ (α_ _ _ _).hom := by
  dsimp only [idAssociativityCell, slide, pairIso, Bicategory.whiskerLeftIso,
    Bicategory.whiskerRightIso, Iso.trans, Iso.symm, Iso.refl]
  bicategory

/-- The associativity cell under `c ⊗ -`. -/
theorem comp₃TensorLeft_associativityCell (c x y z : M) :
    (comp₃TensorLeft c (associator x y z).hom (tensorHom (𝟙 x) (𝟙 (tensorObj y z)))
          (𝟙 (tensorObj x (tensorObj y z)))).hom ≫
        tensorHom₂ (𝟙 (𝟙 c)) (idAssociativityCell x y z).hom ≫
        (comp₃TensorLeft c (tensorHom (𝟙 (tensorObj x y)) (𝟙 z))
          (𝟙 (tensorObj (tensorObj x y) z)) (associator x y z).hom).inv =
      (α_ _ _ _).inv ≫
        (slide (tensorHom (𝟙 c) (associator x y z).hom)
            (mapIdIso (leftTensoring c) (tensorId x (tensorObj y z)))
            (mapIdIso (leftTensoring c) (tensorId (tensorObj x y) z))).hom ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁
          (slide (tensorHom (𝟙 c) (associator x y z).hom)
            (mapIdIso (leftTensoring c) (Iso.refl _))
            (mapIdIso (leftTensoring c) (Iso.refl _))).hom := by
  refine Eq.trans ?_ (map_slide_pairIso (leftTensoring c) (associator x y z).hom
    (tensorId x (tensorObj y z)) (Iso.refl _) (tensorId (tensorObj x y) z) (Iso.refl _))
  rw [idAssociativityCell_hom]
  simp only [comp₃TensorLeft, compTensorLeft_eq]
  exact Category.assoc _ _ _

/-- The associativity cell under `- ⊗ c`. -/
theorem comp₃TensorRight_associativityCell (x y z c : M) :
    (comp₃TensorRight (associator x y z).hom (tensorHom (𝟙 x) (𝟙 (tensorObj y z)))
          (𝟙 (tensorObj x (tensorObj y z))) c).hom ≫
        tensorHom₂ (idAssociativityCell x y z).hom (𝟙 (𝟙 c)) ≫
        (comp₃TensorRight (tensorHom (𝟙 (tensorObj x y)) (𝟙 z))
          (𝟙 (tensorObj (tensorObj x y) z)) (associator x y z).hom c).inv =
      (α_ _ _ _).inv ≫
        (slide (tensorHom (associator x y z).hom (𝟙 c))
            (mapIdIso (rightTensoring c) (tensorId x (tensorObj y z)))
            (mapIdIso (rightTensoring c) (tensorId (tensorObj x y) z))).hom ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁
          (slide (tensorHom (associator x y z).hom (𝟙 c))
            (mapIdIso (rightTensoring c) (Iso.refl _))
            (mapIdIso (rightTensoring c) (Iso.refl _))).hom := by
  refine Eq.trans ?_ (map_slide_pairIso (rightTensoring c) (associator x y z).hom
    (tensorId x (tensorObj y z)) (Iso.refl _) (tensorId (tensorObj x y) z) (Iso.refl _))
  rw [idAssociativityCell_hom]
  simp only [comp₃TensorRight, compTensorRight_eq]
  exact Category.assoc _ _ _

/-- The associator square at identities is an inverse slide. -/
theorem associatorNat_id_inv (a b c : M) :
    (associatorNat (𝟙 a) (𝟙 b) (𝟙 c)).inv =
      (slide (associator a b c).hom
        (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c))
        (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) c)).hom := by
  rw [(SymmetricMonoidalBicategory.isTransformation (B := M)).associatorNat_id']
  simp only [BicatSquare.changeSides, BicatSquare.idSides, slide, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerLeftIso_hom, Category.assoc]

/-- The associator square at an identity in the first variable is an inverse slide. -/
theorem associatorNatFirst_id_inv (a c d : M) :
    (associatorNatFirst (𝟙 a) c d).inv =
      (slide (associator a c d).hom (tensorId a (tensorObj c d))
        (tensorIso (tensorId a c) (Iso.refl _) ≪≫ tensorId (tensorObj a c) d)).hom := by
  have h : (tensorIso (Iso.refl (𝟙 a)) (tensorId c d)).inv ≫
      (tensorIso (Iso.refl (𝟙 a)) (tensorId c d)).hom = 𝟙 _ := Iso.inv_hom_id _
  simp only [associatorNatFirst, Iso.trans_inv, associatorNat_id_inv, whiskerLeftIso_inv]
  dsimp only [slide, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
    Bicategory.whiskerRightIso]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [← whiskerLeft_comp_assoc, h]
  simp

/-- The associator square at an identity in the third variable is an inverse slide. -/
theorem associatorNatThird_id_inv (a b c : M) :
    (associatorNatThird a b (𝟙 c)).inv =
      (slide (associator a b c).hom
        (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c))
        (tensorId (tensorObj a b) c)).hom := by
  have h : (tensorIso (tensorId a b) (Iso.refl (𝟙 c))).inv ≫
      (tensorIso (tensorId a b) (Iso.refl (𝟙 c))).hom = 𝟙 _ := Iso.inv_hom_id _
  simp only [associatorNatThird, Iso.trans_inv, associatorNat_id_inv, whiskerRightIso_inv]
  dsimp only [slide, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
    Bicategory.whiskerRightIso]
  simp only [Category.assoc, comp_whiskerRight]
  rw [← comp_whiskerRight]
  erw [h]
  simp

/-- Interchange of identities is trivial. -/
theorem interchange_id (a b : M) : interchange (𝟙 a) (𝟙 b) = Iso.refl _ := by
  refine Iso.ext ?_
  change (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b)).hom ≫
      tensorHom₂ ((ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv) ((λ_ (𝟙 b)).hom ≫ (ρ_ (𝟙 b)).inv) ≫
        (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b)).inv = 𝟙 _
  rw [unitors_equal, unitors_inv_equal, Iso.hom_inv_id, Iso.hom_inv_id,
    tensorHom₂_id, Category.id_comp, Iso.hom_inv_id]

/-- The associativity cell between identity comparisons, as one slide. -/
theorem idAssociativityCell_eq_slide (x y z : M) :
    (idAssociativityCell x y z).hom = 𝟙 _ ⊗≫
      (slide (associator x y z).hom (tensorId x (tensorObj y z))
        (tensorId (tensorObj x y) z)).hom ⊗≫ 𝟙 _ := by
  dsimp only [idAssociativityCell, slide, Bicategory.whiskerLeftIso,
    Bicategory.whiskerRightIso, Iso.trans, Iso.symm]
  bicategory

omit [SymmetricMonoidalBicategory M] in
/-- An identity square with a side changed along an identity. -/
theorem id_square_refl {a b : M} (F : a ⟶ b) :
    (whiskerRightIso (Iso.refl F) (𝟙 b) ≪≫ BicatSquare.id F).hom =
      (ρ_ F).hom ≫ (λ_ F).inv := by
  simp

omit [SymmetricMonoidalBicategory M] in
/-- A whiskered identity is an identity. -/
theorem whiskerLeft_refl {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    whiskerLeftIso f (Iso.refl g) = Iso.refl (f ≫ g) :=
  Iso.ext (by simp)

/-- An identity 1-morphism tensored on the left, as an iso with the identity. -/
theorem mapIdIso_leftTensoring (c : M) {x : M} {P : x ⟶ x} (p : P ≅ 𝟙 x) :
    mapIdIso (leftTensoring c) p = tensorIso (Iso.refl (𝟙 c)) p ≪≫ tensorId c x := by
  refine Iso.ext ?_
  change tensorHom₂ (𝟙 (𝟙 c)) p.hom ≫ tensorHom₂ (𝟙 (𝟙 c)) (𝟙 (𝟙 x)) ≫ (tensorId c x).hom =
    tensorHom₂ (𝟙 (𝟙 c)) p.hom ≫ (tensorId c x).hom
  rw [tensorHom₂_id, Category.id_comp]

/-- An identity 1-morphism tensored on the right, as an iso with the identity. -/
theorem mapIdIso_rightTensoring {x : M} {P : x ⟶ x} (p : P ≅ 𝟙 x) (c : M) :
    mapIdIso (rightTensoring c) p = tensorIso p (Iso.refl (𝟙 c)) ≪≫ tensorId x c := by
  refine Iso.ext ?_
  change tensorHom₂ p.hom (𝟙 (𝟙 c)) ≫ tensorHom₂ (𝟙 (𝟙 x)) (𝟙 (𝟙 c)) ≫ (tensorId x c).hom =
    tensorHom₂ p.hom (𝟙 (𝟙 c)) ≫ (tensorId x c).hom
  rw [tensorHom₂_id, Category.id_comp]

/-- The equation (HTA1) for identity comparisons. -/
theorem idData_hta1 (a b c d : M) : (idData M).HTA1 a b c d := by
  dsimp only [SymmetricMonoidalHomomorphismData.HTA1,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
    SymmetricMonoidalHomomorphismData.mapComp₃, idData, Pseudofunctor.id, PrelaxFunctor.id,
    PrelaxFunctorStruct.id, Prefunctor.id, Bicategory.Equivalence.id, id_eq, Iso.refl_symm]
  simp only [comp₃TensorLeft_associativityCell, comp₃TensorRight_associativityCell]
  simp only [associatorNatThird_id_inv, interchange_id, associatorNatFirst_id_inv,
    idAssociativityCell_eq_slide, associatorNat_id_inv, id_square_refl, mapIdIso_leftTensoring,
    mapIdIso_rightTensoring, tensorIso_refl, Iso.refl_trans, whiskerLeft_refl,
    Iso.refl_inv, Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) (slide_around
    (tensorHom (associator a b c).hom (𝟙 d))
    (associator a (tensorObj b c) d).hom (tensorHom (𝟙 a) (associator b c d).hom)
    (associator (tensorObj a b) c d).hom (associator a b (tensorObj c d)).hom
    (pentagonator a b c d).hom
    (tensorIso (Iso.refl _) (tensorId b (tensorObj c d)) ≪≫ tensorId a _)
    (tensorId a (tensorObj b (tensorObj c d))) (tensorId (tensorObj a b) (tensorObj c d))
    (tensorId (tensorObj a b) (tensorObj c d))
    (tensorIso (Iso.refl _) (tensorId (tensorObj b c) d) ≪≫ tensorId a _)
    (tensorId a (tensorObj (tensorObj b c) d))
    (tensorIso (tensorId a (tensorObj b c)) (Iso.refl _) ≪≫ tensorId _ d)
    (tensorId (tensorObj a (tensorObj b c)) d)
    (tensorIso (tensorId (tensorObj a b) c) (Iso.refl _) ≪≫ tensorId _ d)
    (tensorId (tensorObj (tensorObj a b) c) d))) ?_)
  · dsimp only [slide, BicatSquare.id, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
      Iso.trans, Iso.symm, Iso.refl]
    bicategory
  · dsimp only [slide, BicatSquare.id, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
      Iso.trans, Iso.symm, Iso.refl]
    bicategory

/-- The equation (SHA1) for identity comparisons. -/
theorem idData_sha1 (a b : M) : (idData M).SHA1 a b := by
  dsimp only [SymmetricMonoidalHomomorphismData.SHA1, idData, Pseudofunctor.id, PrelaxFunctor.id,
    PrelaxFunctorStruct.id, Prefunctor.id, Bicategory.Equivalence.id, id_eq]
  dsimp only [Iso.trans, Iso.symm, Iso.refl]
  bicategory

/-- The left unit cell under `c ⊗ -`. -/
theorem comp₃TensorLeft_leftUnitCell (c b : M) :
    tensorHom₂ (𝟙 (𝟙 c)) (idLeftUnitCell b).inv ≫
        (comp₃TensorLeft c (tensorHom (𝟙 (SymmetricMonoidalBicategoryData.unit : M)) (𝟙 b))
          (𝟙 (tensorObj SymmetricMonoidalBicategoryData.unit b)) (leftUnitor b).hom).inv =
      (λ_ _).inv ≫ (pairIso
          (tensorIso (Iso.refl (𝟙 c)) (tensorId SymmetricMonoidalBicategoryData.unit b) ≪≫
            tensorId c _)
          (tensorId c (tensorObj SymmetricMonoidalBicategoryData.unit b))).inv ▷
        tensorHom (𝟙 c) (leftUnitor b).hom ≫ (α_ _ _ _).hom := by
  have h := map_insert (leftTensoring c) (leftUnitor b).hom
    (tensorId (SymmetricMonoidalBicategoryData.unit : M) b) (Iso.refl _)
  simp only [mapIdIso_leftTensoring, tensorIso_refl, Iso.refl_trans] at h
  refine Eq.trans ?_ h
  rw [show (idLeftUnitCell b).inv = (λ_ (leftUnitor b).hom).inv ≫
      (pairIso (tensorId (SymmetricMonoidalBicategoryData.unit : M) b) (Iso.refl _)).inv ▷ _ ≫
        (α_ _ _ _).hom by
    dsimp only [idLeftUnitCell, pairIso, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
      Iso.trans, Iso.symm, Iso.refl]
    bicategory]
  simp only [comp₃TensorLeft, compTensorLeft_eq]
  rfl

/-- The right unit cell under `- ⊗ c`. -/
theorem comp₃TensorRight_rightUnitCell (a c : M) :
    (comp₃TensorRight (rightUnitor a).hom
          (tensorHom (𝟙 a) (𝟙 (SymmetricMonoidalBicategoryData.unit : M)))
          (𝟙 (tensorObj a SymmetricMonoidalBicategoryData.unit)) c).hom ≫
        tensorHom₂ (idRightUnitCell a).inv (𝟙 (𝟙 c)) =
      tensorHom (rightUnitor a).hom (𝟙 c) ◁ (pairIso
          (tensorIso (tensorId a SymmetricMonoidalBicategoryData.unit) (Iso.refl (𝟙 c)) ≪≫
            tensorId _ c)
          (tensorId (tensorObj a SymmetricMonoidalBicategoryData.unit) c)).hom ≫
        (ρ_ _).hom := by
  have h := map_remove (rightTensoring c) (rightUnitor a).hom
    (tensorId a (SymmetricMonoidalBicategoryData.unit : M)) (Iso.refl _)
  simp only [mapIdIso_rightTensoring, tensorIso_refl, Iso.refl_trans] at h
  refine Eq.trans ?_ h
  rw [show (idRightUnitCell a).inv = (rightUnitor a).hom ◁
      (pairIso (tensorId a (SymmetricMonoidalBicategoryData.unit : M)) (Iso.refl _)).hom ≫
        (ρ_ _).hom by
    dsimp only [idRightUnitCell, pairIso, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
      Iso.trans, Iso.symm, Iso.refl]
    bicategory]
  simp only [comp₃TensorRight, compTensorRight_eq]
  exact Category.assoc _ _ _

/-- The equation (HTA2) for identity comparisons. -/
theorem idData_hta2 (a b : M) : (idData M).HTA2 a b := by
  dsimp only [SymmetricMonoidalHomomorphismData.HTA2,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
    SymmetricMonoidalHomomorphismData.mapComp₃, idData, Pseudofunctor.id, PrelaxFunctor.id,
    PrelaxFunctorStruct.id, Prefunctor.id, Bicategory.Equivalence.id, id_eq, Iso.refl_symm]
  simp only [associatorNat_id_inv, tensorIso_refl, id_square_refl, Iso.refl_trans, whiskerLeft_refl,
    idAssociativityCell_eq_slide, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  simp only [comp₃TensorLeft_leftUnitCell, comp₃TensorRight_rightUnitCell]
  refine Eq.trans ?_ (Eq.trans (congrArg
    (fun η => 𝟙 _ ⊗≫ η ⊗≫ (middleUnit a b).hom ⊗≫ 𝟙 _)
    (insert_slide_remove (tensorHom (rightUnitor a).hom (𝟙 b))
      (associator a SymmetricMonoidalBicategoryData.unit b).hom
      (tensorHom (𝟙 a) (leftUnitor b).hom)
      (tensorIso (Iso.refl _) (tensorId _ b) ≪≫ tensorId a _) (tensorId a _)
      (tensorIso (tensorId a _) (Iso.refl _) ≪≫ tensorId _ b) (tensorId _ b))).symm ?_)
  · bicategory
  · dsimp only [slide, pairIso, BicatSquare.id, Bicategory.whiskerLeftIso,
      Bicategory.whiskerRightIso, Iso.trans, Iso.symm, Iso.refl]
    bicategory

/-- The braiding square at identities is an inverse slide. -/
theorem braidingNat_id_inv (a b : M) :
    (braidingNat (𝟙 a) (𝟙 b)).inv =
      (slide (braiding a b) (tensorId b a) (tensorId a b)).hom := by
  rw [(SymmetricMonoidalBicategory.isTransformation (B := M)).braidingNat_id']
  simp [slide, BicatSquare.changeSides, BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]

/-- The inverse braiding cell under `c ⊗ -`. -/
theorem compTensorLeft_braidingCell (c : M) {a b : M} (B : a ⟶ b) :
    (compTensorLeft c B (𝟙 b)).hom ≫
        tensorHom₂ (𝟙 (𝟙 c)) (λ_ B ≪≫ (ρ_ B).symm).inv ≫ (compTensorLeft c (𝟙 a) B).inv =
      (slide (tensorHom (𝟙 c) B) (tensorId c b) (tensorId c a)).hom := by
  have h := map_slide (leftTensoring c) B (Iso.refl (𝟙 b)) (Iso.refl (𝟙 a))
  simp only [mapIdIso_leftTensoring, tensorIso_refl, Iso.refl_trans] at h
  refine Eq.trans ?_ h
  rw [compTensorLeft_eq, compTensorLeft_eq, show (λ_ B ≪≫ (ρ_ B).symm).inv =
      (slide B (Iso.refl (𝟙 b)) (Iso.refl (𝟙 a))).hom by
    dsimp only [slide, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso, Iso.trans,
      Iso.symm, Iso.refl]
    bicategory]
  rfl

/-- The inverse braiding cell under `- ⊗ c`. -/
theorem compTensorRight_braidingCell {a b : M} (B : a ⟶ b) (c : M) :
    (compTensorRight B (𝟙 b) c).hom ≫
        tensorHom₂ (λ_ B ≪≫ (ρ_ B).symm).inv (𝟙 (𝟙 c)) ≫ (compTensorRight (𝟙 a) B c).inv =
      (slide (tensorHom B (𝟙 c)) (tensorId b c) (tensorId a c)).hom := by
  have h := map_slide (rightTensoring c) B (Iso.refl (𝟙 b)) (Iso.refl (𝟙 a))
  simp only [mapIdIso_rightTensoring, tensorIso_refl, Iso.refl_trans] at h
  refine Eq.trans ?_ h
  rw [compTensorRight_eq, compTensorRight_eq, show (λ_ B ≪≫ (ρ_ B).symm).inv =
      (slide B (Iso.refl (𝟙 b)) (Iso.refl (𝟙 a))).hom by
    dsimp only [slide, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso, Iso.trans,
      Iso.symm, Iso.refl]
    bicategory]
  rfl

/-- The equation (BHA1) for identity comparisons. -/
theorem idData_bha1 (a b c : M) : (idData M).BHA1 a b c := by
  dsimp only [SymmetricMonoidalHomomorphismData.BHA1,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
    SymmetricMonoidalHomomorphismData.mapComp₃, idData, Pseudofunctor.id, PrelaxFunctor.id,
    PrelaxFunctorStruct.id, Prefunctor.id, Bicategory.Equivalence.id, id_eq, Iso.refl_symm]
  erw [compTensorLeft_braidingCell b (braiding a c), compTensorRight_braidingCell (braiding a b) c]
  simp only [braidingNat_id_inv, tensorIso_refl, id_square_refl, Iso.refl_trans, whiskerLeft_refl,
    idAssociativityCell_eq_slide, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) (slide_around_iso
    (associator a b c).hom (braiding a (tensorObj b c)) (associator b c a).hom
    (tensorHom (braiding a b) (𝟙 c)) (associator b a c).hom (tensorHom (𝟙 b) (braiding a c))
    (hexagonatorForward a b c) (tensorId b (tensorObj c a)) (tensorId (tensorObj b c) a)
    (tensorId a (tensorObj b c)) (tensorId b (tensorObj a c)) (tensorId (tensorObj b a) c)
    (tensorId (tensorObj a b) c))) ?_)
  · dsimp only [slide, BicatSquare.id, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
      Iso.trans, Iso.symm, Iso.refl]
    bicategory
  · dsimp only [slide, BicatSquare.id, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
      Iso.trans, Iso.symm, Iso.refl]
    bicategory

/-- The associativity cell of identity comparisons with the associators reversed is a slide. -/
theorem idData_associativityCellInv (a b c : M) :
    ((idData M).associativityCellInv a b c).hom =
      𝟙 ((associator a b c).inv ≫ tensorHom (𝟙 (tensorObj a b)) (𝟙 c) ≫
          𝟙 (tensorObj (tensorObj a b) c)) ⊗≫
        (slide (associator a b c).inv (tensorId (tensorObj a b) c)
          (tensorId a (tensorObj b c))).hom ⊗≫
          𝟙 (tensorHom (𝟙 a) (𝟙 (tensorObj b c)) ≫ 𝟙 (tensorObj a (tensorObj b c)) ≫
            (associator a b c).inv) := by
  rw [← slide_inv (associator a b c) (tensorId a (tensorObj b c)) (tensorId (tensorObj a b) c)]
  dsimp only [SymmetricMonoidalHomomorphismData.associativityCellInv, idData, Pseudofunctor.id,
    PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, Bicategory.Equivalence.id, id_eq,
    PrelaxFunctor.map₂Iso, Functor.mapIso, PrelaxFunctor.mapFunctor, idAssociativityCell, slide,
    bicategoricalIsoComp, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
    Iso.trans, Iso.symm, Iso.refl]
  bicategory

/-- The equation (BHA2) for identity comparisons. -/
theorem idData_bha2 (a b c : M) : (idData M).BHA2 a b c := by
  unfold SymmetricMonoidalHomomorphismData.BHA2
  simp only [idData_associativityCellInv]
  dsimp only [SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
    SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
    SymmetricMonoidalHomomorphismData.mapComp₃, idData, Pseudofunctor.id, PrelaxFunctor.id,
    PrelaxFunctorStruct.id, Prefunctor.id, Bicategory.Equivalence.id, id_eq, Iso.refl_symm]
  erw [compTensorRight_braidingCell (braiding a c) b, compTensorLeft_braidingCell a (braiding b c)]
  simp only [braidingNat_id_inv, tensorIso_refl, id_square_refl, Iso.refl_trans, whiskerLeft_refl,
    Iso.refl_inv, Iso.refl_hom]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun η => 𝟙 _ ⊗≫ η ⊗≫ 𝟙 _) (slide_around_iso
    (associator a b c).inv (braiding (tensorObj a b) c) (associator c a b).inv
    (tensorHom (𝟙 a) (braiding b c)) (associator a c b).inv (tensorHom (braiding a c) (𝟙 b))
    (hexagonatorReverse a b c) (tensorId (tensorObj c a) b) (tensorId c (tensorObj a b))
    (tensorId (tensorObj a b) c) (tensorId (tensorObj a c) b) (tensorId a (tensorObj c b))
    (tensorId a (tensorObj b c)))) ?_)
  · dsimp only [slide, BicatSquare.id, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
      Iso.trans, Iso.symm, Iso.refl]
    bicategory
  · dsimp only [slide, BicatSquare.id, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso,
      Iso.trans, Iso.symm, Iso.refl]
    bicategory

/-- The identity homomorphism of a symmetric monoidal bicategory: the identity pseudofunctor with
identity comparisons. -/
protected abbrev id (M : Type u) [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] :
    SymmetricMonoidalHomomorphism M M where
  toSymmetricMonoidalHomomorphismData := idData M
  hta1 := idData_hta1
  hta2 := idData_hta2
  bha1 := idData_bha1
  bha2 := idData_bha2
  sha1 := idData_sha1

end SymmetricMonoidalHomomorphism

end Canon
