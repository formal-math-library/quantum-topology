import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Pair
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel

/-!
# All coherence cells commute with the squares

Given squares at all sentences built from squares at the generating 1-morphisms, every coherence
cell of the presented bicategory is compatible with them: the cells of the bicategory and of the
tensor product by functoriality, the units and counits by the definition of the squares at formal
inverses, the naturality cells because the comparisons are modifications, and the seven families
by the equations of a homomorphism and of a symmetric monoidal bicategory. Hence a 2-morphism is
compatible as soon as the generating 2-morphisms are.
-/

universe w v u u'

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C]

namespace SymmetricMonoidalPresentation.Free.Components

open SymmetricMonoidalComputad ArrowPair

variable {H K : SymmetricMonoidalHomomorphism P.Free C}
  {D : Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData}
  {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), D.SquareAt (ofHom f)}

namespace IsSquareCompatible

/-- The associator of composition is compatible. -/
instance associator {a b c d : P.Free} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    D.IsSquareCompatible σ (α_ f g h).hom :=
  ⟨by rw [(D.pairData σ).map₂_associator]; infer_instance⟩

/-- The left unitor of composition is compatible. -/
instance leftUnitor {a b : P.Free} (f : a ⟶ b) : D.IsSquareCompatible σ (λ_ f).hom :=
  ⟨by rw [(D.pairData σ).map₂_left_unitor]; infer_instance⟩

/-- The right unitor of composition is compatible. -/
instance rightUnitor {a b : P.Free} (f : a ⟶ b) : D.IsSquareCompatible σ (ρ_ f).hom :=
  ⟨by rw [(D.pairData σ).map₂_right_unitor]; infer_instance⟩

/-- The comparison of tensor products of identities is compatible. -/
instance tensor_id (a b : P.Free) : D.IsSquareCompatible σ (tensorId a b).hom := by
  have e := (D.pairData σ).tensorComparisonNat_id a b
  have e' := congrArg Iso.hom e
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at e'
  have h := (congrArg IsCompatiblePair e').mpr inferInstance
  rw [IsCompatiblePair.comp_left_iff] at h
  have h' := h.of_whiskerLeft ((D.pairData σ).tensorComparison a b).counit
  rw [IsCompatiblePair.comp_right_iff] at h'
  exact ⟨h'⟩

/-- The tensorator is compatible. -/
instance tensor_mapComp {a a' a'' b b' b'' : P.Free} (f : a ⟶ a') (g : b ⟶ b') (f' : a' ⟶ a'')
    (g' : b' ⟶ b'') : D.IsSquareCompatible σ (tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom := by
  have e := (D.pairData σ).tensorComparisonNat_comp f f' g g'
  have e' := congrArg Iso.hom e
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Bicategory.whiskerLeft_comp] at e'
  have h := (congrArg IsCompatiblePair e').mp inferInstance
  simp only [IsCompatiblePair.comp_left_iff] at h
  have : D.IsSquareCompatible σ (tensorComp f g f' g').hom :=
    ⟨h.of_whiskerLeft ((D.pairData σ).tensorComparison a b).counit⟩
  exact IsSquareCompatible.inv (tensorComp f g f' g')

/-- The 2-cell showing a formal inverse to be a right inverse is compatible, as the square at the
inverse is defined by it. -/
theorem unit_of_inverseSquare {a b : P.Free} {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g)
    (h : D.sentenceSquare σ g = D.inverseSquare i (D.sentenceSquare σ f)) :
    D.IsSquareCompatible σ i.unit.hom := by
  have : IsCompatiblePair (i.map (D.pairData σ).toPseudofunctor).unit.hom := ⟨by
    change BicatSquare.IsCompatible (BicatSquare.id (D.app a))
      (BicatSquare.paste (D.sentenceSquare σ f) (D.sentenceSquare σ g))
      (i.map H.toPseudofunctor).unit (i.map K.toPseudofunctor).unit
    rw [h]
    exact BicatSquare.isCompatible_paste_solveLeft (i.map H.toPseudofunctor)
      (D.sentenceSquare σ f) (BicatSquare.id (D.app a)) (i.map H.toPseudofunctor).unit
      (i.map K.toPseudofunctor).unit⟩
  simp only [Iso.trans_hom, Iso.symm_hom, IsCompatiblePair.comp_left_iff,
    IsCompatiblePair.comp_right_iff] at this
  exact ⟨this⟩

/-- With a triangle identity, the 2-cell showing an inverse to be a left inverse is compatible
when the other one is. -/
theorem counit_of_triangle {a b : P.Free} {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g)
    [D.IsSquareCompatible σ i.unit.hom]
    (h : i.unit.hom ▷ f ≫ (α_ f g f).hom ≫ f ◁ i.counit.hom = (λ_ f).hom ≫ (ρ_ f).inv) :
    D.IsSquareCompatible σ i.counit.hom := by
  have h' := (congrArg (D.IsSquareCompatible σ) h).mpr inferInstance
  rw [comp_left_iff, comp_left_iff] at h'
  exact h'.of_whiskerLeft i

/-- The counit of an adjoint equivalence is compatible when its unit is. -/
theorem counit_of_equivalence {a b : P.Free} (e : a ≌ b) [D.IsSquareCompatible σ e.unit.hom] :
    D.IsSquareCompatible σ e.counit.hom :=
  counit_of_triangle (WeakInverse.ofEquivalence e)
    (by simpa [leftZigzag, bicategoricalComp] using e.left_triangle_hom)

/-- The unit of an associator is compatible. -/
instance associator_unit (a b c : P.Free) :
    D.IsSquareCompatible σ (SymmetricMonoidalBicategoryData.associator a b c).unit.hom :=
  unit_of_inverseSquare
    (WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.associator a b c)) rfl

/-- The counit of an associator is compatible. -/
instance associator_counit (a b c : P.Free) :
    D.IsSquareCompatible σ (SymmetricMonoidalBicategoryData.associator a b c).counit.hom :=
  counit_of_equivalence (SymmetricMonoidalBicategoryData.associator a b c)

/-- The unit of a left unitor is compatible. -/
instance leftUnitor_unit (a : P.Free) :
    D.IsSquareCompatible σ (SymmetricMonoidalBicategoryData.leftUnitor a).unit.hom :=
  unit_of_inverseSquare
    (WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.leftUnitor a)) rfl

/-- The counit of a left unitor is compatible. -/
instance leftUnitor_counit (a : P.Free) :
    D.IsSquareCompatible σ (SymmetricMonoidalBicategoryData.leftUnitor a).counit.hom :=
  counit_of_equivalence (SymmetricMonoidalBicategoryData.leftUnitor a)

/-- The unit of a right unitor is compatible. -/
instance rightUnitor_unit (a : P.Free) :
    D.IsSquareCompatible σ (SymmetricMonoidalBicategoryData.rightUnitor a).unit.hom :=
  unit_of_inverseSquare
    (WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.rightUnitor a)) rfl

/-- The counit of a right unitor is compatible. -/
instance rightUnitor_counit (a : P.Free) :
    D.IsSquareCompatible σ (SymmetricMonoidalBicategoryData.rightUnitor a).counit.hom :=
  counit_of_equivalence (SymmetricMonoidalBicategoryData.rightUnitor a)

/-- The unit of a formal inverse of an identity is compatible. -/
instance id_unit (x : Word P.Obj) :
    D.IsSquareCompatible σ (cohIso (a := Free.mk x) (b := Free.mk x) (Coherence.idUnit x)).hom :=
  unit_of_inverseSquare
    ⟨cohIso (Coherence.idUnit x), cohIso (Coherence.idCounit x)⟩ rfl

/-- The counit of a formal inverse of an identity is compatible. -/
instance id_counit (x : Word P.Obj) :
    D.IsSquareCompatible σ (cohIso (a := Free.mk x) (b := Free.mk x) (Coherence.idCounit x)).hom :=
  counit_of_triangle (a := Free.mk x) (b := Free.mk x)
    ⟨cohIso (Coherence.idUnit x), cohIso (Coherence.idCounit x)⟩
    (cell_eq fun M _ _ I => by
      change (λ_ (𝟙 (I.evalObj x))).inv ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (λ_ (𝟙 (I.evalObj x))).hom =
        (λ_ (𝟙 (I.evalObj x))).hom ≫ (ρ_ (𝟙 (I.evalObj x))).inv
      simp [unitors_equal, unitors_inv_equal])

/-- The unit of a formal inverse of a braiding is compatible. -/
instance braiding_unit (x y : Word P.Obj) : D.IsSquareCompatible σ
    (cohIso (a := Free.mk (.tensor x y)) (b := Free.mk (.tensor x y))
      (Coherence.braidingUnit x y)).hom :=
  unit_of_inverseSquare
    ⟨cohIso (Coherence.braidingUnit x y), cohIso (Coherence.braidingCounit x y)⟩ rfl

/-- The counit of a formal inverse of a braiding is compatible. -/
instance braiding_counit (x y : Word P.Obj) : D.IsSquareCompatible σ
    (cohIso (a := Free.mk (.tensor y x)) (b := Free.mk (.tensor y x))
      (Coherence.braidingCounit x y)).hom :=
  counit_of_triangle (a := Free.mk (.tensor x y)) (b := Free.mk (.tensor y x))
    ⟨cohIso (Coherence.braidingUnit x y), cohIso (Coherence.braidingCounit x y)⟩
    (cell_eq fun M _ _ I => by
      change (syllepsis (I.evalObj x) (I.evalObj y)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ (syllepsis (I.evalObj y) (I.evalObj x)).inv =
        (λ_ (braiding (I.evalObj x) (I.evalObj y))).hom ≫
          (ρ_ (braiding (I.evalObj x) (I.evalObj y))).inv
      have h := (braiding_syllepsis (I.evalObj y) (I.evalObj x)).2
      rw [← cancel_epi (λ_ _).inv, ← cancel_mono (ρ_ _).hom]
      simp only [Category.assoc] at h ⊢
      rw [h]; simp)

/-- Naturality of the associator is compatible. -/
instance associator_nat {a a' b b' c c' : P.Free} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    D.IsSquareCompatible σ (associatorNat f g h).hom := by
  have e := (D.pairData σ).associativityCell_natural f g h
  simp only [BicatSquare.IsCompatible, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Bicategory.whiskerLeft_comp] at e
  have he := (congrArg IsCompatiblePair e).mpr inferInstance
  simp only [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at he
  have h' := (he.of_whiskerLeft ((WeakInverse.ofEquivalence
    ((D.pairData σ).tensorComparison a b)).tensorRight _).counit).of_whiskerLeft
      ((D.pairData σ).tensorComparison (tensorObj a b) c).counit
  exact ⟨h'⟩

/-- Naturality of the left unitor is compatible. -/
instance leftUnitor_nat {a a' : P.Free} (f : a ⟶ a') :
    D.IsSquareCompatible σ (leftUnitorNat f).hom := by
  have e := (D.pairData σ).leftUnitCell_natural f
  simp only [BicatSquare.IsCompatible, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Bicategory.whiskerLeft_comp] at e
  have he := (congrArg IsCompatiblePair e).mp inferInstance
  simp only [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at he
  have h' := (he.of_whiskerLeft ((WeakInverse.ofEquivalence
    (D.pairData σ).unitComparison).tensorRight _).counit).of_whiskerLeft
      ((D.pairData σ).tensorComparison unit a).counit
  exact ⟨h'⟩

/-- Naturality of the right unitor is compatible. -/
instance rightUnitor_nat {a a' : P.Free} (f : a ⟶ a') :
    D.IsSquareCompatible σ (rightUnitorNat f).hom := by
  have e := (D.pairData σ).rightUnitCell_natural f
  simp only [BicatSquare.IsCompatible, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Bicategory.whiskerLeft_comp] at e
  have he := (congrArg IsCompatiblePair e).mp inferInstance
  simp only [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at he
  exact ⟨he⟩

/-- Naturality of the braiding is compatible. -/
instance braiding_nat {a a' b b' : P.Free} (f : a ⟶ a') (g : b ⟶ b') :
    D.IsSquareCompatible σ (braidingNat f g).hom := by
  have e := (D.pairData σ).braidingCell_natural f g
  simp only [BicatSquare.IsCompatible, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Bicategory.whiskerLeft_comp] at e
  have he := (congrArg IsCompatiblePair e).mp inferInstance
  simp only [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at he
  have h' := he.of_whiskerLeft ((D.pairData σ).tensorComparison a b).counit
  exact ⟨h'⟩

/-- The pentagonator is compatible, by (HTA1). -/
instance pentagonator_cell (a b c d : P.Free) :
    D.IsSquareCompatible σ (pentagonator a b c d).hom :=
  ⟨isCompatiblePair_map₂_pentagonator (F := D.pairData σ)
    (Hom₂.ext (H.hta1 a b c d) (K.hta1 a b c d))⟩

/-- The middle unit cell is compatible, by (HTA2). -/
instance middleUnit_cell (a b : P.Free) : D.IsSquareCompatible σ (middleUnit a b).hom :=
  ⟨isCompatiblePair_map₂_middleUnit (F := D.pairData σ)
    (Hom₂.ext (H.hta2 a b) (K.hta2 a b))⟩

/-- The hexagonator `R` is compatible, by (BHA1). -/
instance hexagonatorForward_cell (a b c : P.Free) :
    D.IsSquareCompatible σ (hexagonatorForward a b c).hom := by
  have : D.IsSquareCompatible σ (hexagonatorForward a b c).symm.hom :=
    ⟨isCompatiblePair_map₂_hexagonatorForward (F := D.pairData σ)
      (Hom₂.ext (H.bha1 a b c) (K.bha1 a b c))⟩
  exact IsSquareCompatible.inv (hexagonatorForward a b c).symm

/-- The syllepsis is compatible, by (SHA1). -/
instance syllepsis_cell (a b : P.Free) : D.IsSquareCompatible σ (syllepsis a b).hom :=
  ⟨isCompatiblePair_map₂_syllepsis (F := D.pairData σ) (Hom₂.ext (H.sha1 a b) (K.sha1 a b))⟩

/-- The hexagonator `S` is compatible, by (SM6.ii). -/
instance hexagonatorReverse_cell (a b c : P.Free) :
    D.IsSquareCompatible σ (hexagonatorReverse a b c).hom := by
  rw [show hexagonatorReverse a b c = _ from SymmetricMonoidalBicategory.sm6ii a b c]
  infer_instance

/-- A 2-morphism is compatible when its product with the unit on the left is. -/
theorem of_tensor_unit_left {a b : P.Free} {f g : a ⟶ b} {η : f ⟶ g}
    (hη : D.IsSquareCompatible σ (tensorHom₂ (𝟙 (𝟙 (unit : P.Free))) η)) :
    D.IsSquareCompatible σ η := by
  have h := (congrArg (D.IsSquareCompatible σ)
    ((SymmetricMonoidalBicategory.isTransformation (B := P.Free)).leftUnitorNat_natural η)).mp
      inferInstance
  rw [comp_left_iff] at h
  exact h.of_whiskerLeft (WeakInverse.ofEquivalence _)

/-- A 2-morphism is compatible when its product with the unit on the right is. -/
theorem of_tensor_unit_right {a b : P.Free} {f g : a ⟶ b} {η : f ⟶ g}
    (hη : D.IsSquareCompatible σ (tensorHom₂ η (𝟙 (𝟙 (unit : P.Free))))) :
    D.IsSquareCompatible σ η := by
  have h := (congrArg (D.IsSquareCompatible σ)
    ((SymmetricMonoidalBicategory.isTransformation (B := P.Free)).rightUnitorNat_natural η)).mpr
      inferInstance
  rw [comp_right_iff] at h
  exact h.of_whiskerRight (WeakInverse.ofEquivalence _)

set_option maxHeartbeats 2000000 in
-- The pasting in (SM2.i) is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- The left unit cell is compatible, by (SM2.i). -/
instance leftUnit_cell (b c : P.Free) : D.IsSquareCompatible σ (leftUnit b c).hom := by
  have e : SM2i (unit : P.Free) b c := SymmetricMonoidalBicategory.sm2i _ _ _
  dsimp only [SM2i, bicategoricalComp] at e
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    id_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc, Category.id_comp, Category.comp_id] at e
  have h := (congrArg (D.IsSquareCompatible σ) e).mp inferInstance
  simp only [comp_left_iff, comp_right_iff] at h
  have h' : D.IsSquareCompatible σ (leftUnit b c).symm.hom := of_tensor_unit_left
    (((h.of_whiskerLeft ((WeakInverse.ofEquivalence
      (SymmetricMonoidalBicategoryData.rightUnitor (unit : P.Free))).tensorRight b |>.tensorRight
        c)).of_whiskerLeft ((WeakInverse.ofEquivalence
      (SymmetricMonoidalBicategoryData.associator (unit : P.Free) unit b)).tensorRight
        c)).of_whiskerLeft (WeakInverse.ofEquivalence _))
  exact IsSquareCompatible.inv (leftUnit b c).symm

set_option maxHeartbeats 2000000 in
-- The pasting in (SM2.ii) is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- The right unit cell is compatible, by (SM2.ii). -/
instance rightUnit_cell (a b : P.Free) : D.IsSquareCompatible σ (rightUnit a b).hom := by
  have e : SM2ii a b (unit : P.Free) := SymmetricMonoidalBicategory.sm2ii _ _ _
  dsimp only [SM2ii, bicategoricalComp] at e
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, id_whiskerRight,
    Bicategory.comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id] at e
  have h := (congrArg (D.IsSquareCompatible σ) e).mp inferInstance
  simp only [comp_left_iff, comp_right_iff] at h
  have h' : D.IsSquareCompatible σ (rightUnit a b).symm.hom := of_tensor_unit_right
    (h.of_whiskerRight ((WeakInverse.ofEquivalence
      (SymmetricMonoidalBicategoryData.associator a (tensorObj b unit) (unit : P.Free))).comp
        ((WeakInverse.tensorLeft a (WeakInverse.ofEquivalence
          (SymmetricMonoidalBicategoryData.associator b unit (unit : P.Free)))).comp
            (WeakInverse.tensorLeft a (WeakInverse.tensorLeft b (WeakInverse.ofEquivalence
              (SymmetricMonoidalBicategoryData.leftUnitor (unit : P.Free))))))))
  exact IsSquareCompatible.inv (rightUnit a b).symm

/-- Every coherence cell is compatible. -/
theorem coherence : ∀ {x y : Word P.Obj} {f g : Sentence P.Hom x y}
    (c : P.toSymmetricMonoidalComputad.Coherence f g),
    D.IsSquareCompatible σ (cohIso (a := Free.mk x) (b := Free.mk y) c).hom
  | x, y, _, _, .identity f => by
    rw [show (cohIso (P := P) (a := Free.mk x) (b := Free.mk y) (Coherence.identity f)).hom =
      𝟙 _ from cell_eq fun _ _ _ _ => rfl]
    exact IsSquareCompatible.id (a := Free.mk x) (b := Free.mk y) f
  | p, q, _, _, .compAssoc f g h =>
    IsSquareCompatible.inv (cohIso (P := P) (a := Free.mk p) (b := Free.mk q)
      (Coherence.compAssoc (G := P.toSymmetricMonoidalComputad) f g h)).symm
      (he := IsSquareCompatible.associator (a := Free.mk _) (b := Free.mk _) (c := Free.mk _) (d
        := Free.mk _) f g h)
  | _, _, _, _, .idComp f =>
    IsSquareCompatible.leftUnitor (a := Free.mk _) (b := Free.mk _) f
  | _, _, _, _, .compId f =>
    IsSquareCompatible.rightUnitor (a := Free.mk _) (b := Free.mk _) f
  | _, _, _, _, .tensorId a b =>
    IsSquareCompatible.inv (cohIso (P := P) (a := Free.mk (.tensor a b))
      (b := Free.mk (.tensor a b))
      (Coherence.tensorId (G := P.toSymmetricMonoidalComputad) a b)).symm
      (he := tensor_id (Free.mk a) (Free.mk b))
  | _, _, _, _, .tensorComp f g f' g' =>
    IsSquareCompatible.inv (cohIso (P := P) (a := Free.mk (.tensor _ _))
      (b := Free.mk (.tensor _ _))
      (Coherence.tensorComp (G := P.toSymmetricMonoidalComputad) f g f' g')).symm
      (he := tensor_mapComp (a := Free.mk _) (a' := Free.mk _) (a'' := Free.mk _) (b := Free.mk
        _) (b' := Free.mk _) (b'' := Free.mk _) f g f' g')
  | _, _, _, _, .idUnit a =>
    id_unit a
  | _, _, _, _, .idCounit a =>
    id_counit a
  | _, _, _, _, .assocUnit a b c =>
    associator_unit (Free.mk a) (Free.mk b) (Free.mk c)
  | _, _, _, _, .assocCounit a b c =>
    associator_counit (Free.mk a) (Free.mk b) (Free.mk c)
  | _, _, _, _, .leftUnitorUnit a =>
    leftUnitor_unit (Free.mk a)
  | _, _, _, _, .leftUnitorCounit a =>
    leftUnitor_counit (Free.mk a)
  | _, _, _, _, .rightUnitorUnit a =>
    rightUnitor_unit (Free.mk a)
  | _, _, _, _, .rightUnitorCounit a =>
    rightUnitor_counit (Free.mk a)
  | _, _, _, _, .braidingUnit a b =>
    braiding_unit a b
  | _, _, _, _, .braidingCounit a b =>
    braiding_counit a b
  | _, _, _, _, .assocNat f g h =>
    IsSquareCompatible.inv (cohIso (P := P) (a := Free.mk (.tensor (.tensor _ _) _))
      (b := Free.mk (.tensor _ (.tensor _ _)))
      (Coherence.assocNat (G := P.toSymmetricMonoidalComputad) f g h)).symm
      (he := associator_nat (a := Free.mk _) (a' := Free.mk _) (b := Free.mk _) (b' := Free.mk _)
        (c := Free.mk _) (c' := Free.mk _) f g h)
  | _, _, _, _, .leftUnitorNat f =>
    IsSquareCompatible.inv (cohIso (P := P) (a := Free.mk (.tensor .unit _)) (b := Free.mk _)
      (Coherence.leftUnitorNat (G := P.toSymmetricMonoidalComputad) f)).symm
      (he := leftUnitor_nat (a := Free.mk _) (a' := Free.mk _) f)
  | _, _, _, _, .rightUnitorNat f =>
    IsSquareCompatible.inv (cohIso (P := P) (a := Free.mk _) (b := Free.mk (.tensor _ .unit))
      (Coherence.rightUnitorNat (G := P.toSymmetricMonoidalComputad) f)).symm
      (he := rightUnitor_nat (a := Free.mk _) (a' := Free.mk _) f)
  | _, _, _, _, .braidingNat f g =>
    IsSquareCompatible.inv (cohIso (P := P) (a := Free.mk (.tensor _ _))
      (b := Free.mk (.tensor _ _))
      (Coherence.braidingNat (G := P.toSymmetricMonoidalComputad) f g)).symm
      (he := braiding_nat (a := Free.mk _) (a' := Free.mk _) (b := Free.mk _) (b' := Free.mk _) f
        g)
  | _, _, _, _, .pentagonator a b c d =>
    pentagonator_cell (Free.mk a) (Free.mk b) (Free.mk c) (Free.mk d)
  | _, _, _, _, .middleUnit a b =>
    middleUnit_cell (Free.mk a) (Free.mk b)
  | _, _, _, _, .leftUnit a b =>
    leftUnit_cell (Free.mk a) (Free.mk b)
  | _, _, _, _, .rightUnit a b =>
    rightUnit_cell (Free.mk a) (Free.mk b)
  | _, _, _, _, .hexagonatorForward a b c =>
    hexagonatorForward_cell (Free.mk a) (Free.mk b) (Free.mk c)
  | _, _, _, _, .hexagonatorReverse a b c =>
    hexagonatorReverse_cell (Free.mk a) (Free.mk b) (Free.mk c)
  | _, _, _, _, .syllepsis a b =>
    syllepsis_cell (Free.mk a) (Free.mk b)

/-- If the generating 2-morphisms are compatible, all 2-morphisms are. -/
theorem of_generators (hgen : ∀ {a b : P.Free} {f g : a ⟶ b} (η : P.Hom₂ f g),
    D.IsSquareCompatible σ (ofHom₂ η)) {a b : P.Free} {f g : a ⟶ b} (η : f ⟶ g) :
    D.IsSquareCompatible σ η := by
  suffices h : ∀ {x y : Word P.Obj} {f g : Sentence P.Hom x y}
      (p : P.toSymmetricMonoidalComputad.Paragraph f g),
      D.IsSquareCompatible σ (cellMk (a := Free.mk x) (b := Free.mk y) p) from
    Quotient.inductionOn η h
  intro x y f g p
  induction p with
  | of η => exact hgen (a := Free.mk _) (b := Free.mk _) η
  | id f =>
    exact IsSquareCompatible.id (a := Free.mk _) (b := Free.mk _) f
  | coh c => exact coherence c
  | cohInv c => exact IsSquareCompatible.inv (cohIso c) (he := coherence c)
  | comp η θ ihη ihθ =>
    exact IsSquareCompatible.comp (a := Free.mk _) (b := Free.mk _) (cellMk η) (cellMk θ)
  | whiskerLeft k η ih =>
    exact IsSquareCompatible.whiskerLeft (a := Free.mk _) (b := Free.mk _) (c := Free.mk _) k
      (cellMk η)
  | whiskerRight η k ih =>
    exact IsSquareCompatible.whiskerRight (a := Free.mk _) (b := Free.mk _) (c := Free.mk _)
      (cellMk η) k
  | tensor η θ ihη ihθ =>
    exact IsSquareCompatible.tensor₂ (a := Free.mk _) (a' := Free.mk _) (b := Free.mk _)
      (b' := Free.mk _) (cellMk η) (cellMk θ)

end IsSquareCompatible

end SymmetricMonoidalPresentation.Free.Components

end Canon
