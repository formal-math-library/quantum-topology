import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairPass

/-!
# The absorption of an exchange of two inserted pairs in layers

The passages of the letters of one inserted pair past another are rearranged by layers: the unit
of the first pair, the exchange of the two 1-morphisms of the pairs, and the exchange of their
products split into exchanges of letters.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- An inserted unit passes both letters, with an identity as its first side. -/
abbrev unitPullSquare (a b z : M) :=
  BicatSquare.changeEdge (unitPass a b z) (idTensorComp a (tensorObj b z))

/-- A unit passes the product of a pair as it passes both letters. -/
def UnitPassSplits (a b z : M) : Prop :=
  BicatSquare.IsNatural
    (BicatSquare.comp (unitInsertSquare (tensorObj a b) z) (blockPull unit a b z))
    (BicatSquare.comp (BicatSquare.id (associator a b z).hom) (unitPullSquare a b z))
    (associatorNatThird a b (leftUnitor z).inv).hom (leftUnitorNat (associator a b z).hom).mate.inv

/-- The exchange of two inserted units. -/
abbrev unitExchange (z : M) :
    BicatSquare (𝟙 z) (swapHead unit unit z)
      ((leftUnitor z).inv ≫ (leftUnitor (tensorObj unit z)).inv)
      ((leftUnitor z).inv ≫ (leftUnitor (tensorObj unit z)).inv) :=
  BicatSquare.changeSides (leftUnitorNat (leftUnitor z).inv).mate.symm (Iso.refl _)
    (BicatSquare.comp (BicatSquare.id (leftUnitor z).inv) (unitInsertSquare unit z))

variable (c : unit ⟶ tensorObj a b)

/-- The exchange of two 1-morphisms of pairs is one passing after the other. -/
theorem isNatural_coevPassSquare_comp (z : M) :
    BicatSquare.IsNatural (swapHeadNat c c (𝟙 z))
      (BicatSquare.comp (swapHeadNat c (𝟙 unit) (𝟙 z)) (coevPassSquare c (tensorObj a b) z))
      (tensorIso (ρ_ c).symm (tensorIso (λ_ c).symm (λ_ (𝟙 z)).symm) ≪≫
        tensorIso (Iso.refl _) (tensorComp (𝟙 unit) (𝟙 z) c (𝟙 z)).symm ≪≫
          (tensorComp c (tensorHom (𝟙 unit) (𝟙 z)) (𝟙 (tensorObj a b))
            (tensorHom c (𝟙 z))).symm).hom
      (tensorIso (λ_ c).symm (tensorIso (ρ_ c).symm (λ_ (𝟙 z)).symm) ≪≫
        tensorIso (Iso.refl _) (tensorComp c (𝟙 z) (𝟙 (tensorObj a b)) (𝟙 z)).symm ≪≫
          (tensorComp (𝟙 unit) (tensorHom c (𝟙 z)) c
            (tensorHom (𝟙 (tensorObj a b)) (𝟙 z))).symm ≪≫
          whiskerLeftIso _ (tensorIso (Iso.refl c) (tensorId (tensorObj a b) z))).hom := by
  have h₁ := swapHeadNat_natural (ρ_ c).inv (λ_ c).inv (λ_ (𝟙 z)).inv
  let A := tensorComp c (tensorHom (𝟙 unit) (𝟙 z)) (𝟙 (tensorObj a b)) (tensorHom c (𝟙 z)) ≪≫
    tensorIso (Iso.refl _) (tensorComp (𝟙 unit) (𝟙 z) c (𝟙 z))
  let B := tensorComp (𝟙 unit) (tensorHom c (𝟙 z)) c (tensorHom (𝟙 (tensorObj a b)) (𝟙 z)) ≪≫
    tensorIso (Iso.refl _) (tensorComp c (𝟙 z) (𝟙 (tensorObj a b)) (𝟙 z))
  have h₂ : BicatSquare.IsNatural (swapHeadNat (c ≫ 𝟙 _) (𝟙 _ ≫ c) (𝟙 z ≫ 𝟙 z))
      ((swapHeadNat c (𝟙 unit) (𝟙 z)).comp (swapHeadNat (𝟙 (tensorObj a b)) c (𝟙 z)))
      A.inv B.inv := by
    rw [swapHeadNat_comp]
    exact (BicatSquare.isNatural_changeSides _ A B).inv_cells
  have h₃ := (BicatSquare.isNatural_refl (swapHeadNat c (𝟙 unit) (𝟙 z))).comp
    (BicatSquare.isNatural_changeSides (swapHeadNat (𝟙 (tensorObj a b)) c (𝟙 z)) (Iso.refl _)
      (tensorIso (Iso.refl c) (tensorId (tensorObj a b) z)))
  rw [coevPassSquare_eq]
  convert h₁.trans (h₂.trans h₃) using 1
  all_goals simp [A, B]

/-- A tensor product of 1-morphisms done one after the other, the first one first. -/
abbrev tensorSplit {x x' y y' : M} (f : x ⟶ x') (g : y ⟶ y') :
    tensorHom f g ≅ tensorHom f (𝟙 y) ≫ tensorHom (𝟙 x') g :=
  (tensorComp f (𝟙 y) (𝟙 x') g ≪≫ tensorIso (ρ_ f) (λ_ g)).symm

/-- A tensor product of 1-morphisms done one after the other, the second one first. -/
abbrev tensorSplit' {x x' y y' : M} (f : x ⟶ x') (g : y ⟶ y') :
    tensorHom f g ≅ tensorHom (𝟙 x) g ≫ tensorHom f (𝟙 y') :=
  (tensorComp (𝟙 x) g f (𝟙 y') ≪≫ tensorIso (λ_ f) (ρ_ g)).symm

/-- The exchange with the unit along the 1-morphism of a pair. -/
abbrev coevUnitSquare (z : M) :
    BicatSquare (swapHead unit unit z) (swapHead (tensorObj a b) unit z)
      (tensorHom c (𝟙 (tensorObj unit z))) (tensorHom (𝟙 unit) (tensorHom c (𝟙 z))) :=
  BicatSquare.changeSides (tensorIso (Iso.refl c) (tensorId unit z)) (Iso.refl _)
    (swapHeadNat c (𝟙 unit) (𝟙 z))

/-- The exchange of the two 1-morphisms of pairs splits. -/
theorem isNatural_swapHeadNat_split (z : M) :
    BicatSquare.IsNatural (swapHeadNat c c (𝟙 z))
      (BicatSquare.comp (coevUnitSquare c z) (coevPassSquare c (tensorObj a b) z))
      (tensorSplit c (tensorHom c (𝟙 z))).hom (tensorSplit' c (tensorHom c (𝟙 z))).hom := by
  have h := (isNatural_coevPassSquare_comp c z).trans
    ((BicatSquare.isNatural_changeSides (swapHeadNat c (𝟙 unit) (𝟙 z))
      (tensorIso (Iso.refl c) (tensorId unit z)) (Iso.refl _)).comp
      (BicatSquare.isNatural_refl (coevPassSquare c (tensorObj a b) z)))
  convert h using 1
  · have hl : tensor.map₂ (((λ_ c).inv ×ₘ (ρ_ (𝟙 z)).inv)) ≫
        (tensor.mapComp (𝟙 unit ×ₘ 𝟙 z) (c ×ₘ 𝟙 z)).hom ≫
          (tensorId unit z).hom ▷ tensorHom c (𝟙 z) = (λ_ (tensorHom c (𝟙 z))).inv := by
      rw [← unitors_inv_equal, ← cancel_mono (λ_ (tensorHom c (𝟙 z))).hom, Iso.inv_hom_id]
      simp only [Category.assoc]
      erw [← tensor.map₂_left_unitor (c ×ₘ 𝟙 z : (unit, z) ⟶ (tensorObj a b, z)),
        ← tensor.map₂_comp,
        show ((λ_ c).inv ×ₘ (λ_ (𝟙 z)).inv) ≫ (λ_ (c ×ₘ 𝟙 z)).hom = 𝟙 _ from
          Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _)]
      exact tensor.map₂_id _
    have k := HomFunctor.tensorComp_natural (𝟙 c) (tensorId unit z).hom
      (𝟙 (𝟙 (tensorObj a b))) (𝟙 (tensorHom c (𝟙 z)))
    simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
      Bicategory.whiskerLeft_id, Category.comp_id, Iso.symm_hom] at k
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at k
    simp
    erw [k, ← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    congr 2
    refine Prod.hom_ext ?_ ?_
    · simp
    · simpa using hl.symm
  · have hr : tensor.map₂ (((ρ_ c).inv ×ₘ (ρ_ (𝟙 z)).inv)) ≫
        (tensor.mapComp (c ×ₘ 𝟙 z) (𝟙 (tensorObj a b) ×ₘ 𝟙 z)).hom ≫
          tensorHom c (𝟙 z) ◁ (tensorId (tensorObj a b) z).hom =
        (ρ_ (tensorHom c (𝟙 z))).inv := by
      rw [← cancel_mono (ρ_ (tensorHom c (𝟙 z))).hom, Iso.inv_hom_id]
      simp only [Category.assoc]
      erw [← tensor.map₂_right_unitor (c ×ₘ 𝟙 z : (unit, z) ⟶ (tensorObj a b, z)),
        ← tensor.map₂_comp,
        show ((ρ_ c).inv ×ₘ (ρ_ (𝟙 z)).inv) ≫ (ρ_ (c ×ₘ 𝟙 z)).hom = 𝟙 _ from
          Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _)]
      exact tensor.map₂_id _
    have k := HomFunctor.tensorComp_natural (𝟙 (𝟙 (unit : M))) (𝟙 (tensorHom c (𝟙 z))) (𝟙 c)
      (tensorId (tensorObj a b) z).hom
    simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
      Bicategory.whiskerLeft_id, Category.comp_id, Iso.symm_hom] at k
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at k
    simp
    erw [k, ← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    congr 2
    refine Prod.hom_ext ?_ ?_
    · simp
    · simpa using hr.symm

/-- The inserted unit passes the 1-morphism of a pair. -/
theorem isNatural_unitInsertSquare_coev (z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (unitInsertSquare unit z) (coevUnitSquare c z))
      (BicatSquare.comp (BicatSquare.id (tensorHom c (𝟙 z)))
        (unitInsertSquare (tensorObj a b) z))
      (interchange c (leftUnitor z).inv).inv (leftUnitorNat (tensorHom c (𝟙 z))).mate.inv := by
  have h := ((BicatSquare.isNatural_refl (unitInsertSquare (unit : M) z)).comp
    (BicatSquare.isNatural_changeSides (swapHeadNat c (𝟙 unit) (𝟙 z))
      (tensorIso (Iso.refl c) (tensorId unit z)) (Iso.refl _)).inv_cells).trans
    (((leftUnitorInvSwapHead_natural c (𝟙 z)).trans
      (BicatSquare.isCompatible_id_paste _).symm).rotate)
  convert h using 1
  · rfl
  · have e : (leftUnitorNat (𝟙 z)).mate = BicatSquare.changeSides (Iso.refl _)
        (tensorId unit z).symm
        (BicatSquare.idSides (leftUnitor z).inv) := by
      rw [isTransformation.leftUnitorNat_id', BicatSquare.mate_changeSides,
        BicatSquare.mate_idSides]
    have k := HomFunctor.tensorComp_natural (𝟙 (𝟙 (unit : M))) (𝟙 (leftUnitor z).inv) (𝟙 c)
      (tensorId unit z).inv
    simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
      Bicategory.whiskerLeft_id, Category.comp_id, Iso.symm_hom] at k
    rw [e]
    simp
    erw [reassoc_of% k, ← tensor.map₂_comp_assoc]
    congr 3
    refine Prod.hom_ext ?_ ?_
    · simp
    · simp [← Bicategory.whiskerLeft_comp_assoc]
  · simp

/-- The first comparison of the layers: the 1-morphism of the second pair is moved behind the
bracketing of the first. -/
abbrev layersFirst (z : M) :
    (leftUnitor z).inv ≫ tensorHom (𝟙 unit) (leftUnitor z).inv ≫ tensorHom c (tensorHom c (𝟙 z)) ≫
        (associator a b (tensorObj (tensorObj a b) z)).hom ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom) ⟶
      coevHead c z ≫ tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).inv) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom c (𝟙 z))) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom) :=
  𝟙 _ ⊗≫ ((leftUnitor z).inv ≫ tensorHom (𝟙 unit) (leftUnitor z).inv) ◁
      (tensorSplit c (tensorHom c (𝟙 z))).hom ▷
        ((associator a b (tensorObj (tensorObj a b) z)).hom ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom)) ⊗≫
    (leftUnitor z).inv ◁ (interchange c (leftUnitor z).inv).inv ▷
      (tensorHom (𝟙 (tensorObj a b)) (tensorHom c (𝟙 z)) ≫
        (associator a b (tensorObj (tensorObj a b) z)).hom ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom)) ⊗≫
    ((leftUnitor z).inv ≫ tensorHom c (𝟙 z) ≫ tensorHom (𝟙 (tensorObj a b)) (leftUnitor z).inv) ◁
      (associatorNatThird a b (tensorHom c (𝟙 z))).hom ▷
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom) ⊗≫
    ((leftUnitor z).inv ≫ tensorHom c (𝟙 z)) ◁
      (associatorNatThird a b (leftUnitor z).inv).hom ▷
        (tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom c (𝟙 z))) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom)) ⊗≫ 𝟙 _

/-- The second comparison of the layers: the second pair is inserted last. -/
abbrev layersSecond (z : M) :
    ((leftUnitor z).inv ≫ (leftUnitor (tensorObj unit z)).inv) ≫ tensorHom c (tensorHom c (𝟙 z)) ≫
        tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
          (associator a b (tensorObj a (tensorObj b z))).hom ≅
      coevHead c z ≫ coevHead c (tensorObj a (tensorObj b z)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((leftUnitor z).inv ≫ (leftUnitor (tensorObj unit z)).inv)
      (whiskerRightIso (tensorSplit' c (tensorHom c (𝟙 z)))
        (tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
          (associator a b (tensorObj a (tensorObj b z))).hom)) ≪⊗≫
    whiskerLeftIso (leftUnitor z).inv
      (whiskerRightIso (leftUnitorNat (tensorHom c (𝟙 z))).mate.symm
        (tensorHom c (𝟙 (tensorObj (tensorObj a b) z)) ≫
          tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
            (associator a b (tensorObj a (tensorObj b z))).hom)) ≪⊗≫
    whiskerLeftIso ((leftUnitor z).inv ≫ tensorHom c (𝟙 z) ≫
        (leftUnitor (tensorObj (tensorObj a b) z)).inv)
      (whiskerRightIso (interchange c (associator a b z).hom)
        (associator a b (tensorObj a (tensorObj b z))).hom) ≪⊗≫
    whiskerLeftIso ((leftUnitor z).inv ≫ tensorHom c (𝟙 z))
      (whiskerRightIso (leftUnitorNat (associator a b z).hom).mate.symm
        (tensorHom c (𝟙 (tensorObj a (tensorObj b z))) ≫
          (associator a b (tensorObj a (tensorObj b z))).hom)) ≪⊗≫ Iso.refl _

/-- The layers between the unit and the bracketings turn into those of the passages. -/
theorem isNatural_layers (z : M) (hU : UnitPassSplits a b z) :
    BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.id (leftUnitor z).inv)
        (BicatSquare.comp (unitInsertSquare unit z)
          (BicatSquare.comp (swapHeadNat c c (𝟙 z))
            (BicatSquare.comp (blockPull (tensorObj a b) a b z) (pairSplit a b z)))))
      (BicatSquare.comp (BicatSquare.id (coevHead c z))
        (BicatSquare.comp (unitPullSquare a b z)
          (BicatSquare.comp (coevPullSquare c a b z) (pairSplit a b z))))
      (layersFirst c z) ((α_ _ _ _).inv ≫ (layersSecond c z).hom) := by
  have ha := isNatural_swapHeadNat_split c z
  have hb := isNatural_unitInsertSquare_coev c z
  have hk := blockPull_coevPull c a b z
  let U := BicatSquare.id (leftUnitor z).inv
  let C := BicatSquare.id (tensorHom c (𝟙 z))
  let L := unitInsertSquare (unit : M) z
  let W := coevPassSquare c (tensorObj a b) z
  let P := blockPull (tensorObj a b) a b z
  let BS := BicatSquare.comp P (pairSplit a b z)
  let MS := BicatSquare.comp (coevPullSquare c a b z) (pairSplit a b z)
  let T := unitPullSquare a b z
  let A := BicatSquare.id (associator a b z).hom
  have s₁ := (isNatural_refl L).comp (ha.comp (isNatural_refl BS))
  have s₂ := (isNatural_refl L).comp (isNatural_comp_assoc (coevUnitSquare c z) W BS)
  have s₃ := (isNatural_comp_assoc L (coevUnitSquare c z) (BicatSquare.comp W BS)).inv_cells
  have s₄ := hb.comp (((isNatural_comp_assoc W P (pairSplit a b z)).inv_cells).trans
    ((hk.comp (isNatural_refl (pairSplit a b z))).trans
      (isNatural_comp_assoc (blockPull unit a b z) (coevPullSquare c a b z) (pairSplit a b z))))
  have s₅ := isNatural_comp_assoc C (unitInsertSquare (tensorObj a b) z)
    (BicatSquare.comp (blockPull unit a b z) MS)
  have s₆ := (isNatural_refl C).comp
    ((isNatural_comp_assoc (unitInsertSquare (tensorObj a b) z) (blockPull unit a b z) MS
      ).inv_cells.trans ((hU.comp (isNatural_refl MS)).trans (isNatural_comp_assoc A T MS)))
  have s₇ := (isNatural_comp_assoc C A (BicatSquare.comp T MS)).inv_cells
  have t := ((isNatural_refl U).comp
    (s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans s₇))))))).trans
    (isNatural_comp_assoc U (BicatSquare.comp C A) (BicatSquare.comp T MS)).inv_cells
  rw [BicatSquare.id_comp, BicatSquare.id_comp] at t
  convert t using 1
  · unfold layersFirst
    generalize (tensorSplit c (tensorHom c (𝟙 z))).hom = S,
      (interchange c (leftUnitor z).inv).inv = I,
      (associatorNatThird a b (tensorHom c (𝟙 z))).hom = A₁,
      (associatorNatThird a b (leftUnitor z).inv).hom = A₂
    bicategory
  · unfold layersSecond
    generalize tensorSplit' c (tensorHom c (𝟙 z)) = S,
      interchange c (associator a b z).hom = I,
      (leftUnitorNat (tensorHom c (𝟙 z))).mate = L₁,
      (leftUnitorNat (associator a b z).hom).mate = L₂
    dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory

/-- The interchange of an inserted pair in its three layers. -/
theorem coevHeadNat_eq {z z' : M} (h : z ⟶ z') :
    coevHeadNat c h =
      BicatSquare.paste (leftUnitorNat h).mate
        (BicatSquare.paste (u := tensorHom c (𝟙 z)) (v := tensorHom c (𝟙 z'))
          (interchange c h).symm (associatorNatThird a b h)) := by
  have e : BicatSquare.paste (u := tensorHom c (𝟙 z)) (v := tensorHom c (𝟙 z'))
      (interchange c h).symm (associatorNatThird a b h) = coevBracketNat c h := by
    ext
    rw [coevBracketNat_eq]
    simp
  rw [e]
  rfl

/-- The interchange of an inserted pair with a composite of three 1-morphisms. -/
theorem coevHeadNat_comp₃ {z₀ z₁ z₂ z₃ : M} (f : z₀ ⟶ z₁) (g : z₁ ⟶ z₂) (k : z₂ ⟶ z₃) :
    coevHeadNat c (f ≫ g ≫ k) =
      BicatSquare.changeSides (Iso.refl _)
        (comp₃TensorLeft a _ _ _ ≪≫ tensorIso (Iso.refl _) (comp₃TensorLeft b f g k))
        (BicatSquare.comp (coevHeadNat c f)
          (BicatSquare.comp (coevHeadNat c g) (coevHeadNat c k))) := by
  rw [coevHeadNat_comp, coevHeadNat_comp, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides]
  congr 1
  · ext; simp
  · have e : ∀ {x y w : M} (u : x ⟶ y) (v : y ⟶ w),
        tensorComp (𝟙 a) (tensorHom (𝟙 b) u) (𝟙 a) (tensorHom (𝟙 b) v) ≪≫
            tensorIso (λ_ (𝟙 a)) (compTensorLeft b u v) =
          compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (compTensorLeft b u v) := by
      intro x y w u v
      ext
      simp only [Iso.trans_hom, Category.assoc]
      congr 1
      change tensorHom₂ _ _ = tensorHom₂ _ _ ≫ tensorHom₂ _ _
      rw [← HomFunctor.tensorHom₂_comp]
      simp
    have h := HomFunctor.compTensorLeft_natural_right a (tensorHom (𝟙 b) f)
      (compTensorLeft b g k).hom
    rw [e, e]
    simp only [comp₃TensorLeft]
    generalize compTensorLeft b g k = A at h ⊢
    generalize compTensorLeft b f (g ≫ k) = B
    generalize compTensorLeft a (tensorHom (𝟙 b) f)
      (tensorHom (𝟙 b) g ≫ tensorHom (𝟙 b) k) = K at h ⊢
    generalize compTensorLeft a (tensorHom (𝟙 b) g) (tensorHom (𝟙 b) k) = L
    generalize compTensorLeft a (tensorHom (𝟙 b) f) (tensorHom (𝟙 b) (g ≫ k)) = J at h ⊢
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
    have hs : (tensorIso (Iso.refl (𝟙 a)) (whiskerLeftIso (tensorHom (𝟙 b) f) A ≪≫ B)).hom =
        tensorHom₂ (𝟙 (𝟙 a)) (tensorHom (𝟙 b) f ◁ A.hom) ≫
          (tensorIso (Iso.refl (𝟙 a)) B).hom := by
      change tensorHom₂ _ _ = _ ≫ tensorHom₂ _ _
      rw [← HomFunctor.tensorHom₂_comp]; simp
    rw [hs, ← reassoc_of% h]
    rfl

/-- Two staircases in a grid of three by three squares agree. -/
theorem grid_eq {B : Type u} [Bicategory.{w, v} B]
    {n₀ n₁ n₂ n₃ m₀ m₁ m₂ m₃ w₀ w₁ w₂ w₃ q₀ q₁ q₂ q₃ : B}
    {h₁ : n₀ ⟶ n₁} {h₂ : n₁ ⟶ n₂} {h₃ : n₂ ⟶ n₃} {U₁ : m₀ ⟶ m₁} {U₂ : m₁ ⟶ m₂} {U₃ : m₂ ⟶ m₃}
    {V₁ : w₀ ⟶ w₁} {V₂ : w₁ ⟶ w₂} {V₃ : w₂ ⟶ w₃} {H₁ : q₀ ⟶ q₁} {H₂ : q₁ ⟶ q₂} {H₃ : q₂ ⟶ q₃}
    {l₀ : n₀ ⟶ m₀} {l₁ : n₁ ⟶ m₁} {l₂ : n₂ ⟶ m₂} {l₃ : n₃ ⟶ m₃} {C₀ : m₀ ⟶ w₀} {C₁ : m₁ ⟶ w₁}
    {C₂ : m₂ ⟶ w₂} {C₃ : m₃ ⟶ w₃} {A₀ : w₀ ⟶ q₀} {A₁ : w₁ ⟶ q₁} {A₂ : w₂ ⟶ q₂} {A₃ : w₃ ⟶ q₃}
    {D : m₁ ⟶ w₂} (L₁ : h₁ ≫ l₁ ≅ l₀ ≫ U₁) (L₂ : h₂ ≫ l₂ ≅ l₁ ≫ U₂) (L₃ : h₃ ≫ l₃ ≅ l₂ ≫ U₃)
    (I₁ : U₁ ≫ C₁ ≅ C₀ ≫ V₁) (I₂ : U₂ ≫ C₂ ≅ C₁ ≫ V₂) (I₃ : U₃ ≫ C₃ ≅ C₂ ≫ V₃)
    (P₁ : V₁ ≫ A₁ ≅ A₀ ≫ H₁) (P₂ : V₂ ≫ A₂ ≅ A₁ ≫ H₂) (P₃ : V₃ ≫ A₃ ≅ A₂ ≫ H₃)
    (S : D ≅ C₁ ≫ V₂) (S' : D ≅ U₂ ≫ C₂) (hS : I₂.hom = S'.inv ≫ S.hom) :
    (𝟙 _ ⊗≫ (l₀ ≫ U₁) ◁ S.hom ▷ (A₂ ≫ H₃) ⊗≫ l₀ ◁ I₁.hom ▷ (V₂ ≫ A₂ ≫ H₃) ⊗≫
          (l₀ ≫ C₀ ≫ V₁) ◁ P₂.hom ▷ H₃ ⊗≫ (l₀ ≫ C₀) ◁ P₁.hom ▷ (H₂ ≫ H₃) ⊗≫
          𝟙 ((l₀ ≫ C₀ ≫ A₀) ≫ H₁ ≫ H₂ ≫ H₃)) ≫
        (BicatSquare.comp
          (BicatSquare.paste (u := l₀) (v := l₁) L₁ (BicatSquare.paste I₁ P₁))
          (BicatSquare.comp (BicatSquare.paste L₂ (BicatSquare.paste I₂ P₂))
            (BicatSquare.paste L₃ (BicatSquare.paste I₃ P₃)))).inv =
      𝟙 (l₀ ≫ U₁ ≫ D ≫ A₂ ≫ H₃) ⊗≫ L₁.inv ▷ (D ≫ A₂ ≫ H₃) ⊗≫ (h₁ ≫ l₁ ≫ D) ◁ P₃.inv ⊗≫
        (h₁ ≫ l₁) ◁ S'.hom ▷ (V₃ ≫ A₃) ⊗≫ h₁ ◁ L₂.inv ▷ (C₂ ≫ V₃ ≫ A₃) ⊗≫
        (h₁ ≫ h₂ ≫ l₂) ◁ I₃.inv ▷ A₃ ⊗≫ (h₁ ≫ h₂) ◁ L₃.inv ▷ (C₃ ≫ A₃) ⊗≫
        𝟙 ((h₁ ≫ h₂ ≫ h₃) ≫ l₃ ≫ C₃ ≫ A₃) := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  have hI : I₂.inv = S.inv ≫ S'.hom := by
    rw [← cancel_mono I₂.hom, Iso.inv_hom_id, hS]; simp
  calc
    _ = 𝟙 _ ⊗≫ (l₀ ≫ U₁) ◁ S.hom ▷ (A₂ ≫ H₃) ⊗≫ l₀ ◁ I₁.hom ▷ (V₂ ≫ A₂ ≫ H₃) ⊗≫
          (l₀ ≫ C₀ ≫ V₁) ◁ P₂.hom ▷ H₃ ⊗≫ (l₀ ≫ C₀) ◁ (P₁.hom ≫ P₁.inv) ▷ (H₂ ≫ H₃) ⊗≫
          l₀ ◁ I₁.inv ▷ (A₁ ≫ H₂ ≫ H₃) ⊗≫ L₁.inv ▷ (C₁ ≫ A₁ ≫ H₂ ≫ H₃) ⊗≫
          (h₁ ≫ l₁ ≫ C₁) ◁ P₂.inv ▷ H₃ ⊗≫ (h₁ ≫ l₁) ◁ I₂.inv ▷ (A₂ ≫ H₃) ⊗≫
          h₁ ◁ L₂.inv ▷ (C₂ ≫ A₂ ≫ H₃) ⊗≫ (h₁ ≫ h₂ ≫ l₂ ≫ C₂) ◁ P₃.inv ⊗≫
          (h₁ ≫ h₂ ≫ l₂) ◁ I₃.inv ▷ A₃ ⊗≫ (h₁ ≫ h₂) ◁ L₃.inv ▷ (C₃ ≫ A₃) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (l₀ ≫ U₁) ◁ S.hom ▷ (A₂ ≫ H₃) ⊗≫ l₀ ◁ I₁.hom ▷ (V₂ ≫ A₂ ≫ H₃) ⊗≫
          l₀ ◁ ((C₀ ≫ V₁) ◁ (P₂.hom ▷ H₃) ≫ I₁.inv ▷ ((A₁ ≫ H₂) ≫ H₃)) ⊗≫
          L₁.inv ▷ (C₁ ≫ A₁ ≫ H₂ ≫ H₃) ⊗≫
          (h₁ ≫ l₁ ≫ C₁) ◁ P₂.inv ▷ H₃ ⊗≫ (h₁ ≫ l₁) ◁ (S.inv ≫ S'.hom) ▷ (A₂ ≫ H₃) ⊗≫
          h₁ ◁ L₂.inv ▷ (C₂ ≫ A₂ ≫ H₃) ⊗≫ (h₁ ≫ h₂ ≫ l₂ ≫ C₂) ◁ P₃.inv ⊗≫
          (h₁ ≫ h₂ ≫ l₂) ◁ I₃.inv ▷ A₃ ⊗≫ (h₁ ≫ h₂) ◁ L₃.inv ▷ (C₃ ≫ A₃) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, hI]; bicategory
    _ = 𝟙 _ ⊗≫ (l₀ ≫ U₁) ◁ S.hom ▷ (A₂ ≫ H₃) ⊗≫
          l₀ ◁ (I₁.hom ≫ I₁.inv) ▷ (V₂ ≫ A₂ ≫ H₃) ⊗≫
          ((l₀ ≫ U₁) ◁ (C₁ ◁ P₂.hom ▷ H₃) ≫ L₁.inv ▷ (C₁ ≫ (A₁ ≫ H₂) ≫ H₃)) ⊗≫
          (h₁ ≫ l₁ ≫ C₁) ◁ P₂.inv ▷ H₃ ⊗≫ (h₁ ≫ l₁) ◁ (S.inv ≫ S'.hom) ▷ (A₂ ≫ H₃) ⊗≫
          h₁ ◁ L₂.inv ▷ (C₂ ≫ A₂ ≫ H₃) ⊗≫ (h₁ ≫ h₂ ≫ l₂ ≫ C₂) ◁ P₃.inv ⊗≫
          (h₁ ≫ h₂ ≫ l₂) ◁ I₃.inv ▷ A₃ ⊗≫ (h₁ ≫ h₂) ◁ L₃.inv ▷ (C₃ ≫ A₃) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((l₀ ≫ U₁) ◁ (S.hom ▷ (A₂ ≫ H₃)) ≫ L₁.inv ▷ ((C₁ ≫ V₂) ≫ A₂ ≫ H₃)) ⊗≫
          (h₁ ≫ l₁ ≫ C₁) ◁ (P₂.hom ≫ P₂.inv) ▷ H₃ ⊗≫
          (h₁ ≫ l₁) ◁ (S.inv ≫ S'.hom) ▷ (A₂ ≫ H₃) ⊗≫
          h₁ ◁ L₂.inv ▷ (C₂ ≫ A₂ ≫ H₃) ⊗≫ (h₁ ≫ h₂ ≫ l₂ ≫ C₂) ◁ P₃.inv ⊗≫
          (h₁ ≫ h₂ ≫ l₂) ◁ I₃.inv ▷ A₃ ⊗≫ (h₁ ≫ h₂) ◁ L₃.inv ▷ (C₃ ≫ A₃) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ L₁.inv ▷ (D ≫ A₂ ≫ H₃) ⊗≫
          (h₁ ≫ l₁) ◁ ((S.hom ≫ S.inv) ≫ S'.hom) ▷ (A₂ ≫ H₃) ⊗≫
          h₁ ◁ (L₂.inv ▷ (C₂ ≫ A₂ ≫ H₃) ≫ (h₂ ≫ l₂) ◁ (C₂ ◁ P₃.inv)) ⊗≫
          (h₁ ≫ h₂ ≫ l₂) ◁ I₃.inv ▷ A₃ ⊗≫ (h₁ ≫ h₂) ◁ L₃.inv ▷ (C₃ ≫ A₃) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ L₁.inv ▷ (D ≫ A₂ ≫ H₃) ⊗≫
          (h₁ ≫ l₁) ◁ (S'.hom ▷ (A₂ ≫ H₃) ≫ (U₂ ≫ C₂) ◁ P₃.inv) ⊗≫
          h₁ ◁ L₂.inv ▷ (C₂ ≫ V₃ ≫ A₃) ⊗≫
          (h₁ ≫ h₂ ≫ l₂) ◁ I₃.inv ▷ A₃ ⊗≫ (h₁ ≫ h₂) ◁ L₃.inv ▷ (C₃ ≫ A₃) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id, Category.id_comp]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The two staircases as comparisons of layers. -/
theorem grid_layers {B : Type u} [Bicategory.{w, v} B]
    {n₀ n₁ n₂ n₃ m₀ m₁ m₂ m₃ w₀ w₁ w₂ w₃ q₀ q₁ q₂ q₃ : B}
    {h₁ : n₀ ⟶ n₁} {h₂ : n₁ ⟶ n₂} {h₃ : n₂ ⟶ n₃} {U₁ : m₀ ⟶ m₁} {U₂ : m₁ ⟶ m₂} {U₃ : m₂ ⟶ m₃}
    {V₁ : w₀ ⟶ w₁} {V₂ : w₁ ⟶ w₂} {V₃ : w₂ ⟶ w₃} {H₁ : q₀ ⟶ q₁} {H₂ : q₁ ⟶ q₂} {H₃ : q₂ ⟶ q₃}
    {l₀ : n₀ ⟶ m₀} {l₁ : n₁ ⟶ m₁} {l₂ : n₂ ⟶ m₂} {l₃ : n₃ ⟶ m₃} {C₀ : m₀ ⟶ w₀} {C₁ : m₁ ⟶ w₁}
    {C₂ : m₂ ⟶ w₂} {C₃ : m₃ ⟶ w₃} {A₀ : w₀ ⟶ q₀} {A₁ : w₁ ⟶ q₁} {A₂ : w₂ ⟶ q₂} {A₃ : w₃ ⟶ q₃}
    {D : m₁ ⟶ w₂} (L₁ : h₁ ≫ l₁ ≅ l₀ ≫ U₁) (L₂ : h₂ ≫ l₂ ≅ l₁ ≫ U₂) (L₃ : h₃ ≫ l₃ ≅ l₂ ≫ U₃)
    (I₁ : U₁ ≫ C₁ ≅ C₀ ≫ V₁) (I₂ : U₂ ≫ C₂ ≅ C₁ ≫ V₂) (I₃ : U₃ ≫ C₃ ≅ C₂ ≫ V₃)
    (P₁ : V₁ ≫ A₁ ≅ A₀ ≫ H₁) (P₂ : V₂ ≫ A₂ ≅ A₁ ≫ H₂) (P₃ : V₃ ≫ A₃ ≅ A₂ ≫ H₃)
    (S : D ≅ C₁ ≫ V₂) (S' : D ≅ U₂ ≫ C₂) (hS : I₂.hom = S'.inv ≫ S.hom) {H : q₀ ⟶ q₃}
    (T : H₁ ≫ H₂ ≫ H₃ ≅ H)
    (K : BicatSquare (l₀ ≫ C₀ ≫ A₀) (l₃ ≫ C₃ ≫ A₃) (h₁ ≫ h₂ ≫ h₃) H)
    (hK : K.hom =
      (BicatSquare.comp (BicatSquare.paste (u := l₀) (v := l₁) L₁ (BicatSquare.paste I₁ P₁))
        (BicatSquare.comp (BicatSquare.paste L₂ (BicatSquare.paste I₂ P₂))
          (BicatSquare.paste L₃ (BicatSquare.paste I₃ P₃)))).hom ≫
        (l₀ ≫ C₀ ≫ A₀) ◁ T.hom) :
    ((α_ l₀ U₁ (D ≫ A₂ ≫ H₃)).symm ≪≫ whiskerRightIso L₁.symm _ ≪≫
        whiskerLeftIso (h₁ ≫ l₁) (whiskerLeftIso D P₃.symm)).hom ≫
      (Iso.refl ((h₁ ≫ l₁) ≫ D ≫ V₃ ≫ A₃) ≪⊗≫
        whiskerLeftIso (h₁ ≫ l₁) (whiskerRightIso S' (V₃ ≫ A₃)) ≪⊗≫
        whiskerLeftIso h₁ (whiskerRightIso L₂.symm (C₂ ≫ V₃ ≫ A₃)) ≪⊗≫
        whiskerLeftIso (h₁ ≫ h₂ ≫ l₂) (whiskerRightIso I₃.symm A₃) ≪⊗≫
        whiskerLeftIso (h₁ ≫ h₂) (whiskerRightIso L₃.symm (C₃ ≫ A₃)) ≪⊗≫
        Iso.refl ((h₁ ≫ h₂ ≫ h₃) ≫ (l₃ ≫ C₃ ≫ A₃))).hom =
      (𝟙 _ ⊗≫ (l₀ ≫ U₁) ◁ S.hom ▷ (A₂ ≫ H₃) ⊗≫ l₀ ◁ I₁.hom ▷ (V₂ ≫ A₂ ≫ H₃) ⊗≫
        (l₀ ≫ C₀ ≫ V₁) ◁ P₂.hom ▷ H₃ ⊗≫ (l₀ ≫ C₀) ◁ P₁.hom ▷ (H₂ ≫ H₃) ⊗≫
        𝟙 ((l₀ ≫ C₀ ≫ A₀) ≫ H₁ ≫ H₂ ≫ H₃)) ≫
        (whiskerLeftIso (l₀ ≫ C₀ ≫ A₀) T ≪≫ K.symm).hom := by
  have hi : (whiskerLeftIso (l₀ ≫ C₀ ≫ A₀) T ≪≫ K.symm).hom =
      (BicatSquare.comp (BicatSquare.paste (u := l₀) (v := l₁) L₁ (BicatSquare.paste I₁ P₁))
        (BicatSquare.comp (BicatSquare.paste L₂ (BicatSquare.paste I₂ P₂))
          (BicatSquare.paste L₃ (BicatSquare.paste I₃ P₃)))).inv := by
    generalize BicatSquare.comp (BicatSquare.paste (u := l₀) (v := l₁) L₁ _) _ = X at hK ⊢
    rw [Iso.trans_hom, Iso.symm_hom, ← cancel_mono K.hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, hK, Iso.inv_hom_id_assoc, whiskerLeftIso_hom]
  rw [hi, grid_eq L₁ L₂ L₃ I₁ I₂ I₃ P₁ P₂ P₃ S S' hS]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

/-- Naturality is kept when the second edge is changed along one 2-cell. -/
theorem isNatural_changeEdge_snd {B : Type u} [Bicategory.{w, v} B] {p p' q q' : B} {u : p ⟶ q}
    {v v' : p' ⟶ q'} {f f₁ : p ⟶ p'} {g g₁ : q ⟶ q'} {s : BicatSquare u v f g}
    {t : BicatSquare u v f₁ g₁} {η : f ⟶ f₁} {θ : g ⟶ g₁} (e : v' ≅ v)
    (h : BicatSquare.IsNatural s t η θ) :
    BicatSquare.IsNatural (u := u) (v := v') (whiskerLeftIso f e ≪≫ s) (whiskerLeftIso f₁ e ≪≫ t)
      η θ := by
  simp only [BicatSquare.IsNatural] at h ⊢
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [← whisker_exchange_assoc, h, Category.assoc]

/-- Changes of sides and of the last edge are moved outside three stacked squares. -/
theorem comp_regroup {B : Type u} [Bicategory.{w, v} B] {p₀ p₁ p₂ p₃ p₄ q₂ q₃ q₄ : B}
    {l : p₀ ⟶ p₁} {f₁ : p₁ ⟶ p₂} {g₁ : p₁ ⟶ q₂} {F : p₀ ⟶ p₂} {n : p₂ ⟶ p₃} {n' : q₂ ⟶ q₃}
    {r r₁ : p₃ ⟶ p₄} {r' : q₃ ⟶ q₄} {s₂ : p₂ ⟶ q₂} {s₃ : p₃ ⟶ q₃} {s₄ s₄' : p₄ ⟶ q₄}
    (L : l ≫ f₁ ≅ F) (A : r ≅ r₁) (e : s₄' ≅ s₄) (U : BicatSquare (𝟙 p₁) s₂ f₁ g₁)
    (N : BicatSquare s₂ s₃ n n') (R : BicatSquare s₃ s₄ r r') :
    BicatSquare.comp
        (BicatSquare.changeSides L (Iso.refl _) (BicatSquare.comp (BicatSquare.id l) U))
        (BicatSquare.comp N
          (whiskerLeftIso r₁ e ≪≫ BicatSquare.changeSides A (Iso.refl _) R :
            BicatSquare s₃ s₄' r₁ r')) =
      BicatSquare.changeSides
        ((α_ l f₁ (n ≫ r)).symm ≪≫ whiskerRightIso L _ ≪≫ whiskerLeftIso F (whiskerLeftIso n A))
        (α_ l g₁ (n' ≫ r')).symm
        (whiskerLeftIso _ e ≪≫
          BicatSquare.comp (BicatSquare.id l) (BicatSquare.comp U (BicatSquare.comp N R))) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ F ◁ n ◁ (r₁ ◁ e.hom ≫ A.inv ▷ s₄) ⊗≫ F ◁ n ◁ R.hom ⊗≫
          F ◁ N.hom ▷ r' ⊗≫ L.inv ▷ (s₂ ≫ n' ≫ r') ⊗≫ l ◁ U.hom ▷ (n' ≫ r') ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (F ≫ n) ◁ A.inv ▷ s₄' ⊗≫ F ◁ n ◁ r ◁ e.hom ⊗≫ F ◁ n ◁ R.hom ⊗≫
          (F ◁ (N.hom ▷ r') ≫ L.inv ▷ ((s₂ ≫ n') ≫ r')) ⊗≫ l ◁ U.hom ▷ (n' ≫ r') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (F ≫ n) ◁ A.inv ▷ s₄' ⊗≫ F ◁ n ◁ r ◁ e.hom ⊗≫
          (F ◁ (n ◁ R.hom) ≫ L.inv ▷ (n ≫ s₃ ≫ r')) ⊗≫ (l ≫ f₁) ◁ N.hom ▷ r' ⊗≫
          l ◁ U.hom ▷ (n' ≫ r') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (F ≫ n) ◁ A.inv ▷ s₄' ⊗≫ (F ◁ (n ◁ r ◁ e.hom) ≫ L.inv ▷ (n ≫ r ≫ s₄)) ⊗≫
          (l ≫ f₁) ◁ n ◁ R.hom ⊗≫ (l ≫ f₁) ◁ N.hom ▷ r' ⊗≫
          l ◁ U.hom ▷ (n' ≫ r') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Changes of the side and of the first edge are moved outside stacked squares. -/
theorem comp_regroup' {B : Type u} [Bicategory.{w, v} B] {p₀ p₁ p₂ p₃ q₂ q₃ : B} {l : p₀ ⟶ p₁}
    {f₁ : p₁ ⟶ p₂} {g₁ : p₁ ⟶ q₂} {r : p₂ ⟶ p₃} {r' : q₂ ⟶ q₃} {T' : p₁ ⟶ p₃} {X : p₀ ⟶ p₃}
    {u₁ : p₁ ⟶ p₁} {s₂ : p₂ ⟶ q₂} {s₃ s₃' : p₃ ⟶ q₃} (K : X ≅ l ≫ T') (T : f₁ ≫ r ≅ T')
    (e : s₃' ≅ s₃) (i : u₁ ≅ 𝟙 p₁) (U : BicatSquare u₁ s₂ f₁ g₁)
    (R : BicatSquare s₂ s₃ r r') :
    BicatSquare.changeSides K.symm (Iso.refl _)
        (BicatSquare.comp (BicatSquare.id l)
          (whiskerLeftIso T' e ≪≫ BicatSquare.changeEdge
            (BicatSquare.changeSides T (Iso.refl _) (BicatSquare.comp U R)) i :
            BicatSquare (𝟙 p₁) s₃' T' (g₁ ≫ r'))) =
      BicatSquare.changeSides (whiskerLeftIso l T ≪≫ K.symm) (Iso.refl _)
        (whiskerLeftIso _ e ≪≫
          BicatSquare.comp (BicatSquare.id l)
            (BicatSquare.comp (BicatSquare.changeEdge U i) R)) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ K.hom ▷ s₃' ⊗≫ l ◁ (T' ◁ e.hom ≫ T.inv ▷ s₃) ⊗≫ l ◁ f₁ ◁ R.hom ⊗≫
          l ◁ U.hom ▷ r' ⊗≫ l ◁ i.hom ▷ (g₁ ≫ r') ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The passages of one inserted pair past another are the exchange in three layers. -/
theorem twoPairsPass_eq (z : M) (hU : UnitPassSplits a b z) :
    twoPairsPass c z =
      BicatSquare.changeSides (layersSecond c z) (layersSecond c z)
        (BicatSquare.comp (unitExchange z)
          (BicatSquare.comp (swapHeadNat c c (𝟙 z)) (pairExchange a b z))) := by
  have h := isNatural_changeEdge_snd (passesBlockSwap a b z).symm (isNatural_layers c z hU)
  let P : _ ≅ ((leftUnitor z).inv ≫ (leftUnitor (tensorObj unit z)).inv) ≫
      tensorHom c (tensorHom c (𝟙 z)) ≫ tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
        (associator a b (tensorObj a (tensorObj b z))).hom :=
    (α_ _ _ _).symm ≪≫
      whiskerRightIso (leftUnitorNat (leftUnitor z).inv).mate.symm _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (associatorNatThird a b _).symm)
  let Q : _ ≅ coevHead c z ≫ coevHead c (tensorObj a (tensorObj b z)) :=
    whiskerLeftIso (coevHead c z) (coevHeadTensorTwice c z) ≪≫
      (coevHeadNat c (coevHead c z)).symm
  have e₁ : BicatSquare.comp (unitExchange z)
      (BicatSquare.comp (swapHeadNat c c (𝟙 z)) (pairExchange a b z)) =
      BicatSquare.changeSides P (α_ _ _ _).symm
        (whiskerLeftIso _ (passesBlockSwap a b z).symm ≪≫
          BicatSquare.comp (BicatSquare.id (leftUnitor z).inv)
            (BicatSquare.comp (unitInsertSquare unit z)
              (BicatSquare.comp (swapHeadNat c c (𝟙 z))
                (BicatSquare.comp (blockPull (tensorObj a b) a b z) (pairSplit a b z))))) := by
    refine (comp_regroup (leftUnitorNat (leftUnitor z).inv).mate.symm
      (associatorNatThird a b (associator a b z).hom).symm (passesBlockSwap a b z).symm
      (unitInsertSquare unit z) (swapHeadNat c c (𝟙 z))
      (BicatSquare.comp (blockPull (tensorObj a b) a b z) (pairSplit a b z))).trans ?_
    rfl
  have e₂ : twoPairsPass c z =
      BicatSquare.changeSides Q (Iso.refl _)
        (whiskerLeftIso _ (passesBlockSwap a b z).symm ≪≫
          BicatSquare.comp (BicatSquare.id (coevHead c z))
            (BicatSquare.comp (unitPullSquare a b z)
              (BicatSquare.comp (coevPullSquare c a b z) (pairSplit a b z)))) := by
    simp only [twoPairsPass, pairPass_eq]
    exact comp_regroup' (coevHeadNat c (coevHead c z)) (coevHeadTensorTwice c z)
      (passesBlockSwap a b z).symm (idTensorComp a (tensorObj b z)) (unitPass a b z)
      (BicatSquare.comp (coevPullSquare c a b z) (pairSplit a b z))
  have hp : P.hom ≫ (layersSecond c z).hom = layersFirst c z ≫ Q.hom := by
    have hK := coevHeadNat_comp₃ c (leftUnitor z).inv (tensorHom c (𝟙 z)) (associator a b z).hom
    simp only [coevHeadNat_eq c (leftUnitor z).inv, coevHeadNat_eq c (tensorHom c (𝟙 z)),
      coevHeadNat_eq c (associator a b z).hom] at hK
    exact grid_layers (leftUnitorNat (leftUnitor z).inv).mate
      (leftUnitorNat (tensorHom c (𝟙 z))).mate (leftUnitorNat (associator a b z).hom).mate
      (interchange c (leftUnitor z).inv).symm (interchange c (tensorHom c (𝟙 z))).symm
      (interchange c (associator a b z).hom).symm
      (associatorNatThird a b (leftUnitor z).inv) (associatorNatThird a b (tensorHom c (𝟙 z)))
      (associatorNatThird a b (associator a b z).hom) (tensorSplit c (tensorHom c (𝟙 z)))
      (tensorSplit' c (tensorHom c (𝟙 z))) (by simp; erw [← tensor.map₂_comp_assoc]; simp)
      (coevHeadTensorTwice c z) (coevHeadNat c (coevHead c z)) (by simp [hK])
  rw [e₁, e₂]
  exact (h.changeSides hp (by simp)).changeSides_eq.symm

end Canon.SymmetricMonoidalBicategoryData
