import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.SlideLayers
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.BraidMove
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Zigzags.Second
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SwapUnitOver

/-!
# The squares of the braidings of a letter with a pair and with the unit

Read in front of a list, the braiding of a letter with two letters is the exchange with their
product followed by the cell which splits that exchange behind the bracketing, and the braiding
with the unit is the exchange with the unit followed by the cell by which the letter slides past
it.

## Main results

* `SymmetricMonoidalComputad.PathReading.isCompatible_braidReading_pair`,
  `isCompatible_braidReading_unit`.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u t g

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B]

/-- Changed sides on a composite of three, nested to the right, collect on the composite nested to
the left. -/
theorem changeSides_comp₃_left {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {f₁ : a₀ ⟶ a₁} {f₂ : a₁ ⟶ a₂} {f₃ : a₂ ⟶ a₃} {F' : a₁ ⟶ a₃}
    {F : a₀ ⟶ a₃} {g₁ g₁' : b₀ ⟶ b₁} {g₂ g₂' : b₁ ⟶ b₂} {g₃ : b₂ ⟶ b₃} {G' : b₁ ⟶ b₃}
    {G : b₀ ⟶ b₃} (C₁ : f₁ ≫ F' ≅ F) (C₂ : f₂ ≫ f₃ ≅ F') (E₁ : g₁' ≫ G' ≅ G)
    (E₂ : g₂' ≫ g₃ ≅ G') (e₁ : g₁ ≅ g₁') (e₂ : g₂ ≅ g₂') (s : BicatSquare u₀ u₁ f₁ g₁)
    (t : BicatSquare u₁ u₂ f₂ g₂) (r : BicatSquare u₂ u₃ f₃ g₃) :
    changeSides C₁ E₁ (BicatSquare.comp (changeSides (Iso.refl f₁) e₁ s)
        (changeSides C₂ E₂ (BicatSquare.comp (changeSides (Iso.refl f₂) e₂ t) r))) =
      changeSides (α_ _ _ _ ≪≫ whiskerLeftIso f₁ C₂ ≪≫ C₁)
        (α_ _ _ _ ≪≫ whiskerRightIso e₁ _ ≪≫
          whiskerLeftIso g₁' (whiskerRightIso e₂ g₃ ≪≫ E₂) ≪≫ E₁)
        (BicatSquare.comp (BicatSquare.comp s t) r) := by
  simp only [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides, BicatSquare.comp_assoc_symm]
  congr 1
  · ext
    simp
  · ext
    dsimp [whiskerLeftIso, whiskerRightIso]
    calc
      _ = 𝟙 _ ⊗≫ (g₁ ◁ (e₂.hom ▷ g₃ ≫ E₂.hom) ≫ e₁.hom ▷ G') ⊗≫ E₁.hom := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory

/-- A square natural to a composite of three is that composite, nested to the right with changed
sides, when the two 2-cells are the changes. -/
theorem changeSides_comp₃_eq {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {f₁ : a₀ ⟶ a₁} {f₂ : a₁ ⟶ a₂} {f₃ : a₂ ⟶ a₃} {F' : a₁ ⟶ a₃}
    {F F₀ : a₀ ⟶ a₃} {f₁₂ : a₀ ⟶ a₂} {g₁ g₁' : b₀ ⟶ b₁} {g₂ g₂' : b₁ ⟶ b₂} {g₃ : b₂ ⟶ b₃}
    {G' : b₁ ⟶ b₃} {G G₀ : b₀ ⟶ b₃} {C₁ : f₁ ≫ F' ≅ F} {C₂ : f₂ ≫ f₃ ≅ F'} {σ : F ≅ F₀}
    {E₁ : g₁' ≫ G' ≅ G} {E₂ : g₂' ≫ g₃ ≅ G'} {e₁ : g₁ ≅ g₁'} {e₂ : g₂ ≅ g₂'} {e : G₀ ≅ G}
    {C : f₁ ≫ f₂ ≅ f₁₂} {s : BicatSquare u₀ u₁ f₁ g₁} {t : BicatSquare u₁ u₂ f₂ g₂}
    {r : BicatSquare u₂ u₃ f₃ g₃} {R : BicatSquare u₀ u₃ F₀ G₀} {p : f₁₂ ≫ f₃ ⟶ F₀}
    {q : (g₁ ≫ g₂) ≫ g₃ ⟶ G₀}
    (h : IsNatural (BicatSquare.comp (changeSides C (Iso.refl _) (BicatSquare.comp s t)) r) R p q)
    (hp : C.hom ▷ f₃ ≫ p = (α_ _ _ _ ≪≫ whiskerLeftIso f₁ C₂ ≪≫ C₁ ≪≫ σ).hom)
    (hq : q ≫ e.hom = (α_ _ _ _ ≪≫ whiskerRightIso e₁ _ ≪≫
      whiskerLeftIso g₁' (whiskerRightIso e₂ g₃ ≪≫ E₂) ≪≫ E₁).hom) :
    changeSides σ (Iso.refl G) (changeSides C₁ E₁
        (BicatSquare.comp (changeSides (Iso.refl f₁) e₁ s)
          (changeSides C₂ E₂ (BicatSquare.comp (changeSides (Iso.refl f₂) e₂ t) r)))) =
      changeSides (Iso.refl F₀) e R := by
  rw [changeSides_comp₃_left, changeSides_changeSides]
  have h₀ := ((isNatural_changeSides (BicatSquare.comp s t) C (Iso.refl _)).comp
    (isNatural_refl r)).trans h
  refine IsNatural.eq_of_id (h₀.changeSides ?_ ?_)
  · simp only [Bicategory.whiskerLeft_id, Category.comp_id, Iso.refl_hom, hp]
    simp
  · simp only [Iso.refl_hom, Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
      Category.comp_id, hq]
    simp

/-- A composite read through an equivalence, composed with the square on an inverse of its last
factor, inserts the inverse equivalences in front of the first factor alone. -/
theorem isNatural_comp_inverse_insert {p₁ p₂ p₃ n₁ n₂ m₁ q : B} {F₁ : p₁ ⟶ p₂} {A : p₂ ⟶ p₃}
    {A' : p₃ ⟶ p₂} (i : WeakInverse A A') (hi : IsZigzag i.unit.symm i.counit) {T : p₃ ⟶ q}
    {a₁ : p₂ ⟶ m₁} {a₂ : m₁ ⟶ q} (π : A ≫ T ≅ a₁ ≫ a₂) (e : p₁ ≌ n₁) {w : n₁ ⟶ n₂} {w' : n₂ ⟶ n₁}
    (η : 𝟙 n₁ ≅ w ≫ w') {F : p₁ ⟶ p₃} (C : F₁ ≫ A ≅ F) :
    IsNatural
      (BicatSquare.comp
        (whiskerRightIso C.symm T ≪⊗≫ whiskerLeftIso F₁ π ≪⊗≫
            whiskerRightIso e.unit (F₁ ≫ a₁ ≫ a₂) ≪⊗≫
            whiskerLeftIso e.hom (whiskerRightIso η (e.inv ≫ F₁ ≫ a₁ ≫ a₂)) ≪⊗≫ Iso.refl _ :
          BicatSquare (e.hom ≫ w) T F (w' ≫ (e.inv ≫ F₁ ≫ a₁) ≫ a₂))
        (whiskerLeftIso A' ((ρ_ _).symm ≪≫ (π ≪≫ (ρ_ _).symm).symm) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso i.counit T ≪≫ λ_ T ≪≫ (ρ_ T).symm :
          BicatSquare T (a₁ ≫ a₂) A' (𝟙 q)))
      (BicatSquare.paste
        ((λ_ _).symm ≪≫ whiskerRightIso e.unit _ ≪≫ α_ _ _ _ :
          BicatSquare e.hom a₁ F₁ (e.inv ≫ F₁ ≫ a₁))
        ((λ_ _).symm ≪≫ whiskerRightIso η _ ≪≫ α_ _ _ _ :
          BicatSquare w a₂ (e.inv ≫ F₁ ≫ a₁) (w' ≫ (e.inv ≫ F₁ ≫ a₁) ≫ a₂)))
      (C.inv ▷ A' ≫ (α_ _ _ _).hom ≫ F₁ ◁ i.unit.inv ≫ (ρ_ F₁).hom) (ρ_ _).hom := by
  simp only [IsZigzag, Iso.symm_hom] at hi
  simp only [IsNatural]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  have hi' : A ◁ i.counit.hom ≫ (ρ_ A).hom = (α_ A A' A).inv ≫ i.unit.inv ▷ A ≫ (λ_ A).hom := by
    rw [hi, Iso.inv_hom_id_assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (F ◁ (A' ◁ π.inv ⊗≫ i.counit.hom ▷ T) ≫ C.inv ▷ (𝟙 p₃ ≫ T)) ⊗≫
          F₁ ◁ π.hom ⊗≫ e.unit.hom ▷ (F₁ ≫ a₁ ≫ a₂) ⊗≫
          e.hom ◁ η.hom ▷ (e.inv ≫ F₁ ≫ a₁ ≫ a₂) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ C.inv ▷ (A' ≫ a₁ ≫ a₂) ⊗≫ F₁ ◁ ((A ≫ A') ◁ π.inv ⊗≫
          (A ◁ i.counit.hom ≫ (ρ_ A).hom) ▷ T ⊗≫ π.hom) ⊗≫ e.unit.hom ▷ (F₁ ≫ a₁ ≫ a₂) ⊗≫
          e.hom ◁ η.hom ▷ (e.inv ≫ F₁ ≫ a₁ ≫ a₂) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ C.inv ▷ (A' ≫ a₁ ≫ a₂) ⊗≫ F₁ ◁ (((A ≫ A') ◁ π.inv ≫
          i.unit.inv ▷ (A ≫ T)) ⊗≫ π.hom) ⊗≫ e.unit.hom ▷ (F₁ ≫ a₁ ≫ a₂) ⊗≫
          e.hom ◁ η.hom ▷ (e.inv ≫ F₁ ≫ a₁ ≫ a₂) ⊗≫ 𝟙 _ := by
      rw [hi']; bicategory
    _ = 𝟙 _ ⊗≫ C.inv ▷ (A' ≫ a₁ ≫ a₂) ⊗≫ F₁ ◁ (i.unit.inv ▷ (a₁ ≫ a₂) ⊗≫
          (π.inv ≫ π.hom)) ⊗≫ e.unit.hom ▷ (F₁ ≫ a₁ ≫ a₂) ⊗≫
          e.hom ◁ η.hom ▷ (e.inv ≫ F₁ ≫ a₁ ≫ a₂) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end BicatSquare

namespace SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A pseudofunctor carries a cell followed by a cancellation to the cancellation of the
images behind the image of the cell. -/
theorem map₂_cancel_behind {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C] (F : B ⥤ᵖ C)
    {p q r : B} {f : p ⟶ q} {g : q ⟶ r} {g' : r ⟶ q} {f' : p ⟶ r} (η : f' ⟶ f ≫ g)
    (u : 𝟙 q ≅ g ≫ g') :
    F.map₂ η ▷ F.map g' ≫ (F.mapComp f g).hom ▷ F.map g' ≫ (α_ _ _ _).hom ≫
        F.map f ◁ ((F.mapId q).symm ≪≫ F.map₂Iso u ≪≫ F.mapComp g g').inv ≫ (ρ_ _).hom =
      (F.mapComp f' g').inv ≫
        F.map₂ (η ▷ g' ≫ (α_ f g g').hom ≫ f ◁ u.inv ≫ (ρ_ f).hom) := by
  simp only [F.map₂_comp, F.map₂_whisker_right, F.map₂_associator, F.map₂_whisker_left,
    F.map₂_right_unitor, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv]
  simp

/-- The exchange with a product is read by two exchanges with its factors behind the bracketings. -/
theorem isNatural_chartTripleTwoExchanges_comp (x a b z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (chartTripleTwoExchanges x a b z)
        (inverseSquare (.ofEquivalence (associator a b x))
          (pentagonator a b x z ≪≫ (ρ_ _).symm)))
      (BicatSquare.paste (swapHeadSquare x (tensorObj a b) z) (pairInsertSquare x a b z).symm)
      ((compTensorRight _ _ z).hom ≫
        tensorHom₂ ((hexagonExchange x a b).hom ▷ (associator a b x).inv ≫ (α_ _ _ _).hom ≫
          braiding x (tensorObj a b) ◁ (associator a b x).unit.inv ≫ (ρ_ _).hom) (𝟙 (𝟙 z)))
      (ρ_ _).hom := by
  have h₁ := (isNatural_blockExchange x a b z).comp (BicatSquare.isNatural_refl
    (inverseSquare (.ofEquivalence (associator a b x))
      (pentagonator a b x z ≪≫ (ρ_ _).symm)))
  have h₂ := BicatSquare.isNatural_comp_inverse_insert
    ((WeakInverse.ofEquivalence (associator a b x)).tensorRight z) (by
      have := isZigzag_cancelTensorRight (isZigzag_equivalence (associator a b x)) z
      simpa [IsZigzag] using this)
    (pentagonator a b x z) (associator x (tensorObj a b) z)
    (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit
    (F₁ := tensorHom (braiding x (tensorObj a b)) (𝟙 z))
    (compTensorRight (braiding x (tensorObj a b)) (associator a b x).hom z)
  have hk : BicatSquare.IsNatural
      ((λ_ _).symm ≪≫ whiskerRightIso
          (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit _ ≪≫ α_ _ _ _ :
        BicatSquare (tensorHom (𝟙 x) (associator a b z).hom) (associator a b (tensorObj x z)).hom
          (swapHead x (tensorObj a b) z) (tensorHom (𝟙 x) (associator a b z).inv ≫
            swapHead x (tensorObj a b) z ≫ (associator a b (tensorObj x z)).hom))
      (pairInsertSquare x a b z).symm (𝟙 _) (blockExchange x a b z).inv := by
    simp only [BicatSquare.IsNatural, pairInsertSquare]
    dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory
  have h₃ := (BicatSquare.isNatural_refl (swapHeadSquare x (tensorObj a b) z)).paste hk
  have h := h₁.trans (h₂.trans h₃)
  convert h using 1
  · simp only [Category.comp_id, Bicategory.whiskerLeft_id]
    have k := map₂_cancel_behind (SymmetricMonoidalHomomorphism.rightTensoring z)
      (hexagonExchange x a b).hom (associator a b x).unit
    rw [rightTensoring_mapId] at k
    exact k.symm
  · simp

/-- The braiding with the unit and the inverse unitors agree over the factor. -/
theorem isOver_braidingUnitSplit (x : M) :
    BicatOver.IsOver (braidingUnitSplit x).hom (braidingOver x)
      (BicatOver.comp (ρ_ (rightUnitor x).inv) (leftUnitor x).counit) := by
  have hz := (leftUnitor x).left_triangle_hom
  simp only [leftZigzag] at hz
  simp only [BicatOver.IsOver, braidingUnitSplit, braidingOver]
  generalize braidingUnitIso x = b
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (rightUnitor x).counit.inv ▷ (braiding x unit ≫ (leftUnitor x).hom) ⊗≫
          (rightUnitor x).inv ◁ (((rightUnitor x).hom ≫ braiding x unit) ◁
              (leftUnitor x).unit.hom ▷ (leftUnitor x).hom ⊗≫
            (b.hom ▷ ((leftUnitor x).inv ≫ (leftUnitor x).hom) ≫
              𝟙 x ◁ (leftUnitor x).counit.hom)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (rightUnitor x).counit.inv ▷ (braiding x unit ≫ (leftUnitor x).hom) ⊗≫
          (rightUnitor x).inv ◁ (((rightUnitor x).hom ≫ braiding x unit) ◁
            ((leftUnitor x).unit.hom ▷ (leftUnitor x).hom ⊗≫
              (leftUnitor x).hom ◁ (leftUnitor x).counit.hom) ⊗≫ b.hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hz]; bicategory

/-- The braiding with the unit is read as the exchange with the unit and the cell by which a
factor slides past it. -/
theorem isNatural_comp_unitors (x z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := (associator x unit z).hom ≫ tensorHom (𝟙 x) (leftUnitor z).hom)
        (v := 𝟙 (tensorObj x z))
        (w := (associator unit x z).hom ≫ (leftUnitor (tensorObj x z)).hom)
        (g := 𝟙 (tensorObj x z)) (g' := 𝟙 (tensorObj x z))
        (ρ_ _ ≪≫ rightUnitorInvTensor x z ≪≫ (ρ_ _).symm)
        (leftUnitorInvCounit x z ≪≫ (λ_ _).symm))
      (BicatSquare.paste (swapHeadSquare x unit z) (swapUnitSquare x z))
      ((compTensorRight (rightUnitor x).inv (leftUnitor x).inv z).hom ≫
        tensorHom₂ (braidingUnitSplit x).inv (𝟙 (𝟙 z)))
      (λ_ (𝟙 (tensorObj x z))).hom := by
  let U := (associator unit x z).hom ≫ (leftUnitor (tensorObj x z)).hom
  let LU := leftUnit x z
  let m := middleUnitOver x z
  have h₀ := (isOver_braidingUnitSplit x).inv_cells.tensorRight z
  have h₁ := BicatOver.isOver_compTensorRight z (ρ_ (rightUnitor x).inv) (leftUnitor x).counit
  have e : BicatOver.comp (BicatOver.tensorRight (ρ_ (rightUnitor x).inv) z)
        (BicatOver.tensorRight (leftUnitor x).counit z) =
      BicatOver.comp (ρ_ (tensorHom (rightUnitor x).inv (𝟙 z)))
        ((WeakInverse.ofEquivalence (leftUnitor x)).tensorRight z).counit := by
    rw [show ((WeakInverse.ofEquivalence (leftUnitor x)).tensorRight z).counit =
        cancelTensorRight (leftUnitor x).counit z from rfl, ← tensorRight_trans_tensorId,
      tensorRight_eq (ρ_ (rightUnitor x).inv)]
    ext
    have hr := compTensorRight_comp_id (rightUnitor x).inv z
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← hr, whiskerLeft_hom_inv_assoc]
    simp only [compTensorRight, Iso.trans_hom, Category.assoc]
    rfl
  have h := ((h₁.trans h₀).trans_iso (rightUnitorInvTensor x z)).conj (Iso.refl _)
    (leftUnit x z)
  rw [e] at h
  have hz := isZigzag_equivalence (associator x unit z)
  simp only [IsZigzag, Iso.symm_hom] at hz
  simp only [BicatSquare.IsNatural, swapUnitSquare, swapHeadLeftUnitor_eq_swapUnitOver]
  rw [← cancel_mono (ρ_ ((associator x unit z).hom ≫ tensorHom (𝟙 x) (leftUnitor z).hom)).hom]
  simp only [BicatOver.IsOver] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    simp only [swapUnitOver, middleUnitOver, leftUnitOver, swapHeadSquare]
    generalize BicatOver.tensorRight (braidingOver x) z = bo
    generalize rightUnitorInvTensor x z = r
    generalize leftUnit x z = L
    dsimp [whiskerLeftIso, whiskerRightIso, BicatOver.inv, BicatOver.comp, BicatOver.conj]
    have hz' : (associator x unit z).hom ◁ (associator x unit z).counit.hom ≫ (ρ_ _).hom =
        (α_ _ _ _).inv ≫ (associator x unit z).unit.inv ▷ (associator x unit z).hom ≫
          (λ_ _).hom := by
      rw [hz, Iso.inv_hom_id_assoc]
    calc
      _ = 𝟙 _ ⊗≫ ((associator x unit z).unit.hom ▷ _ ≫
            ((associator x unit z).hom ≫ (associator x unit z).inv) ◁
              (tensorHom (braiding x unit) (𝟙 z) ◁ L.inv ≫ bo.hom ≫ r.hom)) ⊗≫
            ((associator x unit z).hom ◁ (associator x unit z).counit.hom ≫ (ρ_ _).hom) ▷
              tensorHom (𝟙 x) (leftUnitor z).hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ tensorHom (braiding x unit) (𝟙 z) ◁ L.inv ⊗≫ bo.hom ⊗≫ r.hom ⊗≫
            ((associator x unit z).unit.hom ≫ (associator x unit z).unit.inv) ▷
              ((associator x unit z).hom ≫ tensorHom (𝟙 x) (leftUnitor z).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, hz']; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  · simp only [leftUnitorInvCounit]
    generalize ((WeakInverse.ofEquivalence (leftUnitor x)).tensorRight z).counit = κ
    generalize rightUnitorInvTensor x z = r
    generalize leftUnit x z = L
    dsimp [whiskerLeftIso, whiskerRightIso, BicatOver.comp, BicatOver.conj]
    bicategory

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad.PathReading

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- The braiding of a letter with two letters reads as the exchange with their product and the
cell which splits it. -/
theorem isCompatible_braidReading_pair (x a b : O) (l : List O) :
    BicatSquare.IsCompatible
      ((braidReading (G := G) (layerHom := layerHom) (.of x)
        (.tensor (.of a) (.of b))).square l)
      (BicatSquare.changeSides (Iso.refl _) (whiskerLeftIso _ (ρ_ _).symm)
        (BicatSquare.paste (swapHeadSquare (obj x) (tensorObj (obj a) (obj b)) (nest obj l))
          (pairInsertSquare (obj x) (obj a) (obj b) (nest obj l)).symm))
      (chartReadingIso (obj x) (obj a) (obj b) (nest obj l))
      (whiskerLeftIso _ (whiskerRightIso (tensorId (tensorObj (obj a) (obj b)) _) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso (obj a) (obj b) (nest obj (x :: l)))) := by
  have hI := isCompatible_inverseSquare (.ofEquivalence (associator (obj a) (obj b) (obj x)))
    (isCompatible_assoc (G := G) (layerHom := layerHom) a b x l)
  have h := (((isCompatible_swapHead (G := G) (layerHom := layerHom) x a b l).comp
    (((isCompatible_swapTail a x b l).comp hI).changeSides (compTensorRight _ _ _)
      (Layers.evalAppend obj layerHom (Layers.single (.cons a (.swap x b l)))
        (.nil _)).symm)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend obj layerHom (Layers.single (.swap x a (b :: l)))
      (Layers.single (.cons a (.swap x b l)))).symm).changeSides
    (tensorIso (braidingSplitForward (obj x) (obj a) (obj b)) (Iso.refl _)).symm (Iso.refl _)
  refine (congrArg (fun t => BicatSquare.IsCompatible _ t _ _) ?_).mp h
  refine BicatSquare.changeSides_comp₃_eq
    (isNatural_chartTripleTwoExchanges_comp (obj x) (obj a) (obj b) (nest obj l)) ?_ ?_
  · have k := compTensorRight_assoc (swapHead (obj x) (obj a) (obj b))
      (tensorHom (𝟙 (obj a)) (SymmetricMonoidalBicategoryData.braiding (obj x) (obj b)))
      (SymmetricMonoidalBicategoryData.associator (obj a) (obj b) (obj x)).inv (nest obj l)
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    erw [← reassoc_of% k]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    erw [← HomFunctor.tensorHom₂_comp]
    simp [braidingSplitForward]
  · dsimp [Layers.evalAppend, Layers.eval, Layers.single, whiskerLeftIso, whiskerRightIso]
    bicategory

/-- The braiding of a letter with the unit reads as the exchange with the unit and the cell by
which a factor slides past it. -/
theorem isCompatible_braidReading_unit (x : O) (l : List O) :
    BicatSquare.IsCompatible
      ((braidReading (G := G) (layerHom := layerHom) (.of x) .unit).square l)
      (BicatSquare.paste (swapHeadSquare (obj x) unit (nest obj l))
        (swapUnitSquare (obj x) (nest obj l)))
      (readingAfterIso (obj x) unit (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l)).hom)
      (readingBesideIso unit (obj x) (nest obj l)
        (SymmetricMonoidalBicategoryData.leftUnitor (nest obj (x :: l))).hom) := by
  have h := (((isCompatible_rightUnitorInv (G := G) (layerHom := layerHom) x l).comp
    (isCompatible_leftUnitorInv (G := G) (layerHom := layerHom) x l)).changeSides
      (compTensorRight _ _ _) (Layers.evalAppend obj layerHom (.nil _) (.nil _)).symm).changeSides
    (tensorIso (braidingUnitSplit (obj x)) (Iso.refl _)).symm (Iso.refl _)
  refine (congrArg (fun t => BicatSquare.IsCompatible _ t _ _) ?_).mp h
  rw [sndStep₅_eq, sndStep₁_eq]
  refine ((BicatSquare.changeSides_changeSides _ _ _ _ _).trans ?_).trans
    (BicatSquare.eq_changeSides
      (p := compTensorRight _ _ (nest obj l) ≪≫
        (tensorIso (braidingUnitSplit (obj x)) (Iso.refl _)).symm)
      (isNatural_comp_unitors (obj x) (nest obj l))).symm
  refine congrArg (fun E => BicatSquare.changeSides _ E _) (Iso.ext ?_)
  change (λ_ (𝟙 _)).hom ≫ 𝟙 _ = _
  rw [Category.comp_id, unitors_equal]

end SymmetricMonoidalComputad.PathReading

end Canon
