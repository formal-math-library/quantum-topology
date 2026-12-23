import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ChartHeadUnit
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairPush

/-!
# Two exchanges with the unit, pushed to the right end

The exchange with the unit, followed by a braiding, is one braiding at the left unitor. So the
exchanges of a factor with a further factor and with the unit, in either order, are pushed to the
right end.

## Main definitions

* `unitFirst`, `unitSecond`: the unit exchanged with a factor behind or in front of a further one.

## Main results

* `isCompatible_swapUnitSquare_hex`: the exchange with the unit pushed to the right end.
* `isCompatible_unitFirst_hex`, `isCompatible_unitSecond_hex`: both exchanges pushed to it.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatOver

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The associator with a unit in front, as a square at the left unitors. -/
abbrev leftUnitSquare (z x : M) :
    BicatSquare (associator unit z x).hom (𝟙 (tensorObj z x))
      (tensorHom (leftUnitor z).hom (𝟙 x)) (leftUnitor (tensorObj z x)).hom :=
  ρ_ _ ≪≫ leftUnit z x

/-- The exchange with the unit followed by a braiding lies over the two other factors. -/
theorem isOver_hexagonExchange_unit (x z : M) :
    IsOver (hexagonExchange x unit z).hom
      (comp (postComp (swapUnitOver x z) (braiding x z)) (leftUnitorNat (braiding x z)))
      (comp (braidingNat (𝟙 x) (leftUnitor z).hom).symm (leftUnitOver z x)) := by
  let N := (braidingNat (𝟙 x) (leftUnitor z).hom).symm
  have h := isOver_hexagonatorForward_unit x z
  have hI := postComp_inv (WeakInverse.ofEquivalence (associator x unit z)) (middleUnitOver x z)
    (braiding x z)
  simp only [swapUnitOver, postComp_comp]
  rw [hI]
  let i := WeakInverse.ofEquivalence (associator x unit z)
  let I := BicatOver.inv i (postComp (middleUnitOver x z) (braiding x z))
  let B' := postComp (BicatOver.tensorRight (braidingOver x) z) (braiding x z)
  let L' := postComp (leftUnitOver x z) (braiding x z)
  have S₁ := isOver_associator I (comp B' L') (leftUnitorNat (braiding x z))
  have S₂ := ((isOver_associator B' L' (leftUnitorNat (braiding x z))).trans
    h.inv_cells).whiskerLeft I
  have S₃ := (isOver_associator I (postComp (middleUnitOver x z) (braiding x z))
    (comp N (leftUnitOver z x))).inv_cells.trans
      (((isOver_counit i (postComp (middleUnitOver x z) (braiding x z))).whiskerRight
        (comp N (leftUnitOver z x))).trans (isOver_leftUnitor _))
  convert S₁.trans (S₂.trans S₃) using 1
  simp [hexagonExchange, i]

/-- The exchange with the unit, followed by a braiding, is one braiding at the left unitor. -/
theorem isCompatible_swapUnitSquare_hex (x z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (Iso.symm (swapUnitSquare x z) :
          BicatSquare (swapHead x unit z) (𝟙 (tensorObj x z))
            (tensorHom (𝟙 x) (leftUnitor z).hom) (leftUnitor (tensorObj x z)).hom)
        (Iso.symm (leftUnitorNat (braiding x z)) :
          BicatSquare (tensorHom (𝟙 unit) (braiding x z)) (braiding x z) _ _))
      (BicatSquare.paste (braidingNat (𝟙 x) (leftUnitor z).hom) (leftUnitSquare z x))
      (hexagonExchange x unit z) (λ_ _ ≪≫ (ρ_ _).symm) := by
  have h := isOver_hexagonExchange_unit x z
  rw [← swapHeadLeftUnitor_eq_swapUnitOver] at h
  simp only [leftUnitOver] at h
  simp only [BicatSquare.IsCompatible, swapUnitSquare, leftUnitSquare]
  generalize swapHeadLeftUnitor x z = m at h ⊢
  generalize leftUnitorNat (braiding x z) = n at h ⊢
  generalize braidingNat (𝟙 x) (leftUnitor z).hom = N at h ⊢
  generalize leftUnit z x = L at h ⊢
  generalize hexagonExchange x unit z = H at h ⊢
  simp only [IsOver, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom] at h
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ N.hom ⊗≫ braiding x (tensorObj unit z) ◁ L.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m.inv ≫ m.hom) ▷ braiding x z ⊗≫ N.hom ⊗≫
          braiding x (tensorObj unit z) ◁ L.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ m.inv ▷ braiding x z ⊗≫ swapHead x unit z ◁ (n.inv ≫ n.hom) ⊗≫
          m.hom ▷ braiding x z ⊗≫ N.hom ⊗≫
            braiding x (tensorObj unit z) ◁ L.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id n]; bicategory
    _ = 𝟙 _ ⊗≫ m.inv ▷ braiding x z ⊗≫ swapHead x unit z ◁ n.inv ⊗≫
          ((α_ (swapHead x unit z) (tensorHom (𝟙 unit) (braiding x z))
              (leftUnitor (tensorObj z x)).hom).hom ≫ swapHead x unit z ◁ n.hom ≫
            (α_ (swapHead x unit z) (leftUnitor (tensorObj x z)).hom (braiding x z)).inv ≫
              m.hom ▷ braiding x z) ⊗≫
          N.hom ⊗≫ braiding x (tensorObj unit z) ◁ L.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ m.inv ▷ braiding x z ⊗≫ swapHead x unit z ◁ n.inv ⊗≫
          H.hom ▷ (leftUnitor (tensorObj z x)).hom ⊗≫ braiding x (tensorObj unit z) ◁ L.inv ⊗≫
            (N.inv ≫ N.hom) ⊗≫ braiding x (tensorObj unit z) ◁ L.hom ⊗≫ 𝟙 _ := by
      rw [← h]; bicategory
    _ = 𝟙 _ ⊗≫ m.inv ▷ braiding x z ⊗≫ swapHead x unit z ◁ n.inv ⊗≫
          H.hom ▷ (leftUnitor (tensorObj z x)).hom ⊗≫
            braiding x (tensorObj unit z) ◁ (L.inv ≫ L.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The exchange with the unit behind an exchange with a further factor. -/
abbrev unitFirst (x y z : M) :
    BicatSquare (swapHead x y (tensorObj unit z) ≫ tensorHom (𝟙 y) (swapHead x unit z))
      (swapHead x y z) (tensorHom (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).hom))
      (tensorHom (𝟙 y) (leftUnitor (tensorObj x z)).hom) :=
  BicatSquare.changeEnds (Iso.refl _) (whiskerLeftIso _ (tensorId y (tensorObj x z)) ≪≫ ρ_ _)
    (BicatSquare.paste (swapHeadNat (𝟙 x) (𝟙 y) (leftUnitor z).hom)
      (BicatSquare.tensor (BicatSquare.id (𝟙 y))
        (Iso.symm (swapUnitSquare x z) :
          BicatSquare (swapHead x unit z) (𝟙 (tensorObj x z))
            (tensorHom (𝟙 x) (leftUnitor z).hom) (leftUnitor (tensorObj x z)).hom)))

/-- The exchange with the unit followed by an exchange with a further factor. -/
abbrev unitSecond (x y z : M) :
    BicatSquare (swapPair x unit y z) (swapHead x y z)
      (tensorHom (𝟙 x) (leftUnitor (tensorObj y z)).hom)
      (leftUnitor (tensorObj y (tensorObj x z))).hom :=
  BicatSquare.changeEnds (Iso.refl _) (λ_ _)
    (BicatSquare.paste
      (Iso.symm (swapUnitSquare x (tensorObj y z)) :
        BicatSquare (swapHead x unit (tensorObj y z)) (𝟙 (tensorObj x (tensorObj y z)))
          (tensorHom (𝟙 x) (leftUnitor (tensorObj y z)).hom)
          (leftUnitor (tensorObj x (tensorObj y z))).hom)
      (Iso.symm (leftUnitorNat (swapHead x y z)) :
        BicatSquare (tensorHom (𝟙 unit) (swapHead x y z)) (swapHead x y z) _ _))

/-- The left unitor squares paste along a 2-cell between composites. -/
theorem isCompatible_leftUnitorNat_paste {p q q' r : M} {f : p ⟶ q} {g : q ⟶ r} {f' : p ⟶ q'}
    {g' : q' ⟶ r} (e : f ≫ g ≅ f' ≫ g') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 unit) f) (v := f) (leftUnitorNat f).symm
        (leftUnitorNat g).symm)
      (BicatSquare.paste (u := tensorHom (𝟙 unit) f') (v := f') (leftUnitorNat f').symm
        (leftUnitorNat g').symm)
      (compTensorLeft unit f g ≪≫ tensorIso (Iso.refl _) e ≪≫ (compTensorLeft unit f' g').symm)
      e := by
  have h₁ := BicatSquare.isNatural_changeSides
    (BicatSquare.comp (leftUnitorNat f) (leftUnitorNat g)) (compTensorLeft unit f g) (Iso.refl _)
  have h₃ := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (leftUnitorNat f') (leftUnitorNat g')) (compTensorLeft unit f' g')
    (Iso.refl _)).inv_cells
  rw [← isTransformation.leftUnitorNat_comp'] at h₁ h₃
  have h := (h₁.trans (isTransformation.leftUnitorNat_natural e.hom)).trans h₃
  have k := BicatSquare.IsNatural.isCompatible_symm
    (p := compTensorLeft unit f g ≪≫ tensorIso (Iso.refl _) e ≪≫ (compTensorLeft unit f' g').symm)
    (q := e) (by convert h using 1 <;> simp)
  rw [BicatSquare.comp_symm, BicatSquare.comp_symm] at k
  exact k

/-- The comparison of composites behind a factor, at a pair of unitors. -/
theorem compTensorLeft_unitors (y : M) {p q : M} (f : p ⟶ q) :
    compTensorLeft y (𝟙 p) f ≪≫ tensorIso (Iso.refl (𝟙 y)) (λ_ f ≪≫ (ρ_ f).symm) ≪≫
        (compTensorLeft y f (𝟙 q)).symm =
      whiskerRightIso (tensorId y p) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm ≪≫
        whiskerLeftIso _ (tensorId y q).symm := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring y
  have hl := F.map₂_left_unitor f
  have hr := F.map₂_right_unitor f
  simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  change (F.mapComp _ _).inv ≫ F.map₂ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (F.mapComp _ _).hom = _
  rw [F.map₂_comp, hl, BicatSquare.map₂_rightUnitor_inv]
  simp
  rw [leftTensoring_mapId, leftTensoring_mapId]
  rfl

/-- The unit exchanged behind a further factor, pushed to the right end. -/
theorem isCompatible_unitFirst_hex (x y z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (unitFirst x y z)
        (BicatSquare.tensor (BicatSquare.id (𝟙 y))
          (Iso.symm (leftUnitorNat (braiding x z)) :
            BicatSquare (tensorHom (𝟙 unit) (braiding x z)) (braiding x z) _ _)))
      (BicatSquare.paste (braidingNat (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).hom))
        (Iso.symm (chartUnitSecondOver y z x) :
          BicatSquare (chartTriple y unit z x) (associator y z x).hom _ _))
      (twiceExchangeHex x y unit z) (hexagonExchange x y z) := by
  rw [twiceExchangeHex_eq]
  have k := isCompatible_stack x y (isCompatible_swapUnitSquare_hex x z)
  let κ : (associator y z x).hom ≫ tensorHom (𝟙 y) (𝟙 (tensorObj z x)) ≅
      (associator y z x).hom := whiskerLeftIso _ (tensorId y (tensorObj z x)) ≪≫ ρ_ _
  have hC : BicatSquare.IsCompatible
      (BicatSquare.paste (u := (associator y (tensorObj unit z) x).hom)
        (v := (associator y z x).hom) (associatorNatSecond y (leftUnitor z).hom x)
        (BicatSquare.tensor (BicatSquare.id (𝟙 y)) (leftUnitSquare z x)))
      (Iso.symm (chartUnitSecondOver y z x) :
          BicatSquare (chartTriple y unit z x) (associator y z x).hom _ _)
      (Iso.refl _) κ := by
    let T : BicatSquare (tensorHom (𝟙 y) (associator unit z x).hom)
        (tensorHom (𝟙 y) (𝟙 (tensorObj z x)))
        (tensorHom (𝟙 y) (tensorHom (leftUnitor z).hom (𝟙 x)))
        (tensorHom (𝟙 y) (leftUnitor (tensorObj z x)).hom) :=
      BicatSquare.tensor (BicatSquare.id (𝟙 y)) (leftUnitSquare z x)
    have e : T.symm ≪≫ whiskerLeftIso _ (tensorId y (tensorObj z x)) ≪≫ ρ_ _ =
        BicatOver.tensorLeft y (leftUnitOver z x) := by
      rw [BicatOver.tensorLeft_eq, show T.symm = BicatSquare.tensor (BicatSquare.id (𝟙 y))
        (leftUnitSquare z x).symm from tensor_id_left_symm y (leftUnitSquare z x)]
      ext
      have k := tensor_id_rightUnitor y (T := (associator unit z x).hom)
        (leftUnitSquare z x).symm
      refine Eq.trans k ?_
      simp
    simp only [BicatSquare.IsCompatible, chartUnitSecondOver, κ, ← e]
    generalize associatorNatSecond y (leftUnitor z).hom x = S
    generalize tensorId y (tensorObj z x) = I
    change _ = (BicatSquare.paste S T).hom ≫ _
    generalize T = T₀
    dsimp [whiskerLeftIso, whiskerRightIso]
    calc
      _ = 𝟙 _ ⊗≫ ((tensorHom (tensorHom (𝟙 y) (leftUnitor z).hom) (𝟙 x) ≫
              (associator y z x).hom) ◁ I.hom ≫ S.hom ▷ 𝟙 _) ⊗≫
            ((associator y (tensorObj unit z) x).hom ≫
              tensorHom (𝟙 y) (tensorHom (leftUnitor z).hom (𝟙 x))) ◁ I.inv ⊗≫
            (associator y (tensorObj unit z) x).hom ◁ T₀.hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ S.hom ▷ tensorHom (𝟙 y) (𝟙 (tensorObj z x)) ⊗≫
            ((associator y (tensorObj unit z) x).hom ≫
              tensorHom (𝟙 y) (tensorHom (leftUnitor z).hom (𝟙 x))) ◁ (I.hom ≫ I.inv) ⊗≫
            (associator y (tensorObj unit z) x).hom ◁ T₀.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have h := ((BicatSquare.isCompatible_changeEnds (Iso.refl _)
      (whiskerLeftIso _ (tensorId y (tensorObj x z)) ≪≫ ρ_ _) _).symm.pasteRight _).trans
    (k.trans (hC.pasteLeft _))
  convert h using 1
  · ext; simp
  · rw [stackToEnd, compTensorLeft_unitors]
    dsimp only [κ]
    generalize hexagonExchange x y z = H
    generalize tensorId y (tensorObj x z) = I
    generalize tensorId y (tensorObj z x) = J
    ext
    dsimp [whiskerLeftIso, whiskerRightIso]
    calc
      _ = 𝟙 _ ⊗≫ swapHead x y z ◁ (I.inv ≫ I.hom) ▷ tensorHom (𝟙 y) (braiding x z) ⊗≫
            H.hom ⊗≫ (braiding x (tensorObj y z) ≫ (associator y z x).hom) ◁
              (J.inv ≫ J.hom) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ swapHead x y z ◁ I.inv ▷ tensorHom (𝟙 y) (braiding x z) ⊗≫
            swapHead x y z ◁ I.hom ▷ tensorHom (𝟙 y) (braiding x z) ⊗≫
            (H.hom ▷ 𝟙 _ ≫ (braiding x (tensorObj y z) ≫ (associator y z x).hom) ◁ J.inv) ⊗≫
            (braiding x (tensorObj y z) ≫ (associator y z x).hom) ◁ J.hom ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory

/-- The unit exchanged in front of a further factor, pushed to the right end. -/
theorem isCompatible_unitSecond_hex (x y z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (unitSecond x y z)
        (Iso.symm (leftUnitorNat (tensorHom (𝟙 y) (braiding x z))) :
          BicatSquare (tensorHom (𝟙 unit) (tensorHom (𝟙 y) (braiding x z)))
            (tensorHom (𝟙 y) (braiding x z)) _ _))
      (BicatSquare.paste (braidingNat (𝟙 x) (leftUnitor (tensorObj y z)).hom)
        (Iso.symm (chartUnitFirstOver y z x) :
          BicatSquare (chartTriple unit y z x) (associator y z x).hom _ _))
      (twiceExchangeHex x unit y z) (hexagonExchange x y z) := by
  have k := isCompatible_lower (isCompatible_leftUnitorNat_paste (hexagonExchange x y z))
    (isCompatible_swapUnitSquare_hex x (tensorObj y z))
  have hC : BicatSquare.IsCompatible
      (BicatSquare.paste (leftUnitSquare (tensorObj y z) x)
        (Iso.symm (leftUnitorNat (associator y z x).hom) :
          BicatSquare (tensorHom (𝟙 unit) (associator y z x).hom) (associator y z x).hom _ _))
      (Iso.symm (chartUnitFirstOver y z x) :
        BicatSquare (chartTriple unit y z x) (associator y z x).hom _ _)
      (Iso.refl _) (λ_ _) := by
    simp only [BicatSquare.IsCompatible, chartUnitFirstOver, leftUnitOver, leftUnitSquare]
    generalize leftUnit (tensorObj y z) x = L
    generalize leftUnitorNat (associator y z x).hom = n
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  have h := ((BicatSquare.isCompatible_changeEnds (Iso.refl _) (λ_ _) _).symm.pasteRight _).trans
    (k.trans (hC.pasteLeft _))
  convert h using 1
  · simp only [twiceExchangeHex, lowerToEnd]
    generalize compTensorLeft (unit : M) (swapHead x y z) (tensorHom (𝟙 y) (braiding x z)) ≪≫ _ = L
    generalize hexagonExchange x unit (tensorObj y z) = H
    ext
    dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
    bicategory
  · generalize hexagonExchange x y z = H
    ext
    dsimp [lowerToEnd, whiskerLeftIso, whiskerRightIso]
    bicategory

end Canon.SymmetricMonoidalBicategoryData
