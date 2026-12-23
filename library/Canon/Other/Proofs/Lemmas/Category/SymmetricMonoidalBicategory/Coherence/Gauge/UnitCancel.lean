import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.TwoPairs
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SwapUnitOver

/-!
# A removed unit passes a product as it passes both factors

An inserted unit followed by a removed one is nothing, so the splitting of a passage of an
inserted unit past a product follows from that for a removed unit.

## Main definitions

* `unitRemoveSquare`, `unitRemovePull`: a removed unit passes a factor, and two factors.
* `UnitRemovalSplits`: a removed unit passes a product as it passes both factors.

## Main results

* `unitPassSplits_of_removal`: then so does an inserted unit.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A removed unit passes a factor. -/
abbrev unitRemoveSquare (x z : M) :
    BicatSquare (swapHead x unit z) (𝟙 (tensorObj x z)) (tensorHom (𝟙 x) (leftUnitor z).hom)
      (leftUnitor (tensorObj x z)).hom :=
  (swapUnitSquare x z).symm

/-- A removed unit passes both factors, with an identity as its last side. -/
abbrev unitRemovePull (a b z : M) :
    BicatSquare (pullPair unit a b z) (𝟙 (tensorObj a (tensorObj b z)))
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).hom))
      (leftUnitor (tensorObj a (tensorObj b z))).hom :=
  BicatSquare.changeEnds (Iso.refl _) (idTensorComp a (tensorObj b z))
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (unitRemoveSquare b z))
      (unitRemoveSquare a (tensorObj b z)))

/-- A removed unit passes the product of a pair as it passes both letters. -/
def UnitRemovalSplits (a b z : M) : Prop :=
  BicatSquare.IsNatural (BicatSquare.comp (blockPull unit a b z) (unitRemovePull a b z))
    (BicatSquare.comp (unitRemoveSquare (tensorObj a b) z) (BicatSquare.id (associator a b z).hom))
    (associatorNatThird a b (leftUnitor z).hom).inv
    (leftUnitorNat (associator a b z).hom).hom

/-- An inserted unit followed by a removed one is nothing. -/
theorem isNatural_unitInsert_remove (x z : M) :
    BicatSquare.IsNatural (BicatSquare.comp (unitInsertSquare x z) (unitRemoveSquare x z))
      (BicatSquare.idSides (𝟙 (tensorObj x z)))
      (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).counit.hom
      (leftUnitor (tensorObj x z)).counit.hom := by
  have h := isOver_leftUnitorInvSwapHead x z
  rw [← swapHeadLeftUnitor_eq_swapUnitOver] at h
  generalize hi : WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z)) = i at h ⊢
  simp only [BicatOver.IsOver, Iso.trans_hom, whiskerLeftIso_hom] at h
  simp only [BicatSquare.IsNatural, unitInsertSquare, unitRemoveSquare, swapUnitSquare]
  generalize leftUnitorInvSwapHead x z = μ at h ⊢
  generalize (leftUnitor (tensorObj x z)).counit = ε at h ⊢
  generalize swapHeadLeftUnitor x z = m at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 x) (leftUnitor z).inv ◁ m.inv ⊗≫
          (μ.hom ▷ (leftUnitor (tensorObj x z)).hom ≫ ε.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 x) (leftUnitor z).inv ◁ (m.inv ≫ m.hom) ⊗≫ i.counit.hom ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An inserted unit passing two factors followed by a removed one passing them is nothing. -/
theorem isNatural_unitPull_remove (a b z : M) :
    BicatSquare.IsNatural (BicatSquare.comp (unitPullSquare a b z) (unitRemovePull a b z))
      (BicatSquare.idSides (𝟙 (tensorObj a (tensorObj b z))))
      (WeakInverse.tensorLeft a
        (WeakInverse.tensorLeft b (.ofEquivalence (leftUnitor z)))).counit.hom
      (leftUnitor (tensorObj a (tensorObj b z))).counit.hom := by
  let A := unitInsertSquare b z
  let A' := unitRemoveSquare b z
  have n₁ := BicatSquare.isNatural_changeSides
    (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 a)) A)
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) A'))
    (tensorComp (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).inv) (𝟙 a)
      (tensorHom (𝟙 b) (leftUnitor z).hom))
    (tensorComp (𝟙 a) (leftUnitor (tensorObj b z)).inv (𝟙 a) (leftUnitor (tensorObj b z)).hom)
  rw [← BicatSquare.tensor_comp, BicatSquare.id_comp] at n₁
  have n₂ := (BicatSquare.isNatural_id (λ_ (𝟙 a)).hom).tensor (isNatural_unitInsert_remove b z)
  rw [BicatSquare.id_id a, BicatSquare.tensor_idSides] at n₂
  have n₃ := (BicatSquare.isNatural_changeSides
    (BicatSquare.idSides (tensorHom (𝟙 a) (𝟙 (tensorObj b z))))
    (tensorId a (tensorObj b z)).symm (tensorId a (tensorObj b z)).symm).inv_cells
  have n : BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 a)) A)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) A'))
      (BicatSquare.idSides (tensorHom (𝟙 a) (𝟙 (tensorObj b z))))
      (WeakInverse.tensorLeft a
        (WeakInverse.tensorLeft b (.ofEquivalence (leftUnitor z)))).counit.hom
      (WeakInverse.tensorLeft a (.ofEquivalence (leftUnitor (tensorObj b z)))).counit.hom := by
    convert n₁.trans (n₂.trans n₃) using 1 <;>
    · simp
      try erw [← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _)]
      try simp
  have h := n.paste (isNatural_unitInsert_remove a (tensorObj b z))
  rw [BicatSquare.comp_paste, BicatSquare.paste_idSides] at h
  have e₁ : BicatSquare.IsCompatible (unitPass a b z) (unitPullSquare a b z)
      (idTensorComp a (tensorObj b z)) (Iso.refl _) := by
    simp [BicatSquare.IsCompatible]
  exact BicatSquare.IsNatural.congr (e₁.comp (BicatSquare.isCompatible_changeEnds _ _ _))
    (BicatSquare.isCompatible_idSides _) h

/-- The associator square at an inverse and at its 1-morphism cancel. -/
theorem isNatural_associatorNatThird_cancel (a b : M) {p q : M} {h : p ⟶ q} {h' : q ⟶ p}
    (i : WeakInverse h h') :
    BicatSquare.IsNatural
      (BicatSquare.comp (associatorNatThird a b h') (associatorNatThird a b h))
      (BicatSquare.idSides (associator a b q).hom)
      (WeakInverse.tensorLeft (tensorObj a b) i).counit.hom
      (WeakInverse.tensorLeft a (WeakInverse.tensorLeft b i)).counit.hom := by
  have t := fun {c c' : M} (k : c ⟶ c') => BicatSquare.isNatural_changeSides
    (associatorNat (𝟙 a) (𝟙 b) k) (tensorIso (tensorId a b) (Iso.refl k)) (Iso.refl _)
  have h₁ := ((t h').inv_cells.comp (t h).inv_cells).trans (BicatSquare.isNatural_changeSides
    ((associatorNat (𝟙 a) (𝟙 b) h').comp (associatorNat (𝟙 a) (𝟙 b) h))
    (tensorComp (tensorHom (𝟙 a) (𝟙 b)) h' (tensorHom (𝟙 a) (𝟙 b)) h ≪≫
      tensorIso (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b)) (Iso.refl _))
    (tensorComp (𝟙 a) (tensorHom (𝟙 b) h') (𝟙 a) (tensorHom (𝟙 b) h) ≪≫
      tensorIso (Iso.refl _) (tensorComp (𝟙 b) h' (𝟙 b) h)))
  rw [← isTransformation.associatorNat_comp'] at h₁
  have h₂ : BicatSquare.IsNatural (associatorNat (𝟙 a ≫ 𝟙 a) (𝟙 b ≫ 𝟙 b) (h' ≫ h)) _ _ _ :=
    isTransformation.associatorNat_natural (λ_ (𝟙 a)).hom (λ_ (𝟙 b)).hom i.counit.hom
  have h₃ : BicatSquare.IsNatural (associatorNat (𝟙 a) (𝟙 b) (𝟙 q))
      (BicatSquare.idSides (associator a b q).hom)
      (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) q).hom
      (tensorIso (Iso.refl _) (tensorId b q) ≪≫ tensorId a (tensorObj b q)).hom := by
    have e := congrArg Iso.hom (isTransformation.associatorNat_id (B := M) a b q)
    simp only [BicatSquare.IsNatural]
    simpa using e.symm
  convert (h₁.trans h₂).trans h₃ using 1
  · congr 1 <;> (ext; simp)
  · simp
    have hn := HomFunctor.tensorComp_natural (tensorId a b).inv (𝟙 h') (tensorId a b).inv (𝟙 h)
    erw [reassoc_of% hn]
    have hρ : tensorHom₂ (ρ_ (𝟙 a)).hom (ρ_ (𝟙 b)).hom =
        (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b)).inv ≫
          tensorHom (𝟙 a) (𝟙 b) ◁ (tensorId a b).hom ≫ (ρ_ _).hom :=
      tensor.map₂_right_unitor (𝟙 a ×ₘ 𝟙 b : (a, b) ⟶ (a, b))
    repeat erw [← tensor.map₂_comp_assoc]
    congr 2
    erw [hρ]
    congr 1
    apply Prod.ext <;> simp
  · simp
    repeat erw [← tensor.map₂_comp_assoc]
    simp

/-- If a removed unit passes a product as it passes both factors, so does an inserted one. -/
theorem unitPassSplits_of_removal {a b z : M} (hR : UnitRemovalSplits a b z) :
    UnitPassSplits a b z := by
  let α := associator a b z
  let X := unitInsertSquare (tensorObj a b) z
  let U := unitPullSquare a b z
  let U' := unitRemovePull a b z
  let εL := (WeakInverse.tensorLeft (tensorObj a b) (.ofEquivalence (leftUnitor z))).counit
  let εR := (WeakInverse.tensorLeft a
    (WeakInverse.tensorLeft b (.ofEquivalence (leftUnitor z)))).counit
  have hL := (BicatSquare.isNatural_comp_assoc X (blockPull unit a b z) U').trans
    ((((BicatSquare.isNatural_refl X).comp hR).trans
      (BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
        (BicatSquare.isNatural_comp_assoc X (unitRemoveSquare (tensorObj a b) z)
          (BicatSquare.id α.hom)))).trans
      (((isNatural_unitInsert_remove (tensorObj a b) z).comp
        (BicatSquare.isNatural_refl (BicatSquare.id α.hom))).trans
          (BicatSquare.isNatural_idSides_comp _)))
  let PR := α_ α.hom _ _ ≪≫ whiskerLeftIso α.hom εR ≪≫ ρ_ α.hom
  let QR := α_ α.hom _ _ ≪≫
    whiskerLeftIso α.hom (leftUnitor (tensorObj a (tensorObj b z))).counit ≪≫ ρ_ α.hom
  have hR' : BicatSquare.IsNatural (BicatSquare.comp (BicatSquare.comp (BicatSquare.id α.hom) U) U')
      (BicatSquare.id α.hom) PR.hom QR.hom := by
    convert (BicatSquare.isNatural_comp_assoc (BicatSquare.id α.hom) U U').trans
      (((BicatSquare.isNatural_refl (BicatSquare.id α.hom)).comp
        (isNatural_unitPull_remove a b z)).trans (BicatSquare.isNatural_comp_idSides _)) using 1
    all_goals simp [PR, QR, εR]
  refine BicatSquare.IsNatural.of_comp_right (t := U')
    (leftUnitor (tensorObj a (tensorObj b z))).unit.symm ?_
  convert hL.trans hR'.inv_cells using 1
  · have k := isNatural_associatorNatThird_cancel a b (.ofEquivalence (leftUnitor z))
    generalize associatorNatThird a b (leftUnitor z).inv = N₁ at k ⊢
    generalize associatorNatThird a b (leftUnitor z).hom = N₂ at k ⊢
    change _ ▷ _ ≫ _ = _ ≫ _ ◁ εR.hom at k
    generalize (WeakInverse.tensorLeft (tensorObj a b) (.ofEquivalence (leftUnitor z))).counit = e
      at k ⊢
    dsimp only [PR]
    generalize εR = e' at k ⊢
    dsimp [α, whiskerLeftIso, whiskerRightIso] at k ⊢
    symm
    calc
      _ = 𝟙 _ ⊗≫ tensorHom (𝟙 (tensorObj a b)) (leftUnitor z).inv ◁ N₂.inv ⊗≫
            (e.hom ▷ (associator a b z).hom ≫ (λ_ _).hom ≫ (ρ_ _).inv) ⊗≫
            (associator a b z).hom ◁ e'.inv ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ tensorHom (𝟙 (tensorObj a b)) (leftUnitor z).inv ◁ (N₂.inv ≫ N₂.hom) ⊗≫
            N₁.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).hom) ⊗≫
            (associator a b z).hom ◁ (e'.hom ≫ e'.inv) ⊗≫ 𝟙 _ := by rw [k]; bicategory
      _ = _ := by rw [Iso.inv_hom_id, Iso.hom_inv_id]; bicategory
  · have z₁ := (leftUnitor (tensorObj a (tensorObj b z))).left_triangle_hom
    simp only [leftZigzag] at z₁
    simp only [QR]
    generalize leftUnitorNat (associator a b z).hom = n
    generalize leftUnitor (tensorObj a (tensorObj b z)) = L' at n z₁ ⊢
    dsimp [α, whiskerLeftIso, whiskerRightIso]
    calc
      _ = 𝟙 _ ⊗≫ (leftUnitor (tensorObj (tensorObj a b) z)).inv ◁
              tensorHom (𝟙 unit) (associator a b z).hom ◁ L'.unit.hom ▷ L'.hom ⊗≫
            (leftUnitor (tensorObj (tensorObj a b) z)).inv ◁ n.hom ▷ (L'.inv ≫ L'.hom) ⊗≫
            (leftUnitor (tensorObj (tensorObj a b) z)).counit.hom ▷
              ((associator a b z).hom ≫ L'.inv ≫ L'.hom) ⊗≫
            (associator a b z).hom ◁ (L'.counit.hom ≫ L'.counit.inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (leftUnitor (tensorObj (tensorObj a b) z)).inv ◁
              tensorHom (𝟙 unit) (associator a b z).hom ◁ L'.unit.hom ▷ L'.hom ⊗≫
            (leftUnitor (tensorObj (tensorObj a b) z)).inv ◁ n.hom ▷ (L'.inv ≫ L'.hom) ⊗≫
            ((leftUnitor (tensorObj (tensorObj a b) z)).counit.hom ▷
              ((associator a b z).hom ≫ L'.inv ≫ L'.hom) ≫
              𝟙 _ ◁ (associator a b z).hom ◁ L'.counit.hom) ⊗≫
            (associator a b z).hom ◁ L'.counit.inv ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (leftUnitor (tensorObj (tensorObj a b) z)).inv ◁
              tensorHom (𝟙 unit) (associator a b z).hom ◁ L'.unit.hom ▷ L'.hom ⊗≫
            (leftUnitor (tensorObj (tensorObj a b) z)).inv ◁ (n.hom ▷ (L'.inv ≫ L'.hom) ≫
              ((leftUnitor (tensorObj (tensorObj a b) z)).hom ≫ (associator a b z).hom) ◁
                L'.counit.hom) ⊗≫
            (leftUnitor (tensorObj (tensorObj a b) z)).counit.hom ▷ (associator a b z).hom ⊗≫
            (associator a b z).hom ◁ L'.counit.inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (leftUnitor (tensorObj (tensorObj a b) z)).inv ◁
              tensorHom (𝟙 unit) (associator a b z).hom ◁
                (L'.unit.hom ▷ L'.hom ⊗≫ L'.hom ◁ L'.counit.hom) ⊗≫
            (leftUnitor (tensorObj (tensorObj a b) z)).inv ◁ n.hom ⊗≫
            (leftUnitor (tensorObj (tensorObj a b) z)).counit.hom ▷ (associator a b z).hom ⊗≫
            (associator a b z).hom ◁ L'.counit.inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [z₁]; bicategory

end Canon.SymmetricMonoidalBicategoryData
