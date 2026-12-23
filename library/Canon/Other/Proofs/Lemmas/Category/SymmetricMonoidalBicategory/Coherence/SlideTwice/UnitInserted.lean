import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.SlideLayers
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairLayer

/-!
# The layer of an inserted unit in two slides

The squares by which an inserted unit passes factors cancel those by which a removed one does. So
the unit layer of two slides past an inserted pair follows from the one for a removed pair.

## Main results

* `isCompatible_swapUnitSquare_insert`: the two squares cancel.
* `isNatural_unitInserted`: the layer of the inserted unit.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The square of a removed unit cancels that of an inserted unit. -/
theorem isCompatible_swapUnitSquare_insert (x z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapUnitSquare x z)
        (Iso.symm (unitInsertSquare x z) :
          BicatSquare (tensorHom (𝟙 x) (leftUnitor z).inv) (leftUnitor (tensorObj x z)).inv
            (𝟙 (tensorObj x z)) (swapHead x unit z)))
      (BicatSquare.id (swapHead x unit z))
      (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).unit.symm
      (leftUnitor (tensorObj x z)).unit.symm := by
  have hz := isZigzag_equivalence_inv (leftUnitor (tensorObj x z))
  simp only [BicatSquare.IsCompatible, swapUnitSquare, swapHeadLeftUnitor, unitInsertSquare]
  simp only [IsZigzag, Iso.symm_hom] at hz
  generalize (tensorId x (tensorObj unit z)).symm ≪≫
    tensorIso (Iso.refl (𝟙 x)) (leftUnitor z).unit ≪≫
      (compTensorLeft x (leftUnitor z).hom (leftUnitor z).inv).symm = ω
  generalize leftUnitorInvSwapHead x z = μ
  generalize (leftUnitor (tensorObj x z)).counit = ε at hz ⊢
  generalize (leftUnitor (tensorObj x z)).unit = η at hz ⊢
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  let F := tensorHom (𝟙 x) (leftUnitor z).hom
  let K := tensorHom (𝟙 x) (leftUnitor z).inv
  let S := swapHead x (unit : M) z
  let A := (leftUnitor (tensorObj x z)).hom
  let A' := (leftUnitor (tensorObj x z)).inv
  symm
  calc
    _ = 𝟙 _ ⊗≫ ω.hom ▷ (S ≫ A ≫ A') ⊗≫ F ◁ μ.hom ▷ (A ≫ A') ⊗≫
          F ◁ (ε.hom ▷ A' ≫ (λ_ A').hom) ⊗≫ F ◁ μ.inv ⊗≫ ω.inv ▷ S ⊗≫ 𝟙 _ := by
      dsimp only [F, K, S, A, A']; bicategory
    _ = 𝟙 _ ⊗≫ ω.hom ▷ (S ≫ A ≫ A') ⊗≫ F ◁ (μ.hom ▷ (A ≫ A') ≫ A' ◁ η.inv) ⊗≫ F ◁ μ.inv ⊗≫
          ω.inv ▷ S ⊗≫ 𝟙 _ := by
      rw [hz]; dsimp only [F, K, S, A, A']; bicategory
    _ = 𝟙 _ ⊗≫ (ω.hom ▷ (S ≫ A ≫ A') ≫ (F ≫ K) ◁ (S ◁ η.inv)) ⊗≫
          F ◁ (μ.hom ≫ μ.inv) ⊗≫ ω.inv ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp only [F, K, S, A, A']; bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 _ ◁ (S ◁ η.inv) ⊗≫ (ω.hom ≫ ω.inv) ▷ S ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, ← whisker_exchange]; dsimp only [F, K, S, A, A']; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; dsimp only [F, K, S, A, A']; bicategory

/-- The layer of the inserted unit commutes with the exchange of two factors, if that of the
removed unit does. -/
theorem isNatural_unitInserted (x y z : M)
    {q : swapHead x y z ≫ tensorHom (𝟙 y) (𝟙 (tensorObj x z)) ≫ 𝟙 (tensorObj y (tensorObj x z)) ≅
      (tensorHom (𝟙 x) (𝟙 (tensorObj y z)) ≫ 𝟙 (tensorObj x (tensorObj y z))) ≫ swapHead x y z}
    (hu : BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).hom))
        (f := swapHead x y (tensorObj unit z)) (g := swapHead x y z)
        (swapHeadNat (𝟙 x) (𝟙 y) (leftUnitor z).hom).symm
        (secondFirst y (swapUnitSquare x z) (swapUnitSquare y (tensorObj x z))))
      (BicatSquare.comp (secondFirst x (swapUnitSquare y z) (swapUnitSquare x (tensorObj y z)))
        (leftUnitorNat (swapHead x y z)))
      (swapHeadBraid x y unit z ≪≫ (α_ _ _ _).symm).hom q.hom) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).inv))
        (f := swapHead x y z) (g := swapHead x y (tensorObj unit z))
        (swapHeadNat (𝟙 x) (𝟙 y) (leftUnitor z).inv).symm
        (secondFirst y (h := tensorHom (𝟙 x) (leftUnitor z).inv)
          (k := (leftUnitor (tensorObj x z)).inv) (unitInsertSquare x z).symm
          (unitInsertSquare y (tensorObj x z)).symm))
      (BicatSquare.comp
        (secondFirst x (h := tensorHom (𝟙 y) (leftUnitor z).inv)
          (k := (leftUnitor (tensorObj y z)).inv) (unitInsertSquare y z).symm
          (unitInsertSquare x (tensorObj y z)).symm)
        (leftUnitorNat (swapHead x y z)).mate)
      q.hom (swapHeadBraid x y unit z ≪≫ (α_ _ _ _).symm).hom := by
  let e := WeakInverse.tensorLeft x
    (WeakInverse.tensorLeft y (WeakInverse.ofEquivalence (leftUnitor z)))
  refine BicatSquare.IsNatural.cancelPaste (i := e.unit.symm)
    (j := (leftUnitor (tensorObj y (tensorObj x z))).unit.symm) e.counit hu ?_ ?_
  · have k := (isCompatible_swapHeadNat_cancel x y (.ofEquivalence (leftUnitor z))).comp
      ((isCompatible_tensorLeft_cancel y (j := .ofEquivalence _)
        (isCompatible_swapUnitSquare_insert x z)).comp
        (isCompatible_swapUnitSquare_insert y (tensorObj x z)))
    rw [BicatSquare.id_comp, BicatSquare.id_comp] at k
    rw [BicatSquare.comp_paste, BicatSquare.comp_paste]
    exact k
  · have k := ((isCompatible_tensorLeft_cancel x (j := .ofEquivalence _)
        (isCompatible_swapUnitSquare_insert y z)).comp
        (isCompatible_swapUnitSquare_insert x (tensorObj y z))).comp
      (BicatSquare.isCompatible_paste_mate (leftUnitorNat (swapHead x y z)))
    rw [BicatSquare.id_comp, BicatSquare.id_comp] at k
    rw [BicatSquare.comp_paste, BicatSquare.comp_paste]
    exact k

end Canon.SymmetricMonoidalBicategoryData
