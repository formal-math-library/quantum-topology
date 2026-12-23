/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Rows

/-!
# Renaming the labels of a row coloured by products

The comparison of a row coloured by products with the product of the rows is kept by renamings.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT
open TensorCat.Grading (Crossing Anchor)

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsIdempotentComplete C] (S : BraidedGCrossed k G C) (a : ∀ g, Anchor k S.grading g)
  (cr : ∀ (g : G) (A : S.grading.GCentre), Crossing S.grading g A)
  {ι ι' : Type} (V Y : ι → C) (hY : ∀ i, S.grading.component 1 (Y i)) (j : ι' → ι)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- A product in front of equal rows. -/
theorem merge_eqToHom {A R R' : S.grading.GCentre} {U W M M' N N' : C}
    {hW : S.grading.component 1 W} {hN : S.grading.component 1 N}
    {hN' : S.grading.component 1 N'} {h : S.grading.component 1 (W ⊗ N)}
    {h' : S.grading.component 1 (W ⊗ N')} (κ : A ⟶ prodObj S U W hW) (t : R ⟶ prodObj S M N hN)
    (t' : R' ⟶ prodObj S M' N' hN') (e : R = R') (e₁ : M = M') (e₂ : N = N')
    (H : eqToHom e ≫ t' = t ≫ prodMap S hN hN' (eqToHom e₁) (eqToHom e₂)) :
    eqToHom (congrArg (A ⊗ ·) e) ≫ (κ ⊗ₘ t') ≫ (prodMerge S U M' hW hN' h').hom =
      ((κ ⊗ₘ t) ≫ (prodMerge S U M hW hN h).hom) ≫
        prodMap S h h' (eqToHom (congrArg (U ⊗ ·) e₁)) (eqToHom (congrArg (W ⊗ ·) e₂)) := by
  subst e e₁ e₂
  simp only [eqToHom_refl, Category.id_comp, prodMap_id, Category.comp_id] at H ⊢
  rw [H]

/-- The comparison of rows is kept by renamings. -/
theorem rowObj_map_rowProdIso : ∀ r : List (G × ι'),
    eqToHom (rowObj_map (Crossing.structure' a cr) (prodColour S V Y hY) j r) ≫
        (rowProdIso S (fun i => V (j i)) (fun i => Y (j i)) (fun i => hY (j i)) a cr r).hom =
      (rowProdIso S V Y hY a cr (r.map (Prod.map id j))).hom ≫
        prodMap S (neutralRowObj_mem S Y hY _)
          (neutralRowObj_mem S (fun i => Y (j i)) (fun i => hY (j i)) r)
          (eqToHom (rowObj_map S V j r)) (eqToHom (neutralRowObj_map Y j r))
  | [] => (Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (prodMap_id S _).symm))
  | _ :: r => merge_eqToHom S _ _ _ _ _ _ (rowObj_map_rowProdIso r)

/-- The morphism of a coupon coloured by products is kept by renamings. -/
theorem rowObj_map_prodHom {m : ℕ} (inputs outputs : Fin m → List (G × ι'))
    (f : ∀ c, rowObj S (fun i => V (j i)) (inputs c) ⟶ rowObj S (fun i => V (j i)) (outputs c))
    (g : ∀ c, neutralRowObj (fun i => Y (j i)) (inputs c) ⟶
      neutralRowObj (fun i => Y (j i)) (outputs c)) (c : Fin m) :
    eqToHom (rowObj_map (Crossing.structure' a cr) (prodColour S V Y hY) j (inputs c)) ≫
        prodHom S (fun i => V (j i)) (fun i => Y (j i)) (fun i => hY (j i)) a cr inputs outputs f g
          c ≫
        eqToHom (rowObj_map (Crossing.structure' a cr) (prodColour S V Y hY) j (outputs c)).symm =
      prodHom S V Y hY a cr (fun c => (inputs c).map (Prod.map id j))
        (fun c => (outputs c).map (Prod.map id j))
        (fun c => eqToHom (rowObj_map S V j (inputs c)) ≫ f c ≫
          eqToHom (rowObj_map S V j (outputs c)).symm)
        (fun c => eqToHom (neutralRowObj_map Y j (inputs c)) ≫ g c ≫
          eqToHom (neutralRowObj_map Y j (outputs c)).symm) c := by
  have hi := rowObj_map_rowProdIso S a cr V Y hY j (inputs c)
  have ho := rowObj_map_rowProdIso S a cr V Y hY j (outputs c)
  have ho' : (rowProdIso S (fun i => V (j i)) (fun i => Y (j i)) (fun i => hY (j i)) a cr
      (outputs c)).inv ≫ eqToHom (rowObj_map (Crossing.structure' a cr) (prodColour S V Y hY) j
        (outputs c)).symm =
      prodMap S (neutralRowObj_mem S (fun i => Y (j i)) (fun i => hY (j i)) _)
        (neutralRowObj_mem S Y hY _) (eqToHom (rowObj_map S V j (outputs c)).symm)
          (eqToHom (neutralRowObj_map Y j (outputs c)).symm) ≫
        (rowProdIso S V Y hY a cr ((outputs c).map (Prod.map id j))).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    rw [← cancel_epi (eqToHom (rowObj_map (Crossing.structure' a cr) (prodColour S V Y hY) j
      (outputs c))), reassoc_of% ho, prodMap_comp]
    simp
  simp only [prodHom, Category.assoc]
  rw [ho', reassoc_of% hi, prodMap_comp_assoc, prodMap_comp_assoc]
  simp only [Category.assoc]

end ShortProofs.SurgeryHQFT

end
