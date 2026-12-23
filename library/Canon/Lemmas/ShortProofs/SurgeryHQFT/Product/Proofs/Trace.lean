/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SurgeryPageValue
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralTrace
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Rows

/-!
# The trace of a drawing coloured by products

The invariant of a drawing coloured by products in the `G`-centre is the product of that of the
first colours and that of the second ones with the reversed braiding.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (scalarTrace scalarDim scalarTrace_comp_comm
  scalarDim_eq_scalarTrace_id)
open TensorCat.Grading (Crossing Anchor)

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  (S : BraidedGCrossed k G C) (hγ : S.grading.IsGFusion k)

include hγ in
/-- The trace of a conjugate of a product of endomorphisms. -/
theorem scalarTrace_conj_prodMap {U W : C} (hW : S.grading.component 1 W)
    {A : S.grading.GCentre} (e : A ≅ prodObj S U W hW) (f : U ⟶ U) (g : W ⟶ W) :
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    scalarTrace k (e.hom ≫ prodMap S hW hW f g ≫ e.inv) =
      scalarTrace k f * scalarTrace k g := by
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  rw [scalarTrace_comp_comm, Category.assoc, e.inv_hom_id, Category.comp_id,
    DefectTQFT.SurgeryHQFT.scalarTrace_gCentre hγ, prodMap_f]
  exact GModular.scalarTrace_tensorHom hγ.unit_end f g

include hγ in
/-- The dimension of a product is the product of the dimensions. -/
theorem scalarDim_prodObj (U W : C) (hW : S.grading.component 1 W) :
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    scalarDim k (prodObj S U W hW) = scalarDim k U * scalarDim k W := by
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  rw [scalarDim_eq_scalarTrace_id, scalarDim_eq_scalarTrace_id, scalarDim_eq_scalarTrace_id,
    ← scalarTrace_conj_prodMap S hγ hW (Iso.refl (prodObj S U W hW)) (𝟙 U) (𝟙 W)]
  simp

variable [IsIdempotentComplete C] (a : ∀ g, Anchor k S.grading g)
  (cr : ∀ (g : G) (A : S.grading.GCentre), Crossing S.grading g A)
  {ι : Type} (V Y : ι → C) (hY : ∀ i, S.grading.component 1 (Y i)) (d : ι → G)
  (hV : ∀ i, S.grading.component (d i) (V i)) {m : ℕ} (inputs outputs : Fin m → List (G × ι))
  (shift : Fin m → G) (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
  (f' : ∀ c, neutralRowObj Y (inputs c) ⟶ neutralRowObj Y (outputs c))

include hγ in
/-- **The invariant of a drawing coloured by products** is the product of the two invariants. -/
theorem couponBraidTrace_prod {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs) :
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    couponBraidTrace (Crossing.structure' a cr) (prodColour S V Y hY) inputs outputs shift
        (prodHom S V Y hY a cr inputs outputs f f') d
        (fun j => prodObj_mem S (hV j) (hY j)) w segs h =
      couponBraidTrace S V inputs outputs shift f d hV w segs h *
        revTrace Y S d hY inputs outputs shift f' w segs h := by
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  refine Eq.trans ?_ (scalarTrace_conj_prodMap S hγ
    (neutralRowObj_mem S Y hY (layerBottom outputs shift segs))
    (rowProdIso S V Y hY a cr (layerBottom outputs shift segs)) _ _)
  unfold couponBraidTrace
  congr 1
  rw [← cancel_mono (rowProdIso S V Y hY a cr (layerBottom outputs shift segs)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    layerHom_rowProdIso S V Y hY a cr inputs outputs shift f f' segs]
  rw [eqToHom_rowProdIso_assoc S V Y hY a cr h,
    reassoc_of% wordHom_rowProdIso S V Y hY a cr d hV w (layerBottom outputs shift segs),
    prodMap_comp, prodMap_comp]

end ShortProofs.SurgeryHQFT

end
