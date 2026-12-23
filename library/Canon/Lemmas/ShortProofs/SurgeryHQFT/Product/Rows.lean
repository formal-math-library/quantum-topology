/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Compare
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.MergeLaws
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.RevTrace

/-!
# Rows coloured by products

A row of a drawing coloured by products `U ⊗ Y` in the `G`-centre is the product of the row of the
first colours and of the row of the second ones, which ignores the group elements.

## Main definitions

* `ShortProofs.SurgeryHQFT.rowProdIso`: the comparison of the rows.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT
open TensorCat.Grading (Crossing Anchor)
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {ι : Type} (V Y : ι → C) (hY : ∀ i, S.grading.component 1 (Y i))

include hY in
/-- A row of objects of degree `1` has degree `1`. -/
theorem neutralRowObj_mem :
    ∀ r : List (G × ι), S.grading.component 1 (neutralRowObj Y r)
  | [] => S.grading.unit_mem
  | a :: r => by
    simpa [neutralRowObj] using S.grading.tensor_mem (hY a.2) (neutralRowObj_mem r)

/-- The colours by products. -/
abbrev prodColour : ι → S.grading.GCentre := fun i => prodObj S (V i) (Y i) (hY i)

/-- The product of the row of the first colours and that of the second ones. -/
abbrev rowProd (r : List (G × ι)) : S.grading.GCentre :=
  prodObj S (rowObj S V r) (neutralRowObj Y r) (neutralRowObj_mem S Y hY r)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]
  (a : ∀ g, Anchor k S.grading g) (cr : ∀ (g : G) (A : S.grading.GCentre), Crossing S.grading g A)

/-- A row coloured by products is the product of the two rows. -/
def rowProdIso : ∀ r : List (G × ι),
    rowObj (Crossing.structure' a cr) (prodColour S V Y hY) r ≅ rowProd S V Y hY r
  | [] => prodUnit S S.grading.unit_mem
  | c :: r =>
    tensorIso (prodMove S a cr c.1 (V c.2) (Y c.2) (hY c.2)) (rowProdIso r) ≪≫
      prodMerge S ((S.action.F c.1).obj (V c.2)) (rowObj S V r) (hY c.2)
        (neutralRowObj_mem S Y hY r) (neutralRowObj_mem S Y hY (c :: r))

theorem rowProdIso_cons_hom (c : G × ι) (r : List (G × ι)) :
    (rowProdIso S V Y hY a cr (c :: r)).hom =
      ((prodMove S a cr c.1 (V c.2) (Y c.2) (hY c.2)).hom ⊗ₘ
          (rowProdIso S V Y hY a cr r).hom) ≫
        (prodMerge S ((S.action.F c.1).obj (V c.2)) (rowObj S V r) (hY c.2)
          (neutralRowObj_mem S Y hY r) (neutralRowObj_mem S Y hY (c :: r))).hom :=
  rfl

/-- Equal rows. -/
@[reassoc]
theorem eqToHom_rowProdIso {r r' : List (G × ι)} (h : r = r') :
    eqToHom (congrArg (rowObj (Crossing.structure' a cr) (prodColour S V Y hY)) h) ≫
        (rowProdIso S V Y hY a cr r').hom =
      (rowProdIso S V Y hY a cr r).hom ≫
        prodMap S (neutralRowObj_mem S Y hY r) (neutralRowObj_mem S Y hY r')
          (eqToHom (congrArg (rowObj S V) h)) (eqToHom (congrArg (neutralRowObj Y) h)) := by
  subst h
  simp

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsIdempotentComplete C] in
/-- An equation between composites, followed by a morphism. -/
theorem comp_comp_comp {D : Type*} [Category D] {A B E F Q : D} {f : A ⟶ B} {g : B ⟶ E}
    {h : E ⟶ F} {r : A ⟶ F} (e : f ≫ g ≫ h = r) (q : F ⟶ Q) : f ≫ g ≫ h ≫ q = r ≫ q := by
  rw [← e, Category.assoc, Category.assoc]

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsIdempotentComplete C] in
/-- An equation between composites of four, followed by a morphism. -/
theorem comp_comp_comp_comp {D : Type*} [Category D] {A B E F H Q : D} {f : A ⟶ B} {g : B ⟶ E}
    {h : E ⟶ F} {i : F ⟶ H} {r : A ⟶ H} (e : f ≫ g ≫ h ≫ i = r) (q : H ⟶ Q) :
    f ≫ g ≫ h ≫ i ≫ q = r ≫ q := by
  simp [← e]

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsIdempotentComplete C] in
/-- An equation between composites of two, followed by a morphism. -/
theorem comp_comp {D : Type*} [Category D] {A B E F Q : D} {f : A ⟶ B} {g : B ⟶ E}
    {r : A ⟶ F} {s : F ⟶ E} (e : f ≫ g = r ≫ s) (q : E ⟶ Q) : f ≫ g ≫ q = r ≫ s ≫ q := by
  rw [← Category.assoc, e, Category.assoc]

section Cross

/-- The crossed braiding of an object that is a product with the image of a product. -/
theorem cross_prodMove {g : G} (l : G)
    {U U' W W' : C} (hW : S.grading.component 1 W) (hW' : S.grading.component 1 W')
    (hU : S.grading.component g U) (A : S.grading.GCentre) (e : A ≅ prodObj S U W hW)
    (hA : (Crossing.structure' a cr).grading.component g A)
    (h : S.grading.component 1 (W ⊗ W')) (h' : S.grading.component 1 (W' ⊗ W)) :
    ((Crossing.structure' a cr).braiding g A hA (cr l (prodObj S U' W' hW')).pt).hom ≫
        (Crossing.compObjIso a cr g l (prodObj S U' W' hW')).hom ▷ A ≫
        ((prodMove S a cr (g * l) U' W' hW').hom ⊗ₘ e.hom) ≫
        (prodMerge S ((S.action.F (g * l)).obj U') U hW' hW h').hom =
      (e.hom ⊗ₘ (prodMove S a cr l U' W' hW').hom) ≫
        (prodMerge S U ((S.action.F l).obj U') hW hW' h).hom ≫
          prodMap S h h' ((S.braiding g U hU ((S.action.F l).obj U')).hom ≫
              (S.action.γ g l).hom.app U' ▷ U)
            (S.trivialBraiding W' hW' W).inv := by
  have hP : (Crossing.structure' a cr).grading.component g (prodObj S U W hW) :=
    prodObj_mem S hU hW
  have n1 := (Crossing.structure' a cr).braiding_naturality_left g hA hP e.hom
    (cr l (prodObj S U' W' hW')).pt
  have n2 := (Crossing.structure' a cr).braiding_naturality_right g (prodObj S U W hW) hP
    (prodMove S a cr l U' W' hW').hom
  have n3 := map_prodMove_comp S a cr hW' g l U'
  have n5 := prodMerge_natural S hW' hW hW' hW h' h' ((S.action.γ g l).hom.app U') (𝟙 U) (𝟙 W')
    (𝟙 W)
  rw [prodMap_id, tensorHom_id] at n5
  erw [MonoidalCategory.tensorHom_def', Category.assoc]
  erw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← n3, ← reassoc_of% n1]
  erw [comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [n5]
  erw [← reassoc_of% n2]
  erw [comp_comp_comp (braiding_prodMove S a cr hW hW' (U' := (S.action.F l).obj U') hU h h' hP)]
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (prodMap_comp S _ _ _ _ _ _ _))))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congr_arg₂ _ (MonoidalCategory.tensorHom_def _ _).symm (congrArg (_ ≫ ·) ?_)
  rw [tensorHom_id, id_tensorHom_id, Category.comp_id]

/-- The inverse of the crossing of two neighbours. -/
theorem cross_prodMove_inv {g l l' : G} (hl : g * l = l') {U U' W W' : C}
    (hW : S.grading.component 1 W) (hW' : S.grading.component 1 W') (hU : S.grading.component g U)
    (A : S.grading.GCentre) (e : A ≅ prodObj S U W hW)
    (hA : (Crossing.structure' a cr).grading.component g A)
    (h : S.grading.component 1 (W ⊗ W')) (h' : S.grading.component 1 (W' ⊗ W)) :
    ((eqToHom (congrArg (fun m => (cr m (prodObj S U' W' hW')).pt) hl.symm) ≫
          (Crossing.compObjIso a cr g l (prodObj S U' W' hW')).inv) ▷ A ≫
        ((Crossing.structure' a cr).braiding g A hA (cr l (prodObj S U' W' hW')).pt).inv) ≫
        (e.hom ⊗ₘ (prodMove S a cr l U' W' hW').hom) ≫
          (prodMerge S U ((S.action.F l).obj U') hW hW' h).hom =
      ((prodMove S a cr l' U' W' hW').hom ⊗ₘ e.hom) ≫
        (prodMerge S ((S.action.F l').obj U') U hW' hW h').hom ≫
          prodMap S h' h
            ((eqToHom (congrArg (fun m => (S.action.F m).obj U') hl.symm) ≫
                (S.action.γ g l).inv.app U') ▷ U ≫
              (S.braiding g U hU ((S.action.F l).obj U')).inv)
            (S.trivialBraiding W' hW' W).hom := by
  subst hl
  have key := cross_prodMove S a cr l hW hW' hU A e hA h h' (U' := U')
  let X : A ⊗ (cr l (prodObj S U' W' hW')).pt ≅ (cr (g * l) (prodObj S U' W' hW')).pt ⊗ A :=
    (Crossing.structure' a cr).braiding g A hA (cr l (prodObj S U' W' hW')).pt ≪≫
      whiskerRightIso (Crossing.compObjIso a cr g l (prodObj S U' W' hW')) A
  simp only [eqToHom_refl, Category.id_comp]
  refine (congrArg (fun m => (m ▷ A ≫ _) ≫ _) (Category.id_comp _)).trans ?_
  change X.inv ≫ _ = _
  rw [Iso.inv_comp_eq]
  change _ = ((_ : _ ⟶ _) ≫ (_ : _ ⟶ _)) ≫ _
  rw [Category.assoc]
  erw [comp_comp_comp_comp key]
  rw [Category.assoc, Category.assoc, prodMap_comp]
  simp [← comp_whiskerRight_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- A morphism of two neighbours that is a product, in a row of three. -/
theorem merge_three {A B A' B' R : S.grading.GCentre} {U V U' V' M W W₂ W' W₂' N : C}
    {hW : S.grading.component 1 W} {hW₂ : S.grading.component 1 W₂}
    {hW' : S.grading.component 1 W'} {hW₂' : S.grading.component 1 W₂'}
    {hN : S.grading.component 1 N} {h : S.grading.component 1 (W ⊗ W₂)}
    {h' : S.grading.component 1 (W' ⊗ W₂')} {hr : S.grading.component 1 (W₂ ⊗ N)}
    {hr' : S.grading.component 1 (W₂' ⊗ N)} {h₃ : S.grading.component 1 (W ⊗ W₂ ⊗ N)}
    {h₃' : S.grading.component 1 (W' ⊗ W₂' ⊗ N)} (X : A ⊗ B ⟶ A' ⊗ B')
    (eA : A ⟶ prodObj S U W hW) (eB : B ⟶ prodObj S V W₂ hW₂)
    (eA' : A' ⟶ prodObj S U' W' hW') (eB' : B' ⟶ prodObj S V' W₂' hW₂')
    (eR : R ⟶ prodObj S M N hN) (f : U ⊗ V ⟶ U' ⊗ V') (g : W ⊗ W₂ ⟶ W' ⊗ W₂')
    (H : X ≫ (eA' ⊗ₘ eB') ≫ (prodMerge S U' V' hW' hW₂' h').hom =
      (eA ⊗ₘ eB) ≫ (prodMerge S U V hW hW₂ h).hom ≫ prodMap S h h' f g) :
    ((α_ A B R).inv ≫ X ▷ R ≫ (α_ A' B' R).hom) ≫
        (eA' ⊗ₘ ((eB' ⊗ₘ eR) ≫ (prodMerge S V' M hW₂' hN hr').hom)) ≫
          (prodMerge S U' (V' ⊗ M) hW' hr' h₃').hom =
      ((eA ⊗ₘ ((eB ⊗ₘ eR) ≫ (prodMerge S V M hW₂ hN hr).hom)) ≫
          (prodMerge S U (V ⊗ M) hW hr h₃).hom) ≫
        prodMap S h₃ h₃' ((α_ U V M).inv ≫ f ▷ M ≫ (α_ U' V' M).hom)
          ((α_ W W₂ N).inv ≫ g ▷ N ≫ (α_ W' W₂' N).hom) := by
  have hl : S.grading.component 1 ((W ⊗ W₂) ⊗ N) := by simpa using S.grading.tensor_mem h hN
  have hl' : S.grading.component 1 ((W' ⊗ W₂') ⊗ N) := by simpa using S.grading.tensor_mem h' hN
  have m := prodMerge_assoc S U V M hW hW₂ hN h hr hl h₃
  have m' := prodMerge_assoc S U' V' M hW' hW₂' hN h' hr' hl' h₃'
  have n := prodMerge_natural S h hN h' hN hl hl' f (𝟙 M) g (𝟙 N)
  rw [prodMap_id] at n
  have e : ∀ {A₁ A₂ : S.grading.GCentre} (u : A₁ ⟶ A₂) {B₁ B₂ B₃ : S.grading.GCentre}
      (v : B₁ ⟶ B₂) (w : B₂ ⟶ B₃), (u ⊗ₘ (v ≫ w)) = (u ⊗ₘ v) ≫ A₂ ◁ w := fun u _ _ _ v w => by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e' : ∀ {A₁ A₂ A₃ : S.grading.GCentre} (u : A₁ ⟶ A₂) (w : A₂ ⟶ A₃) {B₁ B₂ : S.grading.GCentre}
      (v : B₁ ⟶ B₂), (u ⊗ₘ v) ≫ w ▷ B₂ = (u ≫ w) ⊗ₘ v := fun u w _ _ v => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [Category.assoc, e]
  rw [← associator_naturality_assoc, ← m', reassoc_of% e', ← tensorHom_id X,
    tensorHom_comp_tensorHom_assoc, H, Category.id_comp, ← Category.assoc (eA ⊗ₘ eB)]
  rw [show ((((eA ⊗ₘ eB) ≫ (prodMerge S U V hW hW₂ h).hom) ≫ prodMap S h h' f g) ⊗ₘ eR) =
      ((eA ⊗ₘ eB) ⊗ₘ eR) ≫ (prodMerge S U V hW hW₂ h).hom ▷ prodObj S M N hN ≫
        (prodMap S h h' f g ⊗ₘ 𝟙 (prodObj S M N hN)) by
    rw [reassoc_of% e', tensorHom_comp_tensorHom, Category.comp_id]]
  simp only [Category.assoc]
  rw [reassoc_of% n, prodMap_comp, ← associator_inv_naturality_assoc]
  congr 1
  rw [← cancel_epi (α_ _ _ _).hom, ← reassoc_of% m, Iso.hom_inv_id_assoc, prodMap_comp]
  simp

/-- The crossings of a row coloured by products. -/
theorem crossHom_rowProdIso (d : ι → G) (hV : ∀ i, S.grading.component (d i) (V i)) :
    ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
      crossHom (Crossing.structure' a cr) d (prodColour S V Y hY)
          (fun j => prodObj_mem S (hV j) (hY j)) i e r ≫
        (rowProdIso S V Y hY a cr (crossRow d i e r)).hom =
      (rowProdIso S V Y hY a cr r).hom ≫
        prodMap S (neutralRowObj_mem S Y hY r) (neutralRowObj_mem S Y hY (crossRow d i e r))
          (crossHom S d V hV i e r) (revCrossHom Y S d hY i e r)
  | i + 1, e, c :: r => by
    have ih := crossHom_rowProdIso d hV i e r
    have n := prodMerge_natural S (hY c.2) (neutralRowObj_mem S Y hY r) (hY c.2)
      (neutralRowObj_mem S Y hY (crossRow d i e r)) (neutralRowObj_mem S Y hY (c :: r))
      (neutralRowObj_mem S Y hY (c :: crossRow d i e r)) (𝟙 ((S.action.F c.1).obj (V c.2)))
      (crossHom S d V hV i e r) (𝟙 (Y c.2)) (revCrossHom Y S d hY i e r)
    rw [prodMap_id, id_tensorHom, id_tensorHom, id_tensorHom] at n
    change (cr c.1 (prodColour S V Y hY c.2)).pt ◁ _ ≫ (rowProdIso S V Y hY a cr (c :: _)).hom =
      _ ≫ prodMap S _ _ (_ ◁ crossHom S d V hV i e r) (_ ◁ revCrossHom Y S d hY i e r)
    rw [rowProdIso_cons_hom, rowProdIso_cons_hom]
    erw [Category.assoc, ← n, whiskerLeft_comp_tensorHom_assoc, ih]
    rw [← id_tensorHom (prodObj S ((S.action.F c.1).obj (V c.2)) (Y c.2) (hY c.2)),
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rfl
  | 0, true, p :: q :: r => by
    have h : S.grading.component 1 (Y p.2 ⊗ Y q.2) := by
      simpa using S.grading.tensor_mem (hY p.2) (hY q.2)
    have h' : S.grading.component 1 (Y q.2 ⊗ Y p.2) := by
      simpa using S.grading.tensor_mem (hY q.2) (hY p.2)
    exact merge_three S _ _ _ _ _ _ _ _ ((Category.assoc _ _ _).trans
      (cross_prodMove S a cr q.1 (hY p.2) (hY q.2) (S.map_component p.1 (d p.2) _ (hV p.2))
        _ (prodMove S a cr p.1 (V p.2) (Y p.2) (hY p.2)) _ h h'))
  | 0, false, p :: q :: r => by
    have h : S.grading.component 1 (Y p.2 ⊗ Y q.2) := by
      simpa using S.grading.tensor_mem (hY p.2) (hY q.2)
    have h' : S.grading.component 1 (Y q.2 ⊗ Y p.2) := by
      simpa using S.grading.tensor_mem (hY q.2) (hY p.2)
    refine merge_three S _ _ _ _ _ _ _ _ (h := h) (h' := h') ?_
    exact cross_prodMove_inv S a cr (mul_inv_cancel_left (strandDegree d q) p.1) (hY q.2) (hY p.2)
      (S.map_component q.1 (d q.2) _ (hV q.2)) _ (prodMove S a cr q.1 (V q.2) (Y q.2) (hY q.2))
      _ h' h
  | _ + 1, _, [] => by simp [crossHom, revCrossHom, crossRow]
  | 0, true, [] => by simp [crossHom, revCrossHom, crossRow]
  | 0, true, [_] => by simp [crossHom, revCrossHom, crossRow]
  | 0, false, [] => by simp [crossHom, revCrossHom, crossRow]
  | 0, false, [_] => by simp [crossHom, revCrossHom, crossRow]

end Cross

/-- A braid word on rows coloured by products. -/
theorem wordHom_rowProdIso (d : ι → G) (hV : ∀ i, S.grading.component (d i) (V i)) {n : ℕ} :
    ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
      wordHom (Crossing.structure' a cr) d (prodColour S V Y hY)
          (fun j => prodObj_mem S (hV j) (hY j)) w r ≫
        (rowProdIso S V Y hY a cr (wordRow d w r)).hom =
      (rowProdIso S V Y hY a cr r).hom ≫
        prodMap S (neutralRowObj_mem S Y hY r) (neutralRowObj_mem S Y hY (wordRow d w r))
          (wordHom S d V hV w r) (revWordHom Y S d hY w r)
  | [], r => by simp [wordHom, revWordHom, wordRow]
  | c :: w, r => by
    have ih := wordHom_rowProdIso d hV w r
    have hc := crossHom_rowProdIso S V Y hY a cr d hV c.1.val c.2 (wordRow d w r)
    change (_ ≫ crossHom _ d _ _ c.1.val c.2 (wordRow d w r)) ≫
        (rowProdIso S V Y hY a cr (crossRow d c.1.val c.2 (wordRow d w r))).hom =
      _ ≫ prodMap S _ (neutralRowObj_mem S Y hY (crossRow d c.1.val c.2 (wordRow d w r)))
        (_ ≫ _) (_ ≫ _)
    rw [Category.assoc, hc, reassoc_of% ih]
    exact congrArg (_ ≫ ·) (prodMap_comp S _ _ _ _ _ _ _)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- A unit beside a product. -/
theorem merge_unit_left {A : S.grading.GCentre} {U W : C} {hW : S.grading.component 1 W}
    {h₀ : S.grading.component 1 (𝟙_ C)} {h : S.grading.component 1 (𝟙_ C ⊗ W)}
    (e : A ⟶ prodObj S U W hW) :
    (λ_ A).inv ≫ ((prodUnit S h₀).hom ⊗ₘ e) ≫ (prodMerge S (𝟙_ C) U h₀ hW h).hom =
      e ≫ prodMap S hW h (λ_ U).inv (λ_ W).inv := by
  have m := prodUnit_merge S U hW h₀ h
  have m' : (prodUnit S h₀).hom ▷ prodObj S U W hW ≫ (prodMerge S (𝟙_ C) U h₀ hW h).hom =
      (λ_ (prodObj S U W hW)).hom ≫ prodMap S hW h (λ_ U).inv (λ_ W).inv := by
    rw [← m, Category.assoc, Category.assoc, prodMap_comp, Iso.hom_inv_id, Iso.hom_inv_id,
      prodMap_id, Category.comp_id]
  rw [MonoidalCategory.tensorHom_def', Category.assoc, m', ← leftUnitor_inv_naturality_assoc,
    Iso.inv_hom_id_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- A product in front of two rows side by side. -/
theorem merge_append {A B B' E : S.grading.GCentre} {U W M N M' N' X K : C}
    {hW : S.grading.component 1 W} {hN : S.grading.component 1 N}
    {hN' : S.grading.component 1 N'} {hK : S.grading.component 1 K}
    {hl : S.grading.component 1 (W ⊗ N)} {hr : S.grading.component 1 (N ⊗ N')}
    {h : S.grading.component 1 ((W ⊗ N) ⊗ N')} {hWK : S.grading.component 1 (W ⊗ K)}
    (eA : A ⟶ prodObj S U W hW) (eB : B ⟶ prodObj S M N hN) (eB' : B' ⟶ prodObj S M' N' hN')
    (eE : E ⟶ prodObj S X K hK) (F : E ⟶ B ⊗ B') (f : X ⟶ M ⊗ M') (g : K ⟶ N ⊗ N')
    (H : F ≫ (eB ⊗ₘ eB') ≫ (prodMerge S M M' hN hN' hr).hom = eE ≫ prodMap S hK hr f g) :
    (A ◁ F ≫ (α_ A B B').inv) ≫ (((eA ⊗ₘ eB) ≫ (prodMerge S U M hW hN hl).hom) ⊗ₘ eB') ≫
        (prodMerge S (U ⊗ M) M' hl hN' h).hom =
      ((eA ⊗ₘ eE) ≫ (prodMerge S U X hW hK hWK).hom) ≫
        prodMap S hWK h (U ◁ f ≫ (α_ U M M').inv) (W ◁ g ≫ (α_ W N N').inv) := by
  have h' : S.grading.component 1 (W ⊗ N ⊗ N') := by simpa using S.grading.tensor_mem hW hr
  have m := prodMerge_assoc S U M M' hW hN hN' hl hr h h'
  have n := prodMerge_natural S hW hK hW hr hWK h' (𝟙 U) f (𝟙 W) g
  rw [prodMap_id, id_tensorHom, id_tensorHom, id_tensorHom] at n
  have e : ((eA ⊗ₘ eB) ≫ (prodMerge S U M hW hN hl).hom) ⊗ₘ eB' =
      ((eA ⊗ₘ eB) ⊗ₘ eB') ≫ (prodMerge S U M hW hN hl).hom ▷ prodObj S M' N' hN' := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have m' : (prodMerge S U M hW hN hl).hom ▷ prodObj S M' N' hN' ≫
      (prodMerge S (U ⊗ M) M' hl hN' h).hom =
      ((α_ _ _ _).hom ≫ prodObj S U W hW ◁ (prodMerge S M M' hN hN' hr).hom ≫
        (prodMerge S U (M ⊗ M') hW hr h').hom) ≫
          prodMap S h' h (α_ U M M').inv (α_ W N N').inv := by
    rw [← m]
    simp [prodMap_comp]
  rw [e]
  simp only [Category.assoc]
  rw [m']
  simp only [Category.assoc]
  rw [associator_naturality_assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp_tensorHom_assoc,
    ← id_tensorHom (prodObj S U W hW), tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.assoc, H, ← prodMap_comp S hWK h' h, ← reassoc_of% n,
    ← id_tensorHom (prodObj S U W hW), tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- Two rows side by side coloured by products. -/
theorem rowAppendIso_rowProdIso : ∀ (r r' : List (G × ι))
    (h : S.grading.component 1 (neutralRowObj Y r ⊗ neutralRowObj Y r')),
      (rowAppendIso (Crossing.structure' a cr) (prodColour S V Y hY) r r').hom ≫
        ((rowProdIso S V Y hY a cr r).hom ⊗ₘ (rowProdIso S V Y hY a cr r').hom) ≫
          (prodMerge S (rowObj S V r) (rowObj S V r') (neutralRowObj_mem S Y hY r)
            (neutralRowObj_mem S Y hY r') h).hom =
      (rowProdIso S V Y hY a cr (r ++ r')).hom ≫
        prodMap S (neutralRowObj_mem S Y hY (r ++ r')) h (rowAppendIso S V r r').hom
          (neutralRowAppendIso Y r r').hom
  | [], _, _ => merge_unit_left S _
  | _ :: r, r', _ => merge_append S _ _ _ _ _ _ _ (rowAppendIso_rowProdIso r r'
      (by
        simpa using S.grading.tensor_mem (neutralRowObj_mem S Y hY r)
          (neutralRowObj_mem S Y hY r')))

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsIdempotentComplete C] in
/-- Whiskering an equality. -/
theorem whiskerLeft_neutral_eqToHom {W N N' : C} (e : N = N') :
    (𝟙 W ⊗ₘ eqToHom e) = eqToHom (congrArg (W ⊗ ·) e) := by
  subst e
  simp

omit [IsIdempotentComplete C] in
/-- A product in front of a moved row. -/
theorem move_cons (g l : G) {U W : C} (hW : S.grading.component 1 W) {M N M' N' : C}
    (hN : S.grading.component 1 N) (hN' : S.grading.component 1 N')
    {h : S.grading.component 1 (W ⊗ N)} {h' : S.grading.component 1 (W ⊗ N')}
    {R R' : S.grading.GCentre} (eR : R ⟶ prodObj S M N hN) (eR' : R' ⟶ prodObj S M' N' hN')
    (θ : R' ⟶ (Crossing.functor a cr g).obj R) (f : M' ⟶ (S.action.F g).obj M)
    (hq : N' = N) (H : θ ≫ (Crossing.functor a cr g).map eR ≫
      (prodMove S a cr g M N hN).hom = eR' ≫ prodMap S hN' hN f (eqToHom hq)) :
    (((Crossing.compObjIso a cr g l (prodObj S U W hW)).inv ⊗ₘ θ) ≫
        (Crossing.μIso a cr g _ R).hom) ≫
        (Crossing.functor a cr g).map (((prodMove S a cr l U W hW).hom ⊗ₘ eR) ≫
          (prodMerge S ((S.action.F l).obj U) M hW hN h).hom) ≫
        (prodMove S a cr g ((S.action.F l).obj U ⊗ M) (W ⊗ N) h).hom =
      (((prodMove S a cr (g * l) U W hW).hom ⊗ₘ eR') ≫
          (prodMerge S ((S.action.F (g * l)).obj U) M' hW hN' h').hom) ≫
        prodMap S h' h (((S.action.γ g l).inv.app U ⊗ₘ f) ≫
            μ (S.action.F g) ((S.action.F l).obj U) M) (eqToHom (congrArg (W ⊗ ·) hq)) := by
  let _ := Crossing.monoidal a cr g
  have hc := map_prodMove_comp S a cr hW g l U
  have hc' : (Crossing.compObjIso a cr g l (prodObj S U W hW)).inv ≫
      (Crossing.functor a cr g).map (prodMove S a cr l U W hW).hom ≫
        (prodMove S a cr g ((S.action.F l).obj U) W hW).hom =
      (prodMove S a cr (g * l) U W hW).hom ≫
        prodMap S hW hW ((S.action.γ g l).inv.app U) (𝟙 W) := by
    refine (Iso.inv_comp_eq _).2 ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [← hc]
    erw [Category.assoc, Category.assoc, prodMap_comp]
    simp
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  have hn := μ_natural (Crossing.functor a cr g) (prodMove S a cr l U W hW).hom eR
  simp only [Category.assoc, Functor.map_comp]
  erw [Category.assoc]
  erw [← reassoc_of% hn]
  erw [μIso_map_prodMove S a cr hW hN g h]
  erw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  erw [Category.assoc, Category.assoc, hc', H, ← tensorHom_comp_tensorHom_assoc]
  erw [reassoc_of% prodMerge_natural S hW hN' hW hN h' h ((S.action.γ g l).inv.app U) f (𝟙 W)
    (eqToHom hq)]
  rw [prodMap_comp, whiskerLeft_neutral_eqToHom, Category.comp_id]
  rfl

/-- A moved row coloured by products. -/
theorem rowMoveIso_rowProdIso (g : G) : ∀ r : List (G × ι),
    (rowMoveIso (Crossing.structure' a cr) (prodColour S V Y hY) g r).hom ≫
        (Crossing.functor a cr g).map (rowProdIso S V Y hY a cr r).hom ≫
          (prodMove S a cr g (rowObj S V r) (neutralRowObj Y r) (neutralRowObj_mem S Y hY r)).hom =
      (rowProdIso S V Y hY a cr (r.map (moveLabel g))).hom ≫
        prodMap S (neutralRowObj_mem S Y hY (r.map (moveLabel g))) (neutralRowObj_mem S Y hY r)
          (rowMoveIso S V g r).hom (eqToHom (neutralRowObj_moveLabel Y g r))
  | [] => εIso_map_prodMove S a cr g S.grading.unit_mem
  | c :: r => by
    have ih := rowMoveIso_rowProdIso g r
    exact move_cons S a cr g c.1 (hY c.2) (neutralRowObj_mem S Y hY r)
      (neutralRowObj_mem S Y hY (r.map (moveLabel g))) _ _ _ _ (neutralRowObj_moveLabel Y g r) ih

/-- Two morphisms of rows side by side coloured by products. -/
theorem layer_append {u u' r r' : List (G × ι)}
    {φ : rowObj (Crossing.structure' a cr) (prodColour S V Y hY) u ⟶
      rowObj (Crossing.structure' a cr) (prodColour S V Y hY) u'}
    {ψ : rowObj (Crossing.structure' a cr) (prodColour S V Y hY) r ⟶
      rowObj (Crossing.structure' a cr) (prodColour S V Y hY) r'}
    {p : rowObj S V u ⟶ rowObj S V u'} {p' : neutralRowObj Y u ⟶ neutralRowObj Y u'}
    {q : rowObj S V r ⟶ rowObj S V r'} {q' : neutralRowObj Y r ⟶ neutralRowObj Y r'}
    (hq : ψ ≫ (rowProdIso S V Y hY a cr r').hom = (rowProdIso S V Y hY a cr r).hom ≫
      prodMap S (neutralRowObj_mem S Y hY r) (neutralRowObj_mem S Y hY r') q q')
    (hp : φ ≫ (rowProdIso S V Y hY a cr u').hom = (rowProdIso S V Y hY a cr u).hom ≫
      prodMap S (neutralRowObj_mem S Y hY u) (neutralRowObj_mem S Y hY u') p p') :
    ((rowAppendIso (Crossing.structure' a cr) (prodColour S V Y hY) u r).hom ≫ (φ ⊗ₘ ψ) ≫
        (rowAppendIso (Crossing.structure' a cr) (prodColour S V Y hY) u' r').inv) ≫
        (rowProdIso S V Y hY a cr (u' ++ r')).hom =
      (rowProdIso S V Y hY a cr (u ++ r)).hom ≫
        prodMap S (neutralRowObj_mem S Y hY (u ++ r)) (neutralRowObj_mem S Y hY (u' ++ r'))
          ((rowAppendIso S V u r).hom ≫ (p ⊗ₘ q) ≫ (rowAppendIso S V u' r').inv)
          ((neutralRowAppendIso Y u r).hom ≫ (p' ⊗ₘ q') ≫ (neutralRowAppendIso Y u' r').inv) := by
  have h : S.grading.component 1 (neutralRowObj Y u ⊗ neutralRowObj Y r) := by
    simpa using S.grading.tensor_mem (neutralRowObj_mem S Y hY u) (neutralRowObj_mem S Y hY r)
  have h' : S.grading.component 1 (neutralRowObj Y u' ⊗ neutralRowObj Y r') := by
    simpa using S.grading.tensor_mem (neutralRowObj_mem S Y hY u') (neutralRowObj_mem S Y hY r')
  have e := rowAppendIso_rowProdIso S V Y hY a cr u r h
  have e' := rowAppendIso_rowProdIso S V Y hY a cr u' r' h'
  have e'' : (rowAppendIso (Crossing.structure' a cr) (prodColour S V Y hY) u' r').inv ≫
      (rowProdIso S V Y hY a cr (u' ++ r')).hom =
      ((rowProdIso S V Y hY a cr u').hom ⊗ₘ (rowProdIso S V Y hY a cr r').hom) ≫
        (prodMerge S (rowObj S V u') (rowObj S V r') (neutralRowObj_mem S Y hY u')
          (neutralRowObj_mem S Y hY r') h').hom ≫
          prodMap S h' (neutralRowObj_mem S Y hY (u' ++ r')) (rowAppendIso S V u' r').inv
            (neutralRowAppendIso Y u' r').inv := by
    rw [Iso.inv_comp_eq, reassoc_of% e', prodMap_comp]
    simp
  rw [Category.assoc, Category.assoc, e'', tensorHom_comp_tensorHom_assoc, hp, hq,
    ← tensorHom_comp_tensorHom_assoc, reassoc_of% prodMerge_natural S (neutralRowObj_mem S Y hY u)
      (neutralRowObj_mem S Y hY r) (neutralRowObj_mem S Y hY u') (neutralRowObj_mem S Y hY r')
      h h' p q p' q', reassoc_of% e, prodMap_comp, prodMap_comp]

variable {m : ℕ} (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G)
  (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
  (f' : ∀ c, neutralRowObj Y (inputs c) ⟶ neutralRowObj Y (outputs c))

/-- The morphism of a coupon coloured by products. -/
def prodHom (c : Fin m) :
    rowObj (Crossing.structure' a cr) (prodColour S V Y hY) (inputs c) ⟶
      rowObj (Crossing.structure' a cr) (prodColour S V Y hY) (outputs c) :=
  (rowProdIso S V Y hY a cr (inputs c)).hom ≫
    prodMap S (neutralRowObj_mem S Y hY _) (neutralRowObj_mem S Y hY _) (f c) (f' c) ≫
      (rowProdIso S V Y hY a cr (outputs c)).inv

/-- A moved coupon coloured by products. -/
theorem moved_prodHom (c : Fin m) (g : G) :
    ((rowMoveIso (Crossing.structure' a cr) (prodColour S V Y hY) g (inputs c)).hom ≫
        (Crossing.functor a cr g).map (prodHom S V Y hY a cr inputs outputs f f' c) ≫
          (rowMoveIso (Crossing.structure' a cr) (prodColour S V Y hY) g (outputs c)).inv) ≫
        (rowProdIso S V Y hY a cr ((outputs c).map (moveLabel g))).hom =
      (rowProdIso S V Y hY a cr ((inputs c).map (moveLabel g))).hom ≫
        prodMap S (neutralRowObj_mem S Y hY _) (neutralRowObj_mem S Y hY _)
          ((rowMoveIso S V g (inputs c)).hom ≫ (S.action.F g).map (f c) ≫
            (rowMoveIso S V g (outputs c)).inv)
          (eqToHom (neutralRowObj_moveLabel Y g (inputs c)) ≫ f' c ≫
            eqToHom (neutralRowObj_moveLabel Y g (outputs c)).symm) := by
  have hi := rowMoveIso_rowProdIso S V Y hY a cr g (inputs c)
  have ho := rowMoveIso_rowProdIso S V Y hY a cr g (outputs c)
  have hn := map_prodMap_prodMove S a cr (neutralRowObj_mem S Y hY (inputs c))
    (neutralRowObj_mem S Y hY (outputs c)) g (f c) (f' c)
  have ho' : (rowMoveIso (Crossing.structure' a cr) (prodColour S V Y hY) g (outputs c)).inv ≫
      (rowProdIso S V Y hY a cr ((outputs c).map (moveLabel g))).hom =
      (Crossing.functor a cr g).map (rowProdIso S V Y hY a cr (outputs c)).hom ≫
        (prodMove S a cr g _ _ (neutralRowObj_mem S Y hY (outputs c))).hom ≫
          prodMap S (neutralRowObj_mem S Y hY _) (neutralRowObj_mem S Y hY _)
            (rowMoveIso S V g (outputs c)).inv
            (eqToHom (neutralRowObj_moveLabel Y g (outputs c)).symm) := by
    refine (Iso.inv_comp_eq _).2 ?_
    erw [comp_comp_comp ho]
    rw [Category.assoc, prodMap_comp]
    simp
  rw [Category.assoc]
  erw [Category.assoc, ho', ← Functor.map_comp_assoc, prodHom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
  erw [comp_comp hn, comp_comp_comp hi, Category.assoc, prodMap_comp, prodMap_comp]

/-- The level of the coupons coloured by products. -/
theorem layerHom_rowProdIso : ∀ segs : List (Fin m ⊕ (G × ι)),
    layerHom (Crossing.structure' a cr) (prodColour S V Y hY) inputs outputs shift
        (prodHom S V Y hY a cr inputs outputs f f') segs ≫
      (rowProdIso S V Y hY a cr (layerBottom outputs shift segs)).hom =
    (rowProdIso S V Y hY a cr (layerTop inputs shift segs)).hom ≫
      prodMap S (neutralRowObj_mem S Y hY _) (neutralRowObj_mem S Y hY _)
        (layerHom S V inputs outputs shift f segs)
        (neutralLayerHom Y inputs outputs shift f' segs)
  | [] => by
    simp [layerHom, neutralLayerHom, layerTop, layerBottom]
    exact ((congrArg (_ ≫ ·) (prodMap_id S _)).trans (Category.comp_id _)).symm
  | .inl c :: r => layer_append S V Y hY a cr (layerHom_rowProdIso r)
      (moved_prodHom S V Y hY a cr inputs outputs f f' c (shift c))
  | .inr b :: r => layer_append S V Y hY a cr (layerHom_rowProdIso r)
      (u := [b]) (u' := [b]) (φ := 𝟙 _) (p := 𝟙 _) (p' := 𝟙 _) (by simp)

end ShortProofs.SurgeryHQFT

end
