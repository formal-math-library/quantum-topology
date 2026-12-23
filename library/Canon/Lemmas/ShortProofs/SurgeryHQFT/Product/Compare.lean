/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Crossings

/-!
# Products in a crossed structure of the `G`-centre

In the crossed structure that anchors and crossings give to the `G`-centre the image of a product
`U ⊗ Y` under `g` is `T_g U ⊗ Y`, compatibly with the monoidal structure and the composition of
the action, and the crossed braiding of two products is that of the first factors with the
reversed braiding of the second ones.

## Main definitions

* `ShortProofs.SurgeryHQFT.prodMove`: the image of a product is the product with the moved factor.
-/

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.Grading (Crossing Anchor)
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (S : BraidedGCrossed k G C) (a : ∀ g, Anchor k S.grading g)
  (cr : ∀ (g : G) (A : S.grading.GCentre), Crossing S.grading g A)

/-- The crossed object of a product is the product with the moved first factor. -/
def prodMove (g : G) (U Y : C) (hY : S.grading.component 1 Y) :
    (cr g (prodObj S U Y hY)).pt ≅ prodObj S ((S.action.F g).obj U) Y hY :=
  Crossing.liftIso (a g) (cr g _) (prodCrossing S g U Y hY) (Iso.refl _)

/-- The comparison lies over the identity. -/
theorem isOver_prodMove (g : G) (U Y : C) (hY : S.grading.component 1 Y) :
    (cr g (prodObj S U Y hY)).IsOver (prodCrossing S g U Y hY) (𝟙 _)
      (prodMove S a cr g U Y hY).hom :=
  Crossing.isOver_lift (a g) _ _ _

variable {U U' Y Y' : C} (hY : S.grading.component 1 Y) (hY' : S.grading.component 1 Y')

/-- The image of a product of morphisms. -/
@[reassoc]
theorem map_prodMap_prodMove (g : G) (f : U ⟶ U') (f' : Y ⟶ Y') :
    (Crossing.functor a cr g).map (prodMap S hY hY' f f') ≫ (prodMove S a cr g U' Y' hY').hom =
      (prodMove S a cr g U Y hY).hom ≫ prodMap S hY hY' ((S.action.F g).map f) f' := by
  have h1 := (Crossing.isOver_map a cr g (prodMap S hY hY' f f')).comp
    (isOver_prodMove S a cr g U' Y' hY')
  have h2 := (isOver_prodMove S a cr g U Y hY).comp (isOver_prodMap S g hY hY' f f')
  rw [Category.comp_id] at h1
  rw [Category.id_comp] at h2
  exact h1.unique (a g) h2

/-- The tensor comparison at two products. -/
@[reassoc]
theorem μIso_map_prodMove (g : G) (h : S.grading.component 1 (Y ⊗ Y')) :
    (Crossing.μIso a cr g (prodObj S U Y hY) (prodObj S U' Y' hY')).hom ≫
        (Crossing.functor a cr g).map (prodMerge S U U' hY hY' h).hom ≫
          (prodMove S a cr g (U ⊗ U') (Y ⊗ Y') h).hom =
      ((prodMove S a cr g U Y hY).hom ⊗ₘ (prodMove S a cr g U' Y' hY').hom) ≫
        (prodMerge S ((S.action.F g).obj U) ((S.action.F g).obj U') hY hY' h).hom ≫
          prodMap S h h (μ (S.action.F g) U U') (𝟙 (Y ⊗ Y')) := by
  have h1 := (Crossing.isOver_μIso a cr g (prodObj S U Y hY) (prodObj S U' Y' hY')).comp
    ((Crossing.isOver_map a cr g (prodMerge S U U' hY hY' h).hom).comp
      (isOver_prodMove S a cr g (U ⊗ U') (Y ⊗ Y') h))
  have h2 := ((isOver_prodMove S a cr g U Y hY).tensor
    (isOver_prodMove S a cr g U' Y' hY')).comp (isOver_prodMerge S U U' hY hY' g h)
  simp only [Category.id_comp, Category.comp_id, id_tensorHom_id] at h1 h2
  exact h1.unique (a g) h2

/-- The unit comparison. -/
@[reassoc]
theorem εIso_map_prodMove (g : G) (h : S.grading.component 1 (𝟙_ C)) :
    (Crossing.εIso a cr g).hom ≫ (Crossing.functor a cr g).map (prodUnit S h).hom ≫
        (prodMove S a cr g (𝟙_ C) (𝟙_ C) h).hom =
      (prodUnit S h).hom ≫ prodMap S h h (ε (S.action.F g)) (𝟙 (𝟙_ C)) := by
  have h1 := (Crossing.isOver_εIso a cr g).comp
    ((Crossing.isOver_map a cr g (prodUnit S h).hom).comp (isOver_prodMove S a cr g _ _ h))
  simp only [Category.id_comp, Category.comp_id] at h1
  exact h1.unique (a g) (isOver_prodUnit S g h)

/-- The composition isomorphism at a product. -/
@[reassoc]
theorem map_prodMove_comp (g l : G) (U : C) :
    (Crossing.functor a cr g).map (prodMove S a cr l U Y hY).hom ≫
        (prodMove S a cr g ((S.action.F l).obj U) Y hY).hom ≫
          prodMap S hY hY ((S.action.γ g l).hom.app U) (𝟙 Y) =
      (Crossing.compObjIso a cr g l (prodObj S U Y hY)).hom ≫
        (prodMove S a cr (g * l) U Y hY).hom := by
  have hg := (Crossing.isOver_map a cr g (prodMove S a cr l U Y hY).hom).comp
    (isOver_prodMove S a cr g ((S.action.F l).obj U) Y hY)
  rw [Category.comp_id] at hg
  have h1 := (Crossing.IsOver.map_comp (a g) (isOver_prodMove S a cr l U Y hY) hg).comp
    (isOver_prodComp S (a g) U Y hY)
  have h2 := (Crossing.isOver_compObjIso a cr g l (prodObj S U Y hY)).comp
    (isOver_prodMove S a cr (g * l) U Y hY)
  simp only [Category.id_comp] at h1 h2
  exact (Category.assoc _ _ _).symm.trans (h1.unique (a (g * l)) h2)

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The two braidings of a product of products, after the middle factors have swapped. -/
theorem mergeBraid {C : Type u} [Category.{v} C] [MonoidalCategory C] (U : C) {U' V Y Y' : C}
    (s : Y ⊗ U' ≅ U' ⊗ Y) (p : U ⊗ U' ⟶ V ⊗ U) (q : Y ⊗ Y' ⟶ Y' ⊗ Y) (t : Y' ⊗ U ≅ U ⊗ Y') :
    (𝟙 _ ⊗≫ U ◁ s.hom ▷ Y' ⊗≫ (p ⊗ₘ q) ⊗≫ V ◁ t.inv ▷ Y ⊗≫ 𝟙 _) ≫
        ((α_ V Y' (U ⊗ Y)).hom ≫ V ◁ ((α_ Y' U Y).inv ≫ t.hom ▷ Y ≫ (α_ U Y' Y).hom) ≫
          (α_ V U (Y' ⊗ Y)).inv) =
      ((α_ U Y (U' ⊗ Y')).hom ≫ U ◁ ((α_ Y U' Y').inv ≫ s.hom ▷ Y' ≫ (α_ U' Y Y').hom) ≫
        (α_ U U' (Y ⊗ Y')).inv) ≫ (p ⊗ₘ q) := by
  calc
    _ = 𝟙 _ ⊗≫ U ◁ s.hom ▷ Y' ⊗≫ (p ⊗ₘ q) ⊗≫ V ◁ (t.inv ≫ t.hom) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

variable [IsIdempotentComplete C]

/-- The crossed braiding of two products. -/
@[reassoc]
theorem braiding_prodMove {g : G} (hU : S.grading.component g U)
    (h : S.grading.component 1 (Y ⊗ Y')) (h' : S.grading.component 1 (Y' ⊗ Y))
    (hP : (Crossing.structure' a cr).grading.component g (prodObj S U Y hY)) :
    ((Crossing.structure' a cr).braiding g (prodObj S U Y hY) hP (prodObj S U' Y' hY')).hom ≫
        (prodMove S a cr g U' Y' hY').hom ▷ prodObj S U Y hY ≫
          (prodMerge S ((S.action.F g).obj U') U hY' hY h').hom =
      (prodMerge S U U' hY hY' h).hom ≫
        prodMap S h h' (S.braiding g U hU U').hom (S.trivialBraiding Y' hY' Y).inv := by
  refine Grading.GCentre.hom_ext ?_
  have hUY : S.grading.component g (U ⊗ Y) := by simpa using S.grading.tensor_mem hU hY
  have e1 := isOver_prodMove S a cr g U' Y' hY' (U ⊗ Y) hUY
  rw [Crossing.whiskerLeft_id_f_comp] at e1
  change ((cr g (prodObj S U' Y' hY')).e (U ⊗ Y) hUY).hom ≫
      (prodMove S a cr g U' Y' hY').hom.f ▷ (U ⊗ Y) ≫
        (prodMerge S ((S.action.F g).obj U') U hY' hY h').hom.f =
    (prodMerge S U U' hY hY' h).hom.f ≫
      ((S.braiding g U hU U').hom ⊗ₘ (S.trivialBraiding Y' hY' Y).inv)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e1)).trans ?_
  refine (congrArg (· ≫ _) (prodCrossing_e_hom S g hU hY hY' hUY)).trans ?_
  rw [prodMerge_hom_f, prodMerge_hom_f]
  exact mergeBraid U (S.trivialBraiding Y hY U') (S.braiding g U hU U').hom
    (S.trivialBraiding Y' hY' Y).inv (S.trivialBraiding Y' hY' U)

end ShortProofs.SurgeryHQFT

end
