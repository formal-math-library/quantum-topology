/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.DualFibration.RelativeNerveDiagram
import Canon.Lemmas.InfinityCat.PartlyMarked.PairReading
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FullyFaithfulChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.MovedFamilies
import Canon.Lemmas.Supplements.PresentableMorita.StrictFamilies

/-!
# Lifts to chains of strict families of infinity-categories

A functor `Φ` from a category `A` to strict diagrams of infinity-categories on the opposite of `Δ²`
gives a family of diagrams in the infinity-category of infinity-categories over the nerve of `A`.
Its fibration is equivalent to the relative nerve of the values, where the objects of a value move
strictly along the arrows.  So the lifts of the family to chains in the fibres are the chains of the
values.

* `Supplements.exists_isClassifyingEquivalence_strictCategories`: the relative nerve.
* `Supplements.areWeaklyEquivalent_chainLifts_strictCategories`: the lifts to chains.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat
open CobordismGeneral.FirstVertex (firstObject)
open CobordismProgram (AreWeaklyEquivalent)
open Export (relativeNerve)

noncomputable section

namespace Supplements

section Points

variable {A : Type (u + 1)} [Category.{u} A] {n : ℕ} (F : FamilyIndex A n ⥤ SSet.{u + 1})
  (a : (nerve A).Elements × (Fin n → SimplexCategory)ᵒᵖ)

/-- The objects of the value at the start of a shape, moved along the shape. -/
def shapePoints : ((familyShapes (nerve A) n).obj a).unop.left ⊗ (familyStart A n ⋙ F).obj a ⟶
    relativeNerve F :=
  underStart a ▷ _ ≫ coslicePoints F ((familyStart A n).obj a)

variable {a} in
/-- Moving objects along shapes is natural. -/
theorem shapePoints_naturality {b : (nerve A).Elements × (Fin n → SimplexCategory)ᵒᵖ} (f : a ⟶ b) :
    _ ◁ (familyStart A n ⋙ F).map f ≫ shapePoints F b =
      ((familyShapes (nerve A) n).map f).unop.left ▷ _ ≫ shapePoints F a := by
  unfold shapePoints
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, underStart_naturality,
    comp_whiskerRight_assoc]
  exact congrArg (_ ≫ ·) (coslicePoints_comp F ((familyStart A n).map f)).symm

/-- At the start of a shape the objects do not move. -/
theorem shapePoints_start : lift (SSet.const (shapeStart a)) (𝟙 _) ≫ shapePoints F a =
    Monadicity.valueIncl F ((familyStart A n).obj a) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans
    (coslicePoints_start F ((familyStart A n).obj a)))
  rw [lift_whiskerRight, SSet.const_comp, underStart_shapeStart]
  rfl

/-- Moving an invertible edge gives coCartesian edges. -/
theorem isCoCartesianEdge_shapePoints (hF : ∀ i, SSet.Quasicategory (F.obj i)) {S : SSet.{u + 1}}
    (e : nerve (FamilyIndex A n) ⟶ S) [IsIso e]
    (s : ((familyShapes (nerve A) n).obj a).unop.left _⦋1⦌) {x : ((familyStart A n ⋙ F).obj a) _⦋1⦌}
    (hx : InfinityCat.IsInvertibleEdge (SSet.Edge.mk' x)) :
    IsCoCartesianEdge (relativeNerve.proj F ≫ e) ((shapePoints F a).app _ (s, x)) := by
  have : SSet.Quasicategory ((familyStart A n ⋙ F).obj a) := hF ((familyStart A n).obj a)
  refine Monadicity.isCoCartesianEdge_comp_iso e (Monadicity.isCoCartesianEdge_proj hF _ ?_)
  obtain ⟨K⟩ := (isInvertibleEdge_iff_edge _).1 hx
  let c : ComposableArrows (Under ((familyStart A n).obj a)) 1 := (underStart a).app _ s
  refine SSet.JoyalHorn.nonempty_invStruct_of_edge_eq ?_ ⟨K.map (F.map (c.obj (Fin.last 1)).hom)⟩
  change _ = (F.map (𝟙 _)).app _ ((F.map _).app _ ((F.obj _).map (𝟙 _) x))
  rw [F.map_id, Functor.map_id_apply]
  rfl

/-- Equivalent fibrations have equivalent lifts to chains. -/
theorem areWeaklyEquivalent_chainLifts_of_isEquivalenceOver {W W' : SSet.{u + 1}}
    {w : W ⟶ nerve A ⊗ NDelta.{u + 1} 2} {w' : W' ⟶ nerve A ⊗ NDelta.{u + 1} 2}
    (hw : IsCoCartesianFibration w) (hw' : IsCoCartesianFibration w') {m : W ⟶ W'}
    (hm : IsEquivalenceOver w w' m) :
    AreWeaklyEquivalent (Functor.uncurry.obj (chainLifts (𝟙 _) w))
      (Functor.uncurry.obj (chainLifts (𝟙 _) w')) := by
  have : SSet.Quasicategory (NDelta.{u + 1} 2) := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory (nerve A ⊗ NDelta.{u + 1} 2 : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  have := hw.1
  have := hw'.1
  obtain ⟨h, hc, -⟩ := CatTransfer.exists_inverse_preserving hw hw' hm
  have hθ : m ≫ w' = w ≫ 𝟙 _ := h.trans (Category.comp_id w).symm
  refine .rel _ _ ⟨Functor.uncurry.map (chainLiftsAlong hθ hc), fun a => ?_⟩
  exact (isWeakEquivalence_chainAtStart (𝟙 _) a.1 a.2 hw').of_comp_right
    (chainLiftsAlong_chainAtStart hw hw' hθ hc a.1 a.2 ▸
      (isWeakEquivalence_chainAtStart (𝟙 _) a.1 a.2 hw).comp
        (isWeakEquivalence_coreMap_ihom_map (hm.isEquivalence_fibreMap _) _))

end Points

section Pairs

variable (A : Type 1) [Category.{0} A] (n : ℕ)

/-- The chains of pairs are the pairs of chains. -/
def familyIndexIso : nerve (FamilyIndex A n) ≅ (nerve A ⊗ NDelta.{1} n : SSet.{1}) where
  hom := { app d := ↾fun c =>
    let c : ComposableArrows (A × (DeltaN.{1} n)ᵒᵖ) d.unop.len :=
      (c : ComposableArrows (FamilyIndex A n) d.unop.len) ⋙ AsSmall.down
    (c ⋙ CategoryTheory.Prod.fst _ _, c ⋙ CategoryTheory.Prod.snd _ _) }
  inv := toFamilyIndex A n

/-- The pairs as a small category have the same nerve. -/
def smallPairsIso : nerve (FamilyIndex A n) ≅ (nerve (A × (DeltaN.{1} n)ᵒᵖ) : SSet.{1}) where
  hom := { app d := ↾fun c => (c : ComposableArrows (FamilyIndex A n) d.unop.len) ⋙ AsSmall.down }
  inv := { app d := ↾fun c =>
    (c : ComposableArrows (A × (DeltaN.{1} n)ᵒᵖ) d.unop.len) ⋙ AsSmall.up }

variable {A n} (Φ : A ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ CatObj.{1})

/-- The values of a strict family of infinity-categories, on the small category of pairs. -/
def pairValues : FamilyIndex A n ⥤ SSet.{1} :=
  AsSmall.down ⋙ ((𝟭 A).prod (Functor.op { obj := DeltaN.shape, map := fun f => f }) ⋙
    Functor.uncurry.obj Φ) ⋙ { obj := CatObj.carrier, map := fun f => f }

/-- The values are infinity-categories. -/
theorem quasicategory_pairValues (i : FamilyIndex A n) :
    SSet.Quasicategory ((pairValues Φ).obj i) :=
  let j : A × (DeltaN.{1} n)ᵒᵖ := AsSmall.down.obj i
  ((Φ.obj j.1).obj (op j.2.unop.shape)).toQCat.property

/-- **The relative nerve of the values** is classified by the strict family. -/
theorem exists_isClassifyingEquivalence_strictCategories :
    ∃ m, IsClassifyingEquivalence (strictCategories Φ)
      (relativeNerve.proj (pairValues Φ) ≫ (familyIndexIso A n).hom) m := by
  obtain ⟨f, hf⟩ := ComplementaryLemmas.exists_isClassifyingEquivalence_valuesAlong
    (U := (AsSmall.up : A × (DeltaN.{1} n)ᵒᵖ ⥤ FamilyIndex A n)) (pairValues Φ)
      (quasicategory_pairValues Φ) (e := (smallPairsIso A n).hom) fun _ => rfl
  have : IsIso (nerveProd A (DeltaN.{1} n)ᵒᵖ) :=
    ((familyIndexIso A n).symm ≪≫ smallPairsIso A n).isIso_hom
  obtain ⟨m, hm, -⟩ := hf.exists_partOf (ψ := strictCategories Φ)
    (J := nerveProd A (DeltaN.{1} n)ᵒᵖ) rfl (j := 𝟙 _)
    (p' := relativeNerve.proj (pairValues Φ) ≫ (familyIndexIso A n).hom) (.of_horiz_isIso ⟨rfl⟩)
  exact ⟨m, hm⟩

end Pairs

variable {A : Type 1} [Category.{0} A] (Φ : A ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CatObj.{1})

/-- The value at the start of a shape is the fibre there. -/
theorem exists_isEquivalence_shapePoints
    (a : (nerve A).Elements × (Fin 2 → SimplexCategory)ᵒᵖ) :
    ∃ J : (((firstObject A).prod (𝟭 _) ⋙ Functor.uncurry.obj Φ).obj a).carrier ⟶
      (fibre (relativeNerve.proj (pairValues Φ) ≫ (familyIndexIso A 2).hom)
        (((familyShapes (nerve A) 2).obj a).unop.hom.app _ (shapeStart a)) : SSet.{1}),
      InfinityCat.IsEquivalence J ∧ J ≫ (fibre _ _).ι =
        lift (SSet.const (shapeStart a)) (𝟙 _) ≫ shapePoints (pairValues Φ) a := by
  let i := (familyStart A 2).obj a
  have h : (familyIndexIso A 2).hom.app _ (Monadicity.objVertex i) =
      ((familyShapes (nerve A) 2).obj a).unop.hom.app _ (shapeStart a) := by
    let g : (nerve (Under i) : SSet.{1}) ⟶ nerve (FamilyIndex A 2) := nerveMap (Under.forget _)
    refine Eq.trans ?_ (congrArg ((g ≫ (familyIndexIso A 2).hom).app _)
      (underStart_shapeStart a)).symm
    exact congrArg ((familyIndexIso A 2).hom.app _) (ComposableArrows.ext₀ rfl)
  rw [← h, shapePoints_start]
  exact ⟨_, @isEquivalence_of_isIso _ _ _ (Monadicity.fibreValueIso (pairValues Φ)
    (familyIndexIso A 2).hom i).isIso_hom (quasicategory_pairValues Φ i), rfl⟩

/-- **The lifts of a strict family of infinity-categories to chains in the fibres are the chains of
the values.** -/
theorem areWeaklyEquivalent_chainLifts_strictCategories :
    AreWeaklyEquivalent (Functor.uncurry.obj (firstObject A ⋙ strictChains Φ))
      (Functor.uncurry.obj (chainLifts (𝟙 _) (catElements.proj (strictCategories Φ)))) := by
  obtain ⟨m, hw, hm⟩ := exists_isClassifyingEquivalence_strictCategories Φ
  have : SSet.Quasicategory (NDelta.{1} 2) := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory (nerve A ⊗ NDelta.{1} 2 : SSet.{1}) := quasicategory_tensorObj _ _
  have e : Functor.uncurry.obj (firstObject A ⋙ strictChains Φ) = lastSplit _ ⋙
      Functor.uncurry.obj (((firstObject A).prod (𝟭 _) ⋙ Functor.uncurry.obj Φ) ⋙
        chainsFunctor) := by
    change (firstObject A).prod (𝟭 _) ⋙ Functor.uncurry.obj (strictChains Φ) = _
    rw [strictChains, Functor.uncurry_obj_curry_obj]
    rfl
  rw [e]
  exact .trans _ _ _ (areWeaklyEquivalent_chainLifts (F := 𝟙 _) (shapePoints (pairValues Φ))
    (fun _ => rfl) (fun a s _ => isCoCartesianEdge_shapePoints _ a (quasicategory_pairValues Φ) _ s)
    (shapePoints_naturality (pairValues Φ)) hw (exists_isEquivalence_shapePoints Φ))
      (.symm _ _ (areWeaklyEquivalent_chainLifts_of_isEquivalenceOver
        (isCoCartesianFibration_catElementsProj _) hw hm))

end Supplements

end
