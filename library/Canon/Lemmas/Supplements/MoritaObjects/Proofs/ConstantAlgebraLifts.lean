/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.Supplements.MoritaObjects.ConstantCellLifts
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.ForgetFibration

/-!
# Pointed composite algebras over constant ones

An algebra in pointed spaces gives a diagram of spaces.  Forgetting the points it is an algebra in
spaces, with constant composite algebras of every shape.  The composite algebras in pointed spaces
over these are the lifts of the diagram to pointed spaces.

## Main definitions and results

* `Supplements.cellDiagrams`: the diagrams that composite algebras give.
* `Supplements.MoritaPair.fibreLifts`: composite algebras over constant ones, as lifts.
* `Supplements.MoritaPair.isWeakEquivalence_fibreLifts`: these are all lifts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite HigherCat
open InfinityCat InfinityFoundations
open MonoidalClosed (uncurry pre)

noncomputable section

namespace Supplements

variable {V V' X B : SSet.{u}} {n : ℕ}

/-- The value at `⟨1⟩` of an object of the first power. -/
abbrev unitValue (P : V ⟶ B) (n : ℕ) :
    (ihom (gammaUnder.{u}.obj (op (1 : ℕ)))).obj V ⊗ NDelta.{u} n ⟶ B :=
  fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) ≫ P

/-- Lifts of objects of the power are lifts of their values at `⟨1⟩`. -/
theorem keepsLifts_unitValue {P : V ⟶ B} {P' : V' ⟶ X} {U : V' ⟶ V} {π : X ⟶ B}
    (sq : IsPullback P' U π P) (hU : SSet.leftFibrations U) (n : ℕ) :
    KeepsLifts (unitValue P' n) ((ihom _).map U ▷ NDelta.{u} n) π (unitValue P n) := by
  refine (KeepsLifts.of_isPullback (isPullback_fst_whiskerRight _ _)).comp
    ((KeepsLifts.evalAt hU _ ?_).comp (.of_isPullback sq))
  exact SSet.yonedaEquiv_symm_zero _ ▸
    sectionArrows.leftAnodyne_vertex_of_isInitial Under.mkIdInitial

/-- The diagrams that composite algebras give. -/
def cellDiagrams {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (ι : Y ⟶ gammaAmbient V n)
    (P : V ⟶ B) :
    (NUpleSimplicialSpace.truncation n 1).obj (Y.obj (1 : ℕ)) ⟶ (shapeMaps n).obj B :=
  (NUpleSimplicialSpace.truncation n 1).map (ι.app (1 : ℕ) ≫ (algAmbient n).map (unitValue P n)) ≫
    (chainStart n).app B

variable {Y Y' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {ι : Y ⟶ gammaAmbient V n}
  {ι' : Y' ⟶ gammaAmbient V' n} {F : Y' ⟶ Y} {U : V' ⟶ V} {P : V ⟶ B} {P' : V' ⟶ X} {π : X ⟶ B}

/-- If composite algebras in `V'` are those in `V` with lifts, then lifts of cells are lifts of
diagrams. -/
theorem keepsLifts_cellDiagrams (sq : IsPullback P' U π P) (hπ : SSet.leftFibrations π)
    (h : ∀ K, IsPullback ((ι'.app (1 : ℕ)).app K) ((F.app (1 : ℕ)).app K)
      (((gammaAmbientMap U n).app (1 : ℕ)).app K) ((ι.app (1 : ℕ)).app K))
    (I : Fin n → SimplexCategory) :
    KeepsLifts ((cellDiagrams ι' P').app (op I))
      (((NUpleSimplicialSpace.truncation n 1).map (F.app (1 : ℕ))).app (op I))
      ((ihom (NDelta.over I)).map π) ((cellDiagrams ι P).app (op I)) := by
  have hU : SSet.leftFibrations U :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hπ
  exact ((KeepsLifts.of_isPullback (h _)).comp
    (((keepsLifts_unitValue sq hU n).ihom _).ihom _)).comp (keepsLifts_chainStart hπ I)

/-- The diagrams that objects give, as a family. -/
theorem familyOfMaps_cellDiagrams (P : V ⟶ B) :
    familyOfMaps ((cellDiagrams ι P).app (op (zeroIndex n))) =
      (β_ _ _).hom ≫ uncurry ((ι.app (1 : ℕ)).app _ ≫ algValue P n _) := by
  refine congrArg (fun v => (β_ _ _).hom ≫ uncurry v) ?_
  have h₁ := NatTrans.congr_app ((chainStart n).naturality (unitValue P n)) (op (zeroIndex n))
  have h₂ := (pre (NDelta.toOver.{u} (zeroIndex n))).naturality (unitValue P n)
  have key {C₁ C₂ C₃ C₄ C₅ C₆ C₇ : SSet.{u}} {a : C₁ ⟶ C₂} {b : C₂ ⟶ C₃} {c : C₃ ⟶ C₄}
      {p : C₄ ⟶ C₅} {c' : C₂ ⟶ C₆} {u₀ : C₆ ⟶ C₄} {p' : C₆ ⟶ C₇} {u₁ : C₇ ⟶ C₅}
      (h₁ : b ≫ c = c' ≫ u₀) (h₂ : u₀ ≫ p = p' ≫ u₁) :
      ((a ≫ b) ≫ c) ≫ p = a ≫ c' ≫ p' ≫ u₁ := by
    rw [Category.assoc a, h₁, Category.assoc, Category.assoc, h₂]
  exact (key h₁ h₂).trans (congrArg (_ ≫ ·) (algValue_eq P).symm)

/-- The diagrams of cells, followed by a map. -/
theorem cellDiagrams_comp_map (P : V ⟶ X) (g : X ⟶ B) :
    cellDiagrams ι P ≫ (shapeMaps n).map g = cellDiagrams ι (P ≫ g) := by
  have h : (ι.app (1 : ℕ) ≫ (algAmbient n).map (unitValue P n)) ≫ (algAmbient n).map g =
      ι.app (1 : ℕ) ≫ (algAmbient n).map (unitValue (P ≫ g) n) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((algAmbient n).map_comp (unitValue P n) g).symm)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((chainStart n).naturality g).symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (chainStart n).app B) ?_)))
  exact ((NUpleSimplicialSpace.truncation n 1).map_comp _ _).symm.trans
    (congrArg (NUpleSimplicialSpace.truncation n 1).map h)

/-- The diagrams of cells without points. -/
theorem map_comp_cellDiagrams (hF : F ≫ ι = ι' ≫ gammaAmbientMap U n) (P : V ⟶ B) :
    (NUpleSimplicialSpace.truncation n 1).map (F.app (1 : ℕ)) ≫ cellDiagrams ι P =
      cellDiagrams ι' (U ≫ P) := by
  have h : (ihom _).map U ▷ NDelta.{u} n ≫ unitValue P n = unitValue (U ≫ P) n :=
    (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P) (map_comp_evalAt U _)).trans (Category.assoc _ _ _))))
  have h₁ : F.app (1 : ℕ) ≫ ι.app (1 : ℕ) ≫ (algAmbient n).map (unitValue P n) =
      ι'.app (1 : ℕ) ≫ (algAmbient n).map (unitValue (U ≫ P) n) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (NatTrans.congr_app hF (1 : ℕ))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (((algAmbient n).map_comp _ _).symm.trans
        (congrArg (algAmbient n).map h)))))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (chainStart n).app B)
    (((NUpleSimplicialSpace.truncation n 1).map_comp _ _).symm.trans
      (congrArg (NUpleSimplicialSpace.truncation n 1).map h₁)))

namespace MoritaPair

variable (P : MoritaPair n)

/-- Composite algebras in pointed spaces over one in spaces are lifts of its diagram. -/
theorem keepsLifts_cellDiagrams (hn : 1 ≤ n) (I : Fin n → SimplexCategory) :
    KeepsLifts ((cellDiagrams P.pointedι (pullback.snd _ pointedSpacesProjection)).app (op I))
      (P.forgetCells.app (op I)) ((ihom (NDelta.over I)).map pointedSpacesProjection)
      ((cellDiagrams P.plainι SpacesTimes.memberProduct).app (op I)) :=
  Supplements.keepsLifts_cellDiagrams (IsPullback.of_hasPullback _ _).flip
    (altSlice.leftFibrations_forget _) (P.isPullback_forget hn _) I

/-- The diagrams of spaces with points are diagrams of pointed spaces. -/
theorem cellDiagrams_comp_projection :
    cellDiagrams P.pointedι
        (pullback.snd SpacesTimes.memberProduct.{0} pointedSpacesProjection.{0}) ≫
          (shapeMaps n).map pointedSpacesProjection =
      P.forgetCells ≫ cellDiagrams P.plainι SpacesTimes.memberProduct := by
  refine (cellDiagrams_comp_map _ _).trans (Eq.trans ?_ (map_comp_cellDiagrams P.forget_ι _).symm)
  exact congrArg (cellDiagrams P.pointedι) pullback.condition.symm

/-- The diagrams of algebras in pointed spaces without the points. -/
theorem familyOfMaps_forgetCells :
    familyOfMaps ((P.forgetCells ≫ cellDiagrams P.plainι SpacesTimes.memberProduct).app
      (op (zeroIndex n))) = P.values := by
  have h₁ : familyOfMaps ((cellDiagrams P.pointedι
      (PointedTimes.forget ≫ SpacesTimes.memberProduct)).app (op (zeroIndex n))) = P.values :=
    familyOfMaps_cellDiagrams (ι := P.pointedι) (PointedTimes.forget ≫ SpacesTimes.memberProduct)
  have h₂ : P.forgetCells ≫ cellDiagrams P.plainι SpacesTimes.memberProduct =
      cellDiagrams P.pointedι (PointedTimes.forget ≫ SpacesTimes.memberProduct) :=
    map_comp_cellDiagrams P.forget_ι _
  rw [h₂, h₁]

/-- Pointed composite algebras over constant ones, as lifts of the diagram of spaces that an algebra
is. -/
def fibreLifts (P : MoritaPair 3) : strictFibres P.forgetCells ⟶
    Functor.uncurry.obj (liftFamilies P.values pointedSpacesProjection.{0}) :=
  Supplements.fibreLifts P.forgetCells pointedSpacesProjection _ _ P.cellDiagrams_comp_projection
    P.familyOfMaps_forgetCells

/-- **Pointed composite algebras over the constant ones of an algebra are the lifts of its diagram
to pointed spaces.** -/
theorem isWeakEquivalence_fibreLifts (P : MoritaPair 3)
    (a : P.pointedCells.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (P.fibreLifts.app a) :=
  Supplements.isWeakEquivalence_fibreLifts _ _ _ _ _ _ a
    (P.keepsLifts_cellDiagrams (by omega) a.2.unop)

end MoritaPair

end Supplements

end
