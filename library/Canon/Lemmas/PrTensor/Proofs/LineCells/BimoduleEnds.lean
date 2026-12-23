/-
Presentable bimodule categories with prescribed ends.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleEnds
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.UnitCells
import Canon.Lemmas.PrTensor.Proofs.GridCells.UnitTransformations
import Canon.Lemmas.PrTensor.Proofs.LineCells.BimoduleExtension
import Canon.Lemmas.PrTensor.Proofs.LineReadings.LevelTransformations
import Canon.PrTensor.Presentation.Proofs.Model.CellFunctorEnds

/-!
# Bimodule categories with prescribed ends

A diagram of families of locally presentable categories whose ends are the diagrams of two tensor
categories and which is equivalent to the diagram of a bimodule category is equivalent to the
diagram of one over these two tensor categories, by a transformation that is an identity at the
ends.

## Main results

* `PrTensor.exists_bimodule_of_ends`
-/

universe w

noncomputable section

open CategoryTheory Simplicial SSet InfinityCat Bicategory
open BraidedDualizability.TensModel BraidedDualizability.TensModel.TensorCatBimodule
open ComparisonTheorems.TCPresentation.Points (chainPlaces)
open ComparisonTheorems.TCPresentation (Diagrams chainPair chainShape chainVertex endMap endMap_injective
  exists_trans_of_restrictions functor_obj_heq)
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictMap restrictFunctor isoApp)
open Supplements (HasInverse)

namespace PrTensor

variable {k : Type w} [Field k]

section End

variable {A B : Diagrams (chainShape.{w + 2} 0) (PrOp2.{w} k)} {L L' : LevelData k 1 (Fin (0 + 1))}

/-- The end of an equivalence between diagrams is the transformation of a morphism of level
diagrams. -/
theorem exists_levelHom_of_end (hL : L.IsMoritaLevel) (h : L.HasCanonicalUnits)
    (h' : L'.HasCanonicalUnits) (hA : A = levelDiagram (chainPlaces.{w + 2} 0) L)
    (hB : B = levelDiagram (chainPlaces.{w + 2} 0) L') {σ : A ⟶ B}
    (hσ : KeepsIndices σ) (hσ' : ∀ s, HasInverse (σ.app s)) :
    ∃ F : LevelHom L L', ∀ {B' : Diagrams (chainShape.{w + 2} 0) (PrOp2.{w} k)}
      (hB' : B' = levelDiagram (chainPlaces.{w + 2} 0) L') {τ : A ⟶ B'} {G : LevelHom L L'},
        τ ≍ (levelTrans (chainPlaces.{w + 2} 0) L L').obj G → Nonempty (G ≅ F) →
          Nonempty (τ ≫ eqToHom (hB'.trans hB.symm) ≅ σ) := by
  subst hA hB
  obtain ⟨F, ⟨u⟩⟩ := exists_levelTrans_iso hL h h' hσ fun _ => isEquivalence_of_hasInverse (hσ' _)
  refine ⟨F, fun {B'} hB' {τ G} hτ ⟨v⟩ => ?_⟩
  subst hB'
  cases eq_of_heq hτ
  exact ⟨ρ_ _ ≪≫ (levelTrans (chainPlaces.{w + 2} 0) L L').mapIso v ≪≫ u⟩

end End

section Restriction

variable {L L' : LevelData k 1 (Fin (1 + 1))} (i : Fin 2)

/-- The transformations of equal morphisms of level diagrams. -/
theorem levelTrans_obj_heq {L L' M M' : LevelData k 1 (Fin (0 + 1))} (h : L = M) (h' : L' = M')
    {F : LevelHom L L'} {G : LevelHom M M'} (hF : F ≍ G) :
    (levelTrans (chainPlaces.{w + 2} 0) L L').obj F ≍
      (levelTrans (chainPlaces.{w + 2} 0) M M').obj G := by
  subst h h' hF
  rfl

/-- The ends of the transformation of a morphism of level diagrams on an edge. -/
theorem restrictMap_endMap_heq (F : LevelHom L L') {A A' : LevelData k 1 (Fin (0 + 1))}
    (h : L.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom = A)
    (h' : L'.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom = A')
    {G : LevelHom A A'} (hG : F.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom ≍ G) :
    restrictMap (endMap i) ((levelTrans (chainPlaces.{w + 2} 1) L L').obj F) ≍
      (levelTrans (chainPlaces.{w + 2} 0) A A').obj G :=
  (heq_of_eq (Functor.congr_obj (levelTrans_comp_restrictFunctor (SimplexCategory.δ i) L L')
    F)).trans ((functor_obj_heq (restrictObj_chainPlaces (SimplexCategory.δ i) L)
      (restrictObj_chainPlaces (SimplexCategory.δ i) L')
        (pullbackTrans_heq (SimplexCategory.δ i) L L') _).trans (levelTrans_obj_heq h h' hG))

end Restriction

section Bimodules

variable {C D C' D' : Canon.TensorCat.{w, w, w + 1} k}

/-- The source of the diagram of a bimodule category. -/
theorem restrictObj_source (M : Canon.TensorCatBimodule C D) :
    restrictObj (endMap 1) (levelDiagram (chainPlaces.{w + 2} 1) (moritaLevel M).1) =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage (TensorCat.collage C)) :=
  (restrictObj_chainPlaces (SimplexCategory.δ 1) _).trans (congrArg (levelDiagram (chainPlaces 0))
    (congrArg Subtype.val (moritaLevel_pullback_source (M := M))))

/-- The target of the diagram of a bimodule category. -/
theorem restrictObj_target (M : Canon.TensorCatBimodule C D) :
    restrictObj (endMap 0) (levelDiagram (chainPlaces.{w + 2} 1) (moritaLevel M).1) =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage (TensorCat.collage D)) :=
  (restrictObj_chainPlaces (SimplexCategory.δ 0) _).trans (congrArg (levelDiagram (chainPlaces 0))
    (congrArg Subtype.val (moritaLevel_pullback_target (M := M))))

/-- **Bimodule categories with prescribed ends.** A diagram whose ends are the diagrams of two
presentable tensor categories and which is equivalent to that of a bimodule category is equivalent
to the diagram of one over these tensor categories, by a transformation that is an identity at the
ends. -/
theorem exists_bimodule_of_ends (M : Canon.TensorCatBimodule C D)
    {X : Diagrams (chainShape.{w + 2} 1) (PrOp2.{w} k)}
    (h₁ : restrictObj (endMap 1) X =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage (TensorCat.collage C')))
    (h₀ : restrictObj (endMap 0) X =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage (TensorCat.collage D')))
    {σ : levelDiagram (chainPlaces 1) (moritaLevel M).1 ⟶ X} (hσ : KeepsIndices σ)
    (hσ' : ∀ s, HasInverse (σ.app s)) :
    ∃ (N : Canon.TensorCatBimodule C' D')
      (τ : levelDiagram (chainPlaces 1) (moritaLevel N).1 ⟶ X), KeepsIndices τ ∧
        (∀ s, HasInverse (τ.app s)) ∧ ∀ i, ∃ h, restrictMap (endMap i) τ = eqToHom h := by
  have h (S : Canon.TensorCat.{w, w, w + 1} k) :=
    (moritaCondition.ofCollage (TensorCat.collage S) (TensorCat.isMoritaDiagram_collage S)).2
  obtain ⟨e₁, H₁⟩ := exists_levelHom_of_end (h C).1 (h C).2 (h C').2 (restrictObj_source M) h₁
    (σ := restrictMap (endMap 1) σ) (fun _ => hσ _) fun _ => hσ' _
  obtain ⟨e₀, H₀⟩ := exists_levelHom_of_end (h D).1 (h D).2 (h D').2 (restrictObj_target M) h₀
    (σ := restrictMap (endMap 0) σ) (fun _ => hσ _) fun _ => hσ' _
  obtain ⟨N, F, hF, ⟨G₁, hG₁, i₁⟩, G₀, hG₀, i₀⟩ := exists_levelHom_of_ends M e₁ e₀
  have hN : ∀ i, restrictObj (endMap i) (levelDiagram (chainPlaces 1) (moritaLevel N).1) =
      restrictObj (endMap i) X :=
    Fin.forall_fin_two.2
      ⟨(restrictObj_target N).trans h₀.symm, (restrictObj_source N).trans h₁.symm⟩
  let φ := (levelTrans (chainPlaces.{w + 2} 1) (moritaLevel M).1 (moritaLevel N).1).obj F
  have hφ : ∀ i, Nonempty (restrictMap (endMap i) φ ≫ eqToHom (hN i) ≅ restrictMap (endMap i) σ) :=
    Fin.forall_fin_two.2
      ⟨H₀ (restrictObj_target N) (restrictMap_endMap_heq 0 F
        (congrArg Subtype.val (moritaLevel_pullback_target (M := M)))
          (congrArg Subtype.val (moritaLevel_pullback_target (M := N))) hG₀) i₀,
      H₁ (restrictObj_source N) (restrictMap_endMap_heq 1 F
        (congrArg Subtype.val (moritaLevel_pullback_source (M := M)))
          (congrArg Subtype.val (moritaLevel_pullback_source (M := N))) hG₁) i₁⟩
  let ψ := (levelTrans (chainPlaces.{w + 2} 1) (moritaLevel N).1 (moritaLevel M).1).obj F.inverse
  let u : ψ ≫ φ ≅ 𝟙 _ :=
    levelTransComp (chainPlaces 1) F.inverseComp ≪≫ eqToIso (levelTrans_id _ _)
  let u' : φ ≫ ψ ≅ 𝟙 _ :=
    levelTransComp (chainPlaces 1) F.compInverse ≪≫ eqToIso (levelTrans_id _ _)
  obtain ⟨τ, v, hτ⟩ := exists_trans_of_restrictions endMap endMap_injective u hN hφ
  exact ⟨N, τ, ((keepsIndices_levelTrans _ _).comp hσ).of_iso v, fun s =>
    AlgebraPoints.hasInverse_of_iso (isoApp v s)
      (HasInverse.comp ⟨φ.app s, ⟨isoApp u s⟩, ⟨isoApp u' s⟩⟩ (hσ' s)), fun i => ⟨hN i, hτ i⟩⟩

end Bimodules

end PrTensor
