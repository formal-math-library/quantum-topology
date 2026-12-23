import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Recognition
import Canon.Lemmas.PrTensor.Proofs.StrictModel.UnderlyingMaps

/-!
# Completions exhausted by the same cells

Let a diagram of uple Segal spaces over finite pointed sets map to one of a larger universe, and let
labelled cells exhaust the first and their images the second.  Then the completions of the fold
Segal spaces underlying the two diagrams are levelwise equivalent.

## Main results

* `PrTensor.isLevelwiseEquivalent_of_cells`
-/

universe u w v

noncomputable section

open CategoryTheory Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open HigherCat (underlyingSegal NUpleSimplicialSpace IsSymmetricMonoidalComplete)
open HigherCat.Bridge
open ComparisonTheorems.TCPresentation
open BraidedDualizability.BrTensModel (globularGamma)
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace PrTensor

variable {n : ℕ} {I : CellLabels.{u} n} {X : GammaSpace.{w} n} {Y Z : GammaSpace.{max w v} n}
  {U : UTrans X Y}

/-- Symmetric monoidal complete fold Segal spaces of two universes are levelwise equivalent when
they are the completions of the fold Segal spaces underlying two injectively fibrant diagrams of
uple Segal spaces that the same labelled cells exhaust, the second one by their images. -/
theorem isLevelwiseEquivalent_of_cells [NeZero n] (hX : IsInjectivelyFibrant X)
    (sX : ∀ m, HigherCat.IsNUpleSegal ((ofGammaSpace X).obj m)) (hY : IsInjectivelyFibrant Y)
    {c : Cells I ((globularGamma X).level 1)} (hc : (c.map (ofHom ((Functor.curry.map
      (globularInclusion X)).app (SegalGamma.mk 1)))).IsExhaustive)
    (hU : (c.map (levelTrans (compTrans (ofHom (globularInclusion X)) U) 1)).IsExhaustive)
    {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (i : ofGammaSpace X ⋙ underlyingSegal n ⟶ A) (hi : ∀ m, HigherCat.IsCompletion (i.app m))
    (hA : IsSymmetricMonoidalComplete A) (hZ : IsInjectivelyFibrant Z)
    (sZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (j : ofGammaSpace Y ⋙ underlyingSegal n ⟶ ofGammaSpace Z)
    (hj : ∀ m, HigherCat.IsCompletion (j.app m)) : IsLevelwiseEquivalent A (ofGammaSpace Z) := by
  let L {A B : GammaSpace.{w} n} (φ : A ⟶ B) := ofHom ((Functor.curry.map φ).app (SegalGamma.mk 1))
  have comp {A B C : GammaSpace.{w} n} (φ : A ⟶ B) (ψ : B ⟶ C) (c : Cells I (A.level 1)) :
      c.map (L (φ ≫ ψ)) = (c.map (L φ)).map (L ψ) := Cells.map_comp (L φ) (L ψ) c
  obtain ⟨W, hW⟩ := exists_underlyingTrans hX.kanComplex_obj sX hY hZ j hj hU
  have hW' : Labelling.IsLabelling (c.map (L (toUnderlying X))) ∅ W :=
    ⟨Cells.hasFibrantEnds (hZ.gammaLevel _) _,
      Cells.map_comp (L (toUnderlying X)) (levelTrans W 1) c ▸ hW, fun _ h ↦ h.elim⟩
  obtain ⟨D, F, hD, sD, hF, -, r, hr⟩ := hW'.exists_smallModel.{u, w, v} hZ sZ
  have kX m K : SSet.KanComplex (((ofGammaSpace X).obj m).obj K) := hX.kanComplex_obj _
  obtain ⟨B, i, hi, hB, sB, hAB⟩ := exists_fibrantCompletion sX i hi hA (𝟙 _) kX kX
    fun _ _ ↦ HigherCat.isWeakEquivalence_id _
  have sB := isSymmetricMonoidalComplete_ofGammaSpace sB
  obtain ⟨f, hf⟩ := exists_toGammaSpaceMap_eq (A := ofGammaSpace X ⋙ underlyingSegal n)
    (B := ofGammaSpace D) (F ≫ (toGammaSpaceOfGammaSpace D).inv)
  obtain ⟨E, hE, -⟩ := exists_extension_of_isCompletion (𝟙 _) i
    (fun _ _ ↦ HigherCat.isWeakEquivalence_id _) hi
    (fun m ↦ canon_isCompleteNFoldSegalSpace (sD.2 m))
    (HigherCat.Bridge.isInjectivelyFibrant_of_iso (toGammaSpaceOfGammaSpace D).symm hD) f
  have hE := mapSpace.π₀_mk_ofHom_comp_left (toUnderlying X)
    (mapSpace.π₀_mk_ofHom_comp_right hE (toGammaSpaceOfGammaSpace D).hom)
  rw [hf, Category.assoc, Iso.inv_hom_id, Category.comp_id] at hE
  have hcB : (c.map (L (fromGlobular i))).IsExhaustive :=
    .of_isStrictLabelMap (hX.gammaLevel _) (isStrictLabelMap_fromGlobular i hX hB hi) hc
  have hcD : ((c.map (L (fromGlobular i))).map (L (ofNatural E))).IsExhaustive :=
    comp (fromGlobular i) (ofNatural E) c ▸
      Cells.IsExhaustive.of_π₀_mk_eq hD hE.symm (comp (toUnderlying X) F c ▸ hF)
  have hw := hcB.isLevelwiseWeakEquivalence (hB.gammaLevel _) (hD.gammaLevel _) (sB.2 (1 : ℕ))
    (sD.2 (1 : ℕ)) hcD
  have hEw := HigherCat.isWeakEquivalence_of_isDwyerKanEquivalence sB sD (φ := E)
    (HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence (E.app (1 : ℕ))
      (fun K ↦ (sB.2 (1 : ℕ)).2.1 K.unop) (fun K ↦ (sD.2 (1 : ℕ)).2.1 K.unop) fun K ↦
        (isWeakEquivalence_iff _).1 (curry_map_ofNatural_app E 1 ▸ hw K))
  exact (isLevelwiseEquivalent_of_eqvGen (.trans _ _ _ hAB (.rel _ _ ⟨E, hEw⟩))).trans
    ((isLevelwiseEquivalent_ulift _).trans
      (isLevelwiseEquivalent_of_eqvGen (.symm _ _ (.rel _ _ ⟨r, hr⟩))))

end PrTensor
