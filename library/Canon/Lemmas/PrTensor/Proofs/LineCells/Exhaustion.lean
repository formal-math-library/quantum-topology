/-
The cells of presentable tensor categories exhaust the algebras in Pr.
-/
import Canon.Lemmas.PrTensor.Proofs.Labelling.TensCells
import Canon.Lemmas.PrTensor.Proofs.LineCells.HighCells
import Canon.Lemmas.PrTensor.Proofs.LineCells.LowCells
import Canon.Lemmas.PrTensor.Proofs.LineCells.StringImages

/-!
# Presentable tensor categories exhaust the algebras in `Pr`

The objects of the Morita category of algebras in the 2-category of finite families of locally
presentable linear categories are presentable tensor categories, the 1-morphisms bimodule
categories, the 2-morphisms cocontinuous bimodule functors and the 3-morphisms transformations of
these, each in its own component.

## Main results

* `PrTensor.surjective_functor_image`: the 2-morphisms.
* `PrTensor.bijective_transformation_image`: the 3-morphisms.
* `PrTensor.isExhaustive_strings`: all four kinds of cells.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite InfinityCat HigherCat HigherCat.Bridge
open Canon.MultiSimplicialSpace
open BraidedDualizability.TensModel
open BraidedDualizability.BrTensModel.Small (UTrans)
open BraidedDualizability.BrTensModel.Universe.GammaSpace (anchored)
open ComparisonTheorems.TCPresentation hiding levelTrans KeepsIndices
open Canon.Bridge.PrTensorCells
open CobordismLow.DualLink (IsComponentInclusion)
open PrTensor.AlgebraPoints hiding pointDiagram

namespace PrTensor

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) 1}
  (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)

section

variable {x y : ((toGammaSpace Y).level 1).Object} {f g : (Hom x y).Object} {F G : (Hom f g).Object}

include hι

/-- The components of the spaces of 3-morphisms are contractible. -/
theorem isWeakEquivalence_component (t : (Hom F G).Object) : Canon.IsWeakEquivalence
    (Limits.terminal.from (Canon.componentsSubcomplex _ {SSet.π₀.mk t} : SSet)) :=
  Supplements.isWeakEquivalence_component
    (((CellSpace.refl ((toGammaSpace Y).level 1)).hom x y).exists_eq_const (homFrame x y)
      (j := levelPoint ι) (fun K => have := (hι (1 : ℕ) K.unop).1; mono_comp _ _) F G) t

end

variable {U : UTrans (anchored (normalStrings k).stringSpace) (toGammaSpace Y)}
  (hU : WritesStrings ι U)

include hι hU

section

variable {C D : TensCat k} {M N : BimodCatB C D}

/-- The images of bimodule functors reach every component of 2-morphisms. -/
theorem surjective_functor_image : Function.Surjective fun F : M ⟶ N => SSet.π₀.mk
    (onObject (strictHom (strictHom (ComparisonTheorems.TCPresentation.levelTrans U 1) _ _) _ _)
      ((normalStringCellData k).cells.anchor.functor F)) := fun z => by
  have hj (K) : IsComponentInclusion ((toGammaSpaceLevel Y (1 : ℕ)).hom.app K) := .of_isIso _
  obtain ⟨z, rfl⟩ := z.mk_surjective
  obtain ⟨F, hF⟩ := exists_functor_of_morphism hι
    ((CellSpace.refl ((toGammaSpace Y).level 1)).hom _ _) (homFrame _ _) hj
      (bimoduleDiagram_image hU M) (bimoduleDiagram_image hU N) z
  exact ⟨F, hF _ (morphismDiagram_image hU F)⟩

/-- The images of bimodule transformations are the components of the space of 3-morphisms. -/
theorem bijective_transformation_image {F G : M ⟶ N} : Function.Bijective fun t : F ⟶ G =>
    SSet.π₀.mk (onObject (strictHom (strictHom (strictHom
      (ComparisonTheorems.TCPresentation.levelTrans U 1) _ _) _ _) _ _)
        ((normalStringCellData k).cells.anchor.transformation t)) :=
  bijective_transformation hι ((CellSpace.refl ((toGammaSpace Y).level 1)).hom _ _) (homFrame _ _)
    (j := (toGammaSpaceLevel Y (1 : ℕ)).hom) (fun _ => inferInstance) (morphismDiagram_image hU F)
      (morphismDiagram_image hU G) (topDiagram_image hU)

end

/-- **The cells of presentable tensor categories exhaust the algebras in `Pr`.** -/
theorem isExhaustive_strings : ((Labelling.ofTens (normalStringCellData k).cells.anchor).map
    (ComparisonTheorems.TCPresentation.levelTrans U 1)).IsExhaustive := by
  have hj (K) : IsComponentInclusion ((toGammaSpaceLevel Y (1 : ℕ)).hom.app K) := .of_isIso _
  refine ⟨fun z => ?_, fun C D => ⟨fun z => ?_, fun M N =>
    ⟨(surjective_functor_image hι hU).comp Equiv.ulift.surjective, fun F G =>
      ⟨(bijective_transformation_image hι hU).comp Equiv.ulift.bijective, fun _ =>
        isWeakEquivalence_component hι _⟩⟩⟩⟩
  · obtain ⟨z, rfl⟩ := z.mk_surjective
    obtain ⟨C, hC⟩ := exists_tensorCat_of_object hι hj z
    exact ⟨tensBack C, hC _ (tensorDiagram_image hU (tensBack C))⟩
  · obtain ⟨z, rfl⟩ := z.mk_surjective
    have h {C D : Canon.TensorCat.{w, w, w + 1} k} (M : Canon.TensorCatBimodule C D) :=
      bimoduleDiagram_image hU (C := tensBack C) (D := tensBack D) (bimodBack M)
    obtain ⟨M, hM⟩ := exists_bimodule_of_morphism hι hj (fun M => ⟨_, _, _, h M⟩)
      (tensorDiagram_image hU C) (tensorDiagram_image hU D) z
    exact ⟨bimodBack M, hM _ (bimoduleDiagram_image hU (bimodBack M))⟩

end PrTensor
