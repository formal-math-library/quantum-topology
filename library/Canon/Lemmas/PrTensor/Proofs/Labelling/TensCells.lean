import Canon.Lemmas.PrTensor.Proofs.Labelling.SmallModel
import Canon.PrTensor.Presentation.Proofs.Model.MoritaAssembly

/-!
# Cells of tensor categories as labelled cells

The cells of tensor categories, bimodule categories and their cocontinuous functors in a diagram of
spaces are labelled cells of its space over one point.  They exhaust this space when they do so as
labelled cells.  The anchored vertices of a diagram are globular, and so are cells in them.

## Main definitions and results

* `PrTensor.Labelling.tensLabels`, `PrTensor.Labelling.ofTens`: the cells as labelled cells.
* `PrTensor.Labelling.isExhaustive_of_ofTens`: they exhaust the space.
* `PrTensor.Labelling.toGlobular`: the anchored vertices as globular ones.
-/

universe u w

noncomputable section

open CategoryTheory Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open ComparisonTheorems.TCPresentation (CellLabels Cells ofHom)
open BraidedDualizability.BrTensModel
open BraidedDualizability.TensModel (TensCells)

/-- The images of cells along two maps are those along the composite. -/
theorem BraidedDualizability.TensModel.TensCells.map_map {k : Type u} [Field k]
    {X Y Z : GammaSpace.{u + 1} 3} (A : TensCells k X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (A.map f).map g = A.map (f ≫ g) :=
  ext_vertices (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

namespace PrTensor.Labelling

section Labels

variable (k : Type u) [Field k]

/-- Tensor categories, their bimodule categories, the cocontinuous functors of these and the
transformations of these as labels. -/
def tensLabels : CellLabels.{u + 2} 3 :=
  .cons (TensCat k) fun C D ↦ .cons (BimodCatB C D) fun M N ↦
    .cons (ULift.{u + 2} (M ⟶ N)) fun F G ↦ .last (ULift.{u + 2} (F.down ⟶ G.down))

variable {k} {X Y : GammaSpace.{u + 1} 3}

/-- Cells of tensor categories as labelled cells. -/
def ofTens (A : TensCells k X) : Cells (tensLabels k) (X.level 1) :=
  ⟨A.obj, fun _ _ ↦ ⟨fun M ↦ A.bimodule M, fun _ _ ↦
    ⟨fun F ↦ A.functor F.down, fun _ _ t ↦ A.transformation t.down⟩⟩⟩

/-- The images of cells of tensor categories as labelled cells. -/
theorem ofTens_map (F : X ⟶ Y) (A : TensCells k X) :
    ofTens (A.map F) = (ofTens A).map (ofHom ((Functor.curry.map F).app (SegalGamma.mk 1))) :=
  (rfl)

/-- Cells of tensor categories exhaust a space when they do so as labelled cells. -/
theorem isExhaustive_of_ofTens {A : TensCells k X} (h : (ofTens A).IsExhaustive) :
    A.IsExhaustive := by
  refine ⟨h.1, fun C D ↦ (h.2 C D).1, fun {C D} M N c ↦ ?_, fun {C D M N} F G ↦ ?_,
    fun {C D M N F G} t ↦ ((((h.2 C D).2 M N).2 ⟨F⟩ ⟨G⟩).2 ⟨t⟩)⟩
  · obtain ⟨F, hF⟩ := ((h.2 C D).2 M N).1 c
    exact ⟨F.down, hF⟩
  · exact (((h.2 C D).2 M N).2 ⟨F⟩ ⟨G⟩).1.comp Equiv.ulift.symm.bijective

end Labels

section Globular

/-- The anchored vertices of a diagram are in the globular part of the diagram that they form. -/
def toGlobular (X : GammaSpace.{w} 3) : X.anchored ⟶ globularGamma X.anchored where
  app p :=
    { app d := ↾fun x ↦ ⟨x, ComparisonTheorems.TCPresentation.app_mem_globularSubcomplex
        (ofHom (𝟙 X.anchored)) p x⟩ }

variable {k : Type u} [Field k] {X : GammaSpace.{u + 1} 3}

/-- The images of the cells in the globular part are the given cells. -/
theorem map_ofTens_toGlobular (A : TensCells k X.anchored) :
    (ofTens (A.map (toGlobular X))).map (ofHom ((Functor.curry.map
      (globularInclusion X.anchored)).app (SegalGamma.mk 1))) = ofTens A :=
  (rfl)

end Globular

end PrTensor.Labelling
