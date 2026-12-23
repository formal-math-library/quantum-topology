/-
The data of composites of morphisms between words.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.GluingDatum
import Canon.Lemmas.OpenClosedTFT.Marked.WordData

/-!
# The data of composites of morphisms between words

A contraction of the data of two composable morphisms along the letters of the middle word is a
datum of their composite.

## Main results

* `OpenClosedWord.HasData.comp`.
-/

open CategoryTheory OpenClosedTFT
open OpenClosedTFT.SurfaceDatum (middleSwap)

noncomputable section

namespace OpenClosedWord

/-- **The datum of a composite** is the contraction of the two data along the middle word. -/
theorem HasData.comp {l m n : OpenClosedWord} {f : l ⟶ m} {g : m ⟶ n}
    {d : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)}
    {e : SurfaceDatum.{0, 0, 0} (HomCircles m n) (HomIntervals m n)}
    {k : SurfaceDatum.{0, 0, 0} (HomCircles l n) (HomIntervals l n)}
    (hf : HasData f d) (hg : HasData g e)
    (h : (d.disjointUnion e).IsContraction k (middleSwap _ _ _) (middleSwap _ _ _)
      (Sum.map Sum.inl Sum.inr) (Sum.map Sum.inl Sum.inr)) :
    HasData (f ≫ g) k := by
  obtain ⟨W₁, h₁, hd⟩ := hf
  obtain ⟨W₂, h₂, he⟩ := hg
  have hglue := OpenClosedBordism.isGluing_glue W₁ W₂
  refine ⟨OpenClosedBordism.glue W₁ W₂, ?_, ?_⟩
  · rw [Functor.map_comp, h₁, h₂]
    exact OpenClosedBordism.Hom.mk_comp_mk hglue
  · exact MarkedSurface.hasDatum_of_isGluing hglue hd he h

end OpenClosedWord
