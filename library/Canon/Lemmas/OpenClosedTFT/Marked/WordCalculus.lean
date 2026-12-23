/-
The calculus of the data of morphisms between words.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.Classification
import Canon.Lemmas.OpenClosedTFT.Marked.PieceMaps
import Canon.Lemmas.OpenClosedTFT.Marked.WordComp
import Canon.Lemmas.OpenClosedTFT.Marked.WordStructural
import Canon.Lemmas.OpenClosedTFT.Marked.WordUnique

/-!
# The calculus of data of morphisms between words

A morphism between words is determined by its datum; with the data of composites, tensor products
and structural morphisms, equations between morphisms become equations between data.

## Main results

* `OpenClosedWord.eq_of_hasData`: morphisms with the same datum are equal.
-/

open CategoryTheory OpenClosedTFT

noncomputable section

namespace OpenClosedWord

/-- Morphisms between words with the same datum are equal. -/
theorem eq_of_hasData {l m : OpenClosedWord} {f g : l ⟶ m}
    {d : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)} (hf : HasData f d)
    (hg : HasData g d) : f = g := by
  obtain ⟨W, hW, hd⟩ := hf
  obtain ⟨V, hV, he⟩ := hg
  apply forget.map_injective
  rw [hW, hV]
  exact OpenClosedBordism.Hom.mk_eq_mk_iff.2 (MarkedSurface.equiv_of_ofBordism (hd.equiv he))

end OpenClosedWord
