/-
Isotopic diagrams have the same skein classes.
-/
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.MixedLemmas.Skein.MovedDrawing
import Canon.Skein.DiagramSkein.Statements.DrawnClass

/-!
# The skein classes of isotopic diagrams

An isotopy of a marked surface carries the links represented by a multicurve to isotopic ones, so
the skein class of the multicurve does not change.

## Main result

* `MixedLemmas.Skein.IsSkeinClassOf.isotopicB`: isotopic diagrams have the same skein classes.
-/

open scoped Manifold ContDiff
open Set _root_.Skein

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {o : Manifold.Orientation (𝓡∂ 2) F} {R : Type*} [CommRing R]
  {A : Rˣ}

/-- Isotopic diagrams have the same skein classes. -/
theorem IsSkeinClassOf.isotopicB {x : MarkedSkeinModule o B R A} {D D' : SurfaceDiagram B}
    (h : IsSkeinClassOf x D.carrier) (hD : D.IsotopicB D') : IsSkeinClassOf x D'.carrier := by
  obtain ⟨D₀, L, hc, h0, hL, rfl⟩ := h
  obtain ⟨f, hfB, hf, hiso⟩ := hD.exists_isImage
  obtain ⟨D₁, hD₁⟩ := SurfaceDiagram.exists_isImage f hfB D₀
  have h1 := hiso D₀ D₁ hD₁
  obtain ⟨L', hL', hLL'⟩ := hL.exists_isotopicB h1
  exact ⟨D₁, L', by rw [← hD₁.1, ← hf.1, hc], h0.of_isotopic h1, hL', congrArg
    (fun q : MarkedLinkClass (𝓡∂ 2) B => Submodule.Quotient.mk (Finsupp.single q 1))
    (Quot.sound hLL').symm⟩

end MixedLemmas.Skein
