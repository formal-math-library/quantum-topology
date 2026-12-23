/-
The contact element is the one of Honda, Kazez and Matić.
-/
import Canon.Lemmas.HeegaardFloer.IsotopicCarried
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ContactDiagrams
import Canon.Lemmas.StatementNotions.ContactElement.Proofs.BookBasis
import Canon.Lemmas.StatementNotions.ContactElement.Proofs.MovedAbstractBook

/-!
# The contact element of Honda, Kazez and Matić

Honda, Kazez and Matić describe the contact element by an abstract open book `(S, h)`, a basis of
arcs of `S` and small pushes of them.  The contact element is the one that they describe, for every
contact structure on a closed connected manifold, every open book and every basis.

## Main results

* `StatementNotions.AbstractOpenBook.isContactElement_iff`
-/

open FloerAnalysis HeegaardFloer Manifold3 Set
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace StatementNotions.AbstractOpenBook

/-- **Diagrams of abstract open books exist.**  Every positive contact structure has a diagram of an
abstract open book and a basis of arcs with the basepoint `w`. -/
theorem exists_isDiagram {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) (w : M) :
    ∃ (B : AbstractOpenBook) (D : AnalyticDiagram (-o)) (x : D.Generator),
      D.inclusion D.basepoint = w ∧ B.IsDiagram o α D x := by
  obtain ⟨B, hB⟩ := ContactOpenBook.exists_supportingOpenBook hα
  obtain ⟨B, D, x, hx⟩ := exists_isDiagram_of_isSupportingOpenBook hB
  obtain ⟨φ, hφ, -, hφo, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (mem_univ (D.inclusion D.basepoint))
    (mem_univ w)
  obtain ⟨ψ, hψ, h0, h1⟩ := hφi.exists_family
  have hi : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ :=
    ⟨hψ, Diffeomorph.ext h0, univ, isCompact_univ, fun _ _ h => (h (mem_univ _)).elim⟩
  obtain rfl : ψ 1 = φ := Diffeomorph.ext h1
  exact ⟨B, pushforwardDiagram D (ψ 1) (hφo (-o)), x, hφ, hx.pushforwardDiagram hi (hφo (-o))⟩

/-- **The contact element is that of Honda, Kazez and Matić.**  For a positive contact form `α` on a
closed connected manifold, the element `c` is the contact element exactly when it is the class of
the generator that Honda, Kazez and Matić attach to an abstract open book, a basis of arcs and small
pushes of them. -/
theorem isContactElement_iff {X : BasedThreeManifold}
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm X.orientation α)
    {c : ⨁ s, FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat s} :
    AbstractOpenBook.IsContactElement X α c ↔ StatementNotions.IsContactElement X α c := by
  refine ⟨fun h => h.isContactElement, fun hc => ?_⟩
  obtain ⟨c₀, hc₀, -⟩ := FurtherProofs.ContactClass.exists_isContactElement hα
    (FurtherProofs.ContactClass.hasCarriedDiagrams X.orientation X.basepoint α)
  obtain ⟨B, D, x, hw, hx⟩ := exists_isDiagram hα X.basepoint
  obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators' D x
  obtain ⟨n, rfl⟩ := FurtherProofs.ContactClass.exists_vertex_eq hx.isContactDiagram hw s
  obtain ⟨h, hh, -⟩ := FloerTheory.ContactClass.existsUnique_isGeneratorClass n x hx.isContactDiagram
    (FurtherProofs.ContactClass.isAdmissible_of_isContactDiagram hx.isContactDiagram) hs
  have h2 : AbstractOpenBook.IsContactElement X α _ := ⟨B, s, n, ⟨x, hs⟩, h, hx, hh, rfl⟩
  rwa [(hc₀ c).1 hc, ← (hc₀ _).1 h2.isContactElement]

end StatementNotions.AbstractOpenBook
