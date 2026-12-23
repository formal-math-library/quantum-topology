import Canon.Lemmas.GaussDiagram.Renumbering
import Canon.Lemmas.Virtual.GaussDiagramMap
import Canon.Lemmas.Virtual.SurfaceMap
import Canon.Virtual.GaussDiagramOf

/-!
# The Gauss diagram of a link in a thickened surface

The Gauss diagram of a link with a regular projection is unique up to the numbering of its arrows,
and for a link over a plane diagram it is the Gauss diagram of this plane diagram.

* `Virtual.SurfaceLink.exists_forall_hasGaussDiagram_iff`: existence and uniqueness.
* `Virtual.SurfaceLink.hasGaussDiagram_iff_planeDiagram`: plane diagrams.
-/

open scoped Manifold

namespace Virtual.SurfaceLink

/-- **A link with a regular projection has one Gauss diagram, up to the numbering of arrows.** -/
theorem exists_forall_hasGaussDiagram_iff {P : SurfaceLink} (h : P.IsRegular) :
    ∃ G : GaussDiagramB P.n, ∀ G', P.HasGaussDiagram G' ↔ ∃ σ : Fin G.arrows ≃ Fin G'.arrows,
      (∀ i, (G.circle i).map (Prod.map σ id) = G'.circle i) ∧ ∀ a, G.sign a = G'.sign (σ a) := by
  obtain ⟨G, hG⟩ := h.exists_hasGaussDiagram
  exact ⟨G, fun G' => (and_iff_right h).trans (hG.2.iff_exists_equiv G')⟩

/-- **The Gauss diagram of a link over a plane diagram is that of the plane diagram.** An injective
map `φ` of the plane diagram `D` into the surface, which preserves the orientation, carries its
curves to the projection of the link, and at every double point the overcrossing branch is the
higher one. -/
theorem hasGaussDiagram_iff_planeDiagram {n : ℕ} (D : Diagram.PlaneDiagram n) (P : SurfaceLink)
    (h : n = P.n) (φ : EuclideanSpace ℝ (Fin 2) → P.S)
    (hinj : ∀ i j s t, φ (D i s) = φ (D j t) → D i s = D j t)
    (ho : ∀ i t, (Manifold.Orientation.euclidean 2).PreservesAt P.orientation φ (D i t))
    (hproj : ∀ i t, P.proj (Fin.cast h i) t = φ (D i t))
    (hover : ∀ i j s t, D i s = D j t → ¬ Diagram.SameParam i j s t →
      (D.IsOver i s ↔ P.height (Fin.cast h j) t < P.height (Fin.cast h i) s))
    (G : GaussDiagramB n) : P.HasGaussDiagram (h ▸ G) ↔ D.HasGaussDiagram G :=
  gaussDiagram_iff_of_planeDiagram D P h φ hinj ho hproj hover G

end Virtual.SurfaceLink
