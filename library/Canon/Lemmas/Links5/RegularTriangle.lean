/-
Transverse families of triangles of a multi-diagram.
-/
import Canon.Lemmas.Links2.HolomorphicPolygon.TransverseFamily
import Canon.Published5.HolomorphicTriangle

/-!
# Regular triangles

## Main results

* `Links5.hasRegularTriangles_iff`: the moduli spaces of triangles of a family of a multi-diagram
  are cut out transversally exactly when the equation in chart families is regular.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Links5

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
include Δ hij hjl hil hab hbc hac hK hp hp'

/-- **Families with regular triangles.**  The moduli spaces of a family of a multi-diagram are cut
out transversally exactly when the linearised equation is onto `L^p` in chart families along all
triangles. -/
theorem hasRegularTriangles_iff :
    Published5.HasRegularTriangles K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) ↔
      HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K :=
  Published2.Links.HolomorphicPolygon.isTransverse_iff_hasRegularTriangles Δ hij hjl hil hab hbc hac
    hK hp hp'

end Links5

end
