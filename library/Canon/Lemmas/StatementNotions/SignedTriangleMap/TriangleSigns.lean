/-
Transverse families over the triangle, and the signs of their triangles.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.Lemmas.FloerTheory.TriangleEdges.StepTriple
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.Links2.HolomorphicPolygon.TransverseFamily
import Canon.Lemmas.FurtherNotions.SignedEdges.RegularSigns

/-!
# Signs of the triangles of a transverse family

A coherent system of orientations gives a sign to every holomorphic triangle of index zero when the
moduli spaces of the family of almost complex structures over the triangle are cut out
transversally.  So the signed count of a change of circles leaves no triangle out.

## Main results

* `StatementNotions.exists_hasTriangleSign_of_isTransverse`: the signs.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation nearlySymmetricFor triangleFamilies)
open FloerTheory.TriangleEdges (triple tripleData)
open Published2.HolomorphicPolygon (IsTransverse)
open Published2.Links.HolomorphicPolygon (isTransverse_iff_hasRegularTriangles)
open Published2.WhitneyPolygon (triangleVertices)

noncomputable section

namespace StatementNotions

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} (σ : TripleData D)
  (hd : 0 < D.genus + 1 - 1) {i j l : Fin 3} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : (triple σ hd).PathOn} (hab : Jab ∈ nearlySymmetricFor σ.nearDiagonal σ.metric)
  (hbc : Jbc ∈ nearlySymmetricFor σ.nearDiagonal σ.metric)
  (hac : Jac ∈ nearlySymmetricFor σ.nearDiagonal σ.metric)
  {𝒥ab 𝒥bc 𝒥ac : Set (triple σ hd).PathOn}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ (triple σ hd).curve i))
    (torus (range ∘ (triple σ hd).curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ (triple σ hd).curve j))
    (torus (range ∘ (triple σ hd).curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ (triple σ hd).curve i))
    (torus (range ∘ (triple σ hd).curve l))}
  {G : Set ((triple σ hd).Generator i j)}
  (τ : TriangleOrientation oab obc oac Jab Jbc Jac (triangleFamilies
    (range ∘ (triple σ hd).curve i) (range ∘ (triple σ hd).curve j) (range ∘ (triple σ hd).curve l)
    σ.marked σ.nearDiagonal σ.metric Jab Jbc Jac) G)
  {K : (triple σ hd).FamilyOn}
  (hK : K ∈ triangleFamilies (range ∘ (triple σ hd).curve i) (range ∘ (triple σ hd).curve j)
    (range ∘ (triple σ hd).curve l) σ.marked σ.nearDiagonal σ.metric Jab Jbc Jac)
  (hreg : IsTransverse K triangleVertices ![torus (range ∘ (triple σ hd).curve i),
    torus (range ∘ (triple σ hd).curve j), torus (range ∘ (triple σ hd).curve l)])
include hij hjl hil hab hbc hac hK hreg

/-- **Every triangle of index zero has a sign**, `1` or `-1`, for a transverse family. -/
theorem exists_hasTriangleSign_of_isTransverse {x : (triple σ hd).Generator i j}
    {y : (triple σ hd).Generator j l} {v : (triple σ hd).Generator i l}
    {ψ : (triple σ hd).TriClass x y v}
    (hψ : IsTriangleIndex (range ∘ (triple σ hd).curve i) (range ∘ (triple σ hd).curve j)
      (range ∘ (triple σ hd).curve l) ψ 0)
    {u : C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K ψ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ τ.HasTriangleSign K ψ u ε ∧ τ.triangleSign K ψ u = ε := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨T, hfam⟩ := id hK
  exact FurtherNotions.SignedEdges.exists_hasTriangleSign_of_regular (tripleData σ hd) hij hjl hil
    (p := 4) (by norm_num) (by norm_num) hab hbc hac hfam τ hK hψ hu
    ((isTransverse_iff_hasRegularTriangles (tripleData σ hd) hij hjl hil hab hbc hac hfam (p := 4)
      (by norm_num) (by norm_num)).1 hreg _ _ _ _ u hu)

end StatementNotions

end
