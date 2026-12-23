/-
Links of the 3-sphere as closures of braid words.
-/
import Canon.Homfly.SeriesExpansion
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.SphereClosure
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.LinkPoly.Mutation.Polynomials

/-!
# Braid words of links in the 3-sphere

By Alexander's theorem (`Braid.exists_isClosure_toSphere_equivalent`) every link of the 3-sphere
is a closed braid.  For every word of such a braid the closure diagram of the word is a diagram
of the link, so the HOMFLY polynomial of the link is the value there of every function on
diagrams with the skein relations.

## Main results

* `Braid.IsClosure.isDiagramOfSphere_closureDiagram`.
* `Braid.IsClosure.polynomial_eq_closureDiagram`.
-/

open scoped Manifold

namespace Braid

/-- The closure diagram of every word of a braid is a diagram of every link of the 3-sphere
equivalent to a closure of the braid. -/
theorem IsClosure.isDiagramOfSphere_closureDiagram {s m : ℕ} {w : List (Fin (s - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsClosure (BraidGroup.mk s (FreeGroup.mk w)) K) (hL : K.toSphere.Equivalent L) :
    (closureDiagram w).IsDiagramOfSphere (closureOrientation w) L := by
  obtain ⟨w₀, L₀, hw₀, hL₀, hiso₀⟩ := h
  obtain ⟨L₁, hL₁, hiso₁⟩ := IsClosedBraid.exists_isotopic_of_mk_eq hw₀ hL₀
  exact Diagram.PD.IsDiagramOfSphere.of_equivalent
    ⟨L₁, Knot.Link.isotopic_toSphere_iff.2 (hiso₀.symm.trans hiso₁), hL₁.isDiagramOf⟩ hL

open Homfly in
/-- The HOMFLY polynomial of a link equivalent to a closure of a braid is the value, at the
closure diagram of every word of the braid, of every function on diagrams with the skein
relations of the parameters `l⁻¹` and `m`. -/
theorem IsClosure.polynomial_eq_closureDiagram {s n : ℕ} {w : List (Fin (s - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n.succ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (h : IsClosure (BraidGroup.mk s (FreeGroup.mk w)) K) (hL : K.toSphere.Equivalent L)
    {F : (Σ D : Diagram.PD, D.Orientation) → LaurentPolynomial (LaurentPolynomial ℤ)}
    (hF : LinkPoly.IsHomflyPT laurentV⁻¹ (LaurentPolynomial.T 1) F) :
    polynomial L = F ⟨closureDiagram w, closureOrientation w⟩ := by
  obtain ⟨P, hP, hval⟩ :=
    exists_isHomflyPolynomial_of_isHomflyPT (LaurentPolynomial.isUnit_T 1).isRegular.left hF
  exact (congrFun (congrFun (polynomial_isHomflyPolynomial.ext hP) n) L).trans
    (hval n L ⟨closureDiagram w, closureOrientation w⟩ (h.isDiagramOfSphere_closureDiagram hL))

end Braid
