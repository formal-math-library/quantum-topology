/-
Embeddings of product shape at a seam as geometries of the seam.
-/
import Canon.Lemmas.StatementNotions.SeamAgreement.SeamGeometry
import Canon.StatementNotions.SeamAgreement

/-!
# Embeddings of product shape at a seam

An embedding of a glued manifold that has product shape at the seam gives a geometry of the seam.

## Main results

* `StatementNotions.HasProductShape.exists_isSeamGeometry`: the geometry.
-/

open scoped Manifold
open BVBFV QuantisationTheory.BVBFV

namespace StatementNotions

/-- **An embedding of product shape gives a geometry of the seam.** -/
theorem HasProductShape.exists_isSeamGeometry {n N : ℕ} {P₁ P₂ P : PolarisedManifold n}
    {G : BoundaryGluing P₁ P₂ P} {e : P.M → EuclideanSpace ℝ (Fin N)} {r : P.M → P.M}
    [Nonempty G.S] (h : HasProductShape G e r) :
    ∃ (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N) (es : P.M → EuclideanSpace ℝ (Fin N))
      (t : P.M → ℝ) (ν : EuclideanSpace ℝ (Fin N)) (W : Set P.M) (p : P.M → G.S),
      A.e = e ∧ IsSeamGeometry G A es t ν r W p := by
  obtain ⟨he, hinj, hde, ν, hν, hν0, hnear, hside⟩ := h
  obtain ⟨A, es, t, W, p, hA⟩ :=
    exists_isSeamGeometry_of_embedding he hinj hde hν hν0 hnear hside
  exact ⟨A, es, t, ν, W, p, hA⟩

end StatementNotions
