/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.Assembly
import Canon.Lemmas.QuantumTrace.SLn.TriangleFamily

/-!
# The quantum trace from an evaluation of the half-plane

A balanced evaluation of the stated skein of the half-plane gives on the model triangle a
homogeneous triangle map, so with the splitting homomorphisms it gives a quantum trace.

## Main statements

* `SLnTriangle.exists_isSLnQuantumTrace_of_isEvaluation`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set Surface SLnSkein SLnSkein.VectorCat Skein Skein.SLnTriangle

noncomputable section

universe u v t

namespace SLnTriangle

/-- **The quantum trace from an evaluation of the half-plane.**  If the nonzero entries of the
rows of the evaluation have equal signed counts of all states, the evaluation and the splitting
homomorphisms give a quantum trace. -/
theorem exists_isSLnQuantumTrace_of_isEvaluation {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (w : Rˣ) {ε : StatedSLnSkein n halfPlaneOrientation R (w ^ n) →ₗ[R] R} (hε : IsEvaluation ε)
    (hbal : ∀ W L G, IsEndWord W L → IsValue ε W L G → ∀ j, mat G PUnit.unit j ≠ 0 →
      ∃ c : ℤ, ∀ l, signCount (w ^ n) (L.map Prod.snd) j l = c)
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀] (o : Manifold.Orientation (𝓡∂ 2) S)
      (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) (a b : Set S₀) (pr : S₀ → S),
      IsEdgeGluing o₀ o a b pr →
      ∃ θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n o₀ R (w ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ) :
    ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
      IsSLnQuantumTrace n w Tr := by
  obtain ⟨φ₀, hφ, hhom⟩ := exists_homogeneous_triangleMap.{u} hn w hε hbal
  obtain ⟨Tr, hTr, -⟩ := exists_isSLnQuantumTrace (by omega)
    ModelTriangle.isSmooth_triangulation hφ hhom hsplit
  exact ⟨Tr, hTr⟩

end SLnTriangle
