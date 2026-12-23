/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links2.HolomorphicPolygon.SignedTriangle
import Canon.Lemmas.Links2.HolomorphicPolygon.TransverseFamily
import Canon.Published5.HolomorphicTriangle

/-!
# Triangles with a sign are regular

A holomorphic triangle has a sign only if the linearised equation is onto there.  So the moduli
spaces of triangles of a multi-diagram are cut out transversally if all triangles have signs.

## Main results

* `Published5.hasRegularTriangles_of_hasTriangleSign`: if all triangles have signs, then all are
  regular.
-/

open Set Metric HeegaardFloer FloerAnalysis FarFloer.ContactIndependence
open Published2.HolomorphicPolygon Published2.Links
open scoped Manifold ContDiff

noncomputable section

namespace Published5

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
include Δ hij hjl hil hab hbc hac hK

/-- **If all holomorphic triangles have signs, then all are regular.** -/
theorem hasRegularTriangles_of_hasTriangleSign
    (h : ∀ (x : ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j)))
      (y : ↥(torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l)))
      (v : ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l)))
      (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (x : SymmetricProductSpace D.Surface D.d) y v),
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε) :
    HasRegularTriangles K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) := by
  intro x v u hu
  have hsmooth := HolomorphicPolygon.isSmoothlyTransverse_of_hasTriangleSign hK.1
    (fun z hz => (hK.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) o h x v u hu
  obtain ⟨x, y, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
  exact (HolomorphicPolygon.isRegular_iff_isSmoothlyRegular Δ hij hjl hil hab hbc hac hK
    (WhitneyPolygon.mem_triangleModuli
      ((WhitneyPolygon.isSmoothTriangle_iff _ _ _ K x y v u hu.2.1).2 hu))).2 hsmooth

end Published5

end
