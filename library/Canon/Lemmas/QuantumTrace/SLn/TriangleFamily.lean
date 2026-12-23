/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.CutTraceExistence
import Canon.Lemmas.QuantumTrace.SLn.EndWordExponent
import Canon.Lemmas.QuantumTrace.SLn.TriangleMapExistence
import Canon.Lemmas.Skein.SLnCounit.HalfPlaneEvaluation
import Canon.Lemmas.Skein.SLnCounit.RowBalance
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem
import Canon.Lemmas.Surface.ModelTriangle

/-!
# Triangle maps on all triangulated surfaces at once

The model triangle has a homogeneous triangle map, and so every smoothly triangulated surface has
an algebra map to its torus which, when no two sides are glued, is the triangle map on each face.

## Main statements

* `SLnTriangle.exists_homogeneous_triangleMap`: the model triangle.
* `SLnTriangle.exists_forall_isSLnTriangleMap`: all triangulated surfaces.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set Surface SLnSkein SLnSkein.VectorCat Skein Skein.SLnTriangle
  Skein.SLnCounit

noncomputable section

universe u v t

namespace SLnTriangle

/-- **A homogeneous triangle map of the model triangle**, from a balanced evaluation of the
half-plane. -/
theorem exists_homogeneous_triangleMap {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (w : Rˣ) {ε : StatedSLnSkein n halfPlaneOrientation R (w ^ n) →ₗ[R] R} (hε : IsEvaluation ε)
    (hbal : ∀ W L G, IsEndWord W L → IsValue ε W L G → ∀ j, mat G PUnit.unit j ≠ 0 →
      ∃ c : ℤ, ∀ l, signCount (w ^ n) (L.map Prod.snd) j l = c) :
    ∃ φ₀ : StatedSLnSkein n ModelTriangle.orientation R (w ^ n) →ₐ[R]
        FockGoncharovTorus R w ModelTriangle.triangulation.{u} n,
      IsSLnTriangleMap w ModelTriangle.triangulation.{u} () φ₀ ∧ IsTriangleHomogeneous φ₀ := by
  obtain ⟨ι, hι, φ₀, hband, hmk, hφ⟩ := exists_isSLnTriangleMap.{u} hn w hε
  let τ := ModelTriangle.triangulation.{u}
  have := τ.t2Space
  have hside : Function.Injective (τ.side ()) := fun k l h => h
  refine ⟨φ₀, hφ, fun U nC nE c e s hp hf _ hs => ?_⟩
  rw [hmk U]
  exact triangleImage_mem_span hι hside hband hε hbal U hp hf hs

/-- **Triangle maps on all triangulated surfaces.**  Every smoothly triangulated surface has an
algebra map to its torus which is, when no two sides are glued, the triangle map on each face. -/
theorem exists_forall_isSLnTriangleMap {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    (w : Rˣ) (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
    [Fintype F] (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ T : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n,
      Function.Injective (fun p : F × Fin 3 => lam.side p.1 p.2) →
        ∀ f, IsSLnTriangleMap w lam f T := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, hε, hval⟩ := exists_isEvaluation (w ^ n) hn
  obtain ⟨φ₀, hφ, hhom⟩ := exists_homogeneous_triangleMap.{u} hn w hε
    (fun _ _ _ hL hG _ hj => exists_signCount_eq_of_isValue (w ^ n) hval hL hG hj)
  obtain ⟨T, χ, hχ, hT⟩ := exists_algHom_isCutTrace (by omega)
    ModelTriangle.isSmooth_triangulation hhom
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hg => (hg.existsUnique_isSLnSplittingHom hn (w ^ n)).exists)
    S o F E lam h
  exact ⟨T, fun hinj => isSLnTriangleMap_of_isCutTrace
    ModelTriangle.isSmooth_triangulation h hinj hχ hφ hT⟩

end SLnTriangle
