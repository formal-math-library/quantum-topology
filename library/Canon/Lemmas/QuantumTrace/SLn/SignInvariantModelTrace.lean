/-
A sign invariant quantum trace at `n = 3` from an evaluation of the half-plane.
-/
import Canon.Lemmas.FurtherNotions.SLnTriangleMap
import Canon.Lemmas.QuantumTrace.SLn.EndWordExponent
import Canon.Lemmas.QuantumTrace.SLn.SignInvariantTrace
import Canon.Lemmas.QuantumTrace.SLn.TriangleFunctional
import Canon.Lemmas.Skein.SLnTriangle.SimpleArcImage

/-!
# A sign invariant quantum trace from an evaluation of the half-plane

The map of the model triangle given by an evaluation of the half-plane is a homogeneous triangle
map.  When the evaluation changes by the sign of the number of vertices under the change of the
sign of the parameter, so does this map, and the quantum trace assembled from it is sign invariant
on disjoint triangles.

## Main results

* `SLnTriangle.exists_signInvariant_trace_of_evaluation`: the trace.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Surface SLnSkein SLnSkein.VectorCat Skein.SLnTriangle

universe u v t

noncomputable section

namespace SLnTriangle

variable {R : Type*} [CommRing R] {σ : R →+* R} {w : Rˣ}

/-- **An evaluation of the half-plane with the sign symmetry gives a sign invariant trace.** -/
theorem exists_signInvariant_trace_of_evaluation (hw : σ (w : R) = -(w : R))
    {ε : Skein.StatedSLnSkein 3 Skein.halfPlaneOrientation R (w ^ 3) →ₗ[R] R}
    (hev : IsEvaluation ε)
    (hbal : ∀ W L G, IsEndWord W L → IsValue ε W L G → ∀ j, mat G PUnit.unit j ≠ 0 →
      ∃ c : ℤ, ∀ l, signCount (w ^ 3) (L.map Prod.snd) j l = c)
    (hε : ∀ W, σ (ε (Skein.StatedSLnSkein.mk Skein.halfPlaneOrientation R (w ^ 3) W)) =
      (-1) ^ W.vertices.ncard *
        ε (Skein.StatedSLnSkein.mk Skein.halfPlaneOrientation R (w ^ 3) W))
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀] (o : Manifold.Orientation (𝓡∂ 2) S)
      (o₁ : Manifold.Orientation (𝓡∂ 2) S₀) (a b : Set S₀) (pr : S₀ → S),
      IsEdgeGluing o₁ o a b pr →
      ∃ θ : Skein.StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] Skein.StatedSLnSkein 3 o₁ R (w ^ 3),
        Skein.StatedSLnSkein.IsSplittingHom a b pr θ) :
    ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (Skein.StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] Skein.FockGoncharovTorus R w lam 3),
      Skein.IsSLnQuantumTrace 3 w Tr ∧
      ∀ (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
        [IsManifold (𝓡∂ 2) ∞ D] (o : Manifold.Orientation (𝓡∂ 2) D)
        (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation D F E)
        (h : lam.IsSmooth (𝓡∂ 2) o),
        Function.Injective (fun p : F × Fin 3 => lam.side p.1 p.2) →
        ∀ Ψ : Skein.FockGoncharovTorus R w lam 3 →+* Skein.FockGoncharovTorus R w lam 3,
          (∀ r x, Ψ (r • x) = σ r • Ψ x) →
          (∀ a, Ψ (Skein.QuantumTorus.e w (lam.nForm 3) a) =
            ((-1 : R) ^ (lam.sideParity a).val) • Skein.QuantumTorus.e w (lam.nForm 3) a) →
          ∀ W, Ψ (Tr D o F E lam h (Skein.StatedSLnSkein.mk o R (w ^ 3) W)) =
            ((-1 : R) ^ W.vertices.ncard) •
              Tr D o F E lam h (Skein.StatedSLnSkein.mk o R (w ^ 3) W) := by
  obtain ⟨ι, hι, hband⟩ := exists_isBandModel.{u}
  have hside : Function.Injective fun p : Unit × Fin 3 =>
      ModelTriangle.triangulation.{u}.side p.1 p.2 := fun p q h => Prod.ext rfl h
  have hside' : Function.Injective (ModelTriangle.triangulation.{u}.side ()) := fun _ _ h => h
  have : T2Space ModelTriangle.{u} := ModelTriangle.triangulation.t2Space
  obtain ⟨φ, hφ⟩ := exists_algHom_triangleTorus (by decide : 2 ≤ 3) w
    ModelTriangle.triangulation.{u} hside' hι hev
  refine exists_signInvariant_trace (φ₀ := φ) hw ModelTriangle.isSmooth_triangulation
    (FurtherNotions.SLnTriangleMap.iff_hasArcValues.2
      ⟨ModelTriangle.isSmooth_triangulation, hside, fun a s t U => ?_⟩)
    (fun U nC nE c e st hp hf _ hs => ?_)
    (signInvariant_of_eq_triangleImage hw hside hι hev hε hφ) hsplit
  · rw [hφ]
    exact triangleImage_of_isSimpleArc hι hside' hband (by decide) hev a s t U
  · rw [hφ]
    exact triangleImage_mem_span hι hside' hband hev hbal U hp hf hs

end SLnTriangle

end
