/-
A quantum trace at `n = 3` that is invariant under the change of the sign on disjoint triangles.
-/
import Canon.Lemmas.QuantumTrace.SLn.Assembly
import Canon.Lemmas.QuantumTrace.SLn.AssemblyParity
import Canon.Lemmas.QuantumTrace.SLn.SignTriangleImage

/-!
# A sign invariant quantum trace from a sign invariant triangle map

The trace assembled from a homogeneous triangle map that respects the change of the sign of the
parameter respects it on all disjoint triangles.

## Main results

* `SLnTriangle.exists_signInvariant_trace`: the trace with the invariance.
* `SLnTriangle.signInvariant_of_eq_triangleImage`: the invariance of a map given by triangle
  images.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v t

noncomputable section

namespace SLnTriangle

variable {R : Type*} [CommRing R] {σ : R →+* R} {w : Rˣ} {D₀ : Type u} [TopologicalSpace D₀]
  [ChartedSpace (EuclideanHalfSpace 2) D₀] [IsManifold (𝓡∂ 2) ∞ D₀]
  {o₀ : Manifold.Orientation (𝓡∂ 2) D₀} {τ₀ : IdealTriangulation D₀ Unit (Fin 3)}
  {φ₀ : Skein.StatedSLnSkein 3 o₀ R (w ^ 3) →ₐ[R] Skein.FockGoncharovTorus R w τ₀ 3}

/-- **A map given by the triangle images is sign invariant.** -/
theorem signInvariant_of_eq_triangleImage [T2Space D₀] (hw : σ (w : R) = -(w : R))
    (hside : Function.Injective fun p : Unit × Fin 3 => τ₀.side p.1 p.2)
    {ι : D₀ → EuclideanHalfSpace 2} (hι : Skein.SLnTriangle.IsBandModel o₀ ι)
    {ε : Skein.StatedSLnSkein 3 Skein.halfPlaneOrientation R (w ^ 3) →ₗ[R] R}
    (hev : Skein.SLnTriangle.IsEvaluation ε)
    (hε : ∀ W, σ (ε (Skein.StatedSLnSkein.mk Skein.halfPlaneOrientation R (w ^ 3) W)) =
      (-1) ^ W.vertices.ncard *
        ε (Skein.StatedSLnSkein.mk Skein.halfPlaneOrientation R (w ^ 3) W))
    {a b : Fin 3}
    (hφ : let z := fun k => Skein.QuantumTorus.e w (τ₀.nForm 3) (Skein.triangleExponent τ₀ () k)
      ∀ W, φ₀ (Skein.StatedSLnSkein.mk o₀ R (w ^ 3) W) =
        hι.triangleImage ε (firstCornerArcs z a) (lastCornerArcs z b) W)
    (ΨD : Skein.FockGoncharovTorus R w τ₀ 3 →+* Skein.FockGoncharovTorus R w τ₀ 3)
    (hΨs : ∀ r x, ΨD (r • x) = σ r • ΨD x)
    (hΨe : ∀ a, ΨD (Skein.QuantumTorus.e w (τ₀.nForm 3) a) =
      ((-1 : R) ^ (τ₀.sideParity a).val) • Skein.QuantumTorus.e w (τ₀.nForm 3) a)
    (U : Skein.FramedWeb (𝓡∂ 2) D₀ 3) :
    ΨD (φ₀ (Skein.StatedSLnSkein.mk o₀ R (w ^ 3) U)) =
      ((-1 : R) ^ U.vertices.ncard) • φ₀ (Skein.StatedSLnSkein.mk o₀ R (w ^ 3) U) := by
  rw [hφ U]
  exact signTwist_triangleImage hw hside hι hev hε hΨs hΨe a b U

/-- **A sign invariant triangle map gives a quantum trace that is sign invariant on disjoint
triangles.** -/
theorem exists_signInvariant_trace (hw : σ (w : R) = -(w : R)) (hτ : τ₀.IsSmooth (𝓡∂ 2) o₀)
    (hφ : Skein.IsSLnTriangleMap w τ₀ () φ₀) (hφ₀ : IsTriangleHomogeneous φ₀)
    (hsign : ∀ ΨD : Skein.FockGoncharovTorus R w τ₀ 3 →+* Skein.FockGoncharovTorus R w τ₀ 3,
      (∀ r x, ΨD (r • x) = σ r • ΨD x) →
      (∀ a, ΨD (Skein.QuantumTorus.e w (τ₀.nForm 3) a) =
        ((-1 : R) ^ (τ₀.sideParity a).val) • Skein.QuantumTorus.e w (τ₀.nForm 3) a) →
      ∀ U, ΨD (φ₀ (Skein.StatedSLnSkein.mk o₀ R (w ^ 3) U)) =
        ((-1 : R) ^ U.vertices.ncard) • φ₀ (Skein.StatedSLnSkein.mk o₀ R (w ^ 3) U))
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
  obtain ⟨Tr, hTr, hcut⟩ := exists_isSLnQuantumTrace.{u, v, t} (by decide : 2 ≤ 3) hτ hφ hφ₀ hsplit
  refine ⟨Tr, hTr, fun D _ _ _ o F E _ lam h hinj Ψ hΨs hΨe W => ?_⟩
  obtain ⟨χ, hχ, hT⟩ := hcut D o F E lam h
  exact signInvariant_of_isCutTrace hw hτ h hinj hχ hsign hT hΨs hΨe W

end SLnTriangle

end
