/-
The definition of the quantum trace by cuttings along all interior edges.
-/
import Canon.Lemmas.FurtherTheory.SLnCutComposite
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem

/-!
# The quantum trace by cutting into triangles

Lê and Yu define the `SLₙ` quantum trace of a triangulated surface by cutting it along its interior
edges and taking the traces of the triangles.  The two clauses of `Skein.IsSLnQuantumTrace` say the
same.

## Main results

* `Skein.isSLnQuantumTrace_iff_cutComposite`: the two definitions agree.
-/

open scoped Manifold ContDiff
open Surface

universe u v t

noncomputable section

namespace Skein

/-- **The quantum trace is the cutting into triangles followed by the traces of the triangles.**
For `n ≥ 2` a family is a quantum trace exactly when on every triangulated surface `(S, lam)`, for
each composite `θ` of splitting homomorphisms that cuts it into disjoint triangles `(D, τ)`, it is
`θ` followed by the quantum trace of the triangles, read in the torus of the triangles. -/
theorem isSLnQuantumTrace_iff_cutComposite {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (w : Rˣ)
    (Tr : FurtherTheory.TraceFamily.{u, v, t} n R w) :
    IsSLnQuantumTrace n w Tr ↔
      ∀ (S D : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
        [IsManifold (𝓡∂ 2) ∞ D] (o : Manifold.Orientation (𝓡∂ 2) S)
        (oD : Manifold.Orientation (𝓡∂ 2) D) (F : Type v) (E E₀ : Type t) [Fintype F]
        (lam : IdealTriangulation S F E) (τ : IdealTriangulation D F E₀)
        (h : lam.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) oD) (p : D → S)
        (θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n oD R (w ^ n))
        (hc : FurtherTheory.IsCutComposite lam τ p θ)
        (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (x),
          FockGoncharovTorus.cutting w hc.map_faceMap n (Tr S o F E lam h x) =
            FurtherTheorems.SLnQuantumTrace.triangleTrace hn w hτ hinj
              (.ofStated n oD R (w ^ n) (θ x)) := by
  refine ⟨fun hTr S D _ _ _ _ _ _ o oD F E E₀ _ lam τ h hτ p θ hc hinj x =>
    (AlgHom.congr_fun (hc.trace_comp hTr h hτ) x).symm.trans
      (hTr.2.2 D oD F E₀ τ hτ hinj (θ x)), fun H => ⟨?_, hn, ?_⟩⟩
  · intro S S₀ _ _ _ _ _ _ o o₀ F E E₁ _ lam lam₀ h h₀ a b pr hpr θ hθ
    obtain ⟨D, _, _, _, oD, E₀, τ, hτ, p, φ, hinj, hc⟩ :=
      FurtherTheory.exists_isCutComposite_triangles (n := n) (w := w)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg =>
          (hg.existsUnique_isSLnSplittingHom hn (w ^ n)).exists) S₀ o₀ E₁ lam₀ h₀
    refine AlgHom.ext fun x => FockGoncharovTorus.injective_cutting hc.map_faceMap n ?_
    have e₀ := H S₀ D o₀ oD F E₁ E₀ lam₀ τ h₀ hτ p φ hc hinj (θ x)
    have e := H S D o oD F E E₀ lam τ h hτ (pr ∘ p) _ (.cut h₀ hpr hθ hc) hinj x
    rw [← FockGoncharovTorus.cutting_comp_cutting hc.map_faceMap hpr] at e
    exact e₀.trans e.symm
  · intro D _ _ _ o F E _ τ hτ hinj x
    have e := H D D o o F E E τ τ hτ hτ id _ (.refl τ) hinj x
    rwa [FockGoncharovTorus.cutting_eq_id] at e

end Skein

end
