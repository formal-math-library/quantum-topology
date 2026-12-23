/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.AnnulusCore
import Canon.Lemmas.QuantumTrace.SLn.TriangleFamily

/-!
# A family with the triangle maps that is constant on the annulus

A family of algebra maps can be the triangle map on every disjoint union of triangles and have
constant values on every glued surface: the triangle maps alone do not determine a quantum trace.

## Main results

* `Skein.exists_constant_triangleFamily`: such a family at `q = 1`.
-/

open scoped Manifold ContDiff
open Surface Teichmuller

noncomputable section

namespace Skein

/-- **A family with the triangle maps and constant values on the annulus.** -/
theorem exists_constant_triangleFamily {n : ℕ} (hn : 2 ≤ n) :
    ∃ Tr : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type) (E : Type) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] FockGoncharovTorus ℂ (1 : ℂˣ) lam n),
      (∀ (D : Type) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
        [IsManifold (𝓡∂ 2) ∞ D] (o : Manifold.Orientation (𝓡∂ 2) D)
        (F : Type) (E : Type) [Fintype F] (τ : Surface.IdealTriangulation D F E)
        (hτ : τ.IsSmooth (𝓡∂ 2) o),
        Function.Injective (fun p : F × Fin 3 => τ.side p.1 p.2) →
          ∀ f : F, IsSLnTriangleMap (1 : ℂˣ) τ f (Tr D o F E τ hτ)) ∧
      ∀ (W : FramedWeb (𝓡∂ 2) (IdealRealization annulusSide) n)
        (x y : annulusTriangulation.smallVertices n → ℂˣ),
        let a := Tr (IdealRealization annulusSide) IdealRealization.orientation
          (Fin 2) (Fin 4) annulusTriangulation isSmooth_annulusTriangulation
          (StatedSLnSkein.mk IdealRealization.orientation ℂ ((1 : ℂˣ) ^ n) W)
        FockGoncharovTorus.eval x a = FockGoncharovTorus.eval y a := by
  classical
  choose T hT using fun (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type) (E : Type) (_ : Fintype F)
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) =>
      SLnTriangle.exists_forall_isSLnTriangleMap hn (1 : ℂˣ) S o F E lam h
  refine ⟨fun S _ _ _ o F E _ lam h =>
      if Function.Injective (fun p : F × Fin 3 => lam.side p.1 p.2) then T S _ _ _ o F E _ lam h
      else (Algebra.ofId ℂ _).comp
        ((FockGoncharovTorus.eval fun _ => (1 : ℂˣ)).comp (T S _ _ _ o F E _ lam h)),
    fun D _ _ _ o F E _ τ hτ hinj f => ?_, fun W x y => ?_⟩
  · simpa only [if_pos hinj] using hT D _ _ _ o F E _ τ hτ hinj f
  · intro a
    have hne : ¬ Function.Injective
        (fun p : Fin 2 × Fin 3 => annulusTriangulation.side p.1 p.2) :=
      fun h => absurd (@h ((0 : Fin 2), (1 : Fin 3)) (1, 2) rfl) (by decide)
    simp only [a, if_neg hne, AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes]

end Skein
