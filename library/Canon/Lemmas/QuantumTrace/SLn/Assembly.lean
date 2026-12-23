/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.TriangleTraceArcs
import Canon.Lemmas.QuantumTrace.SLn.CutTraceExistence
import Canon.QuantumTrace.SLn.Trace

/-!
# The quantum trace from the triangle map and the splitting homomorphisms

The cut traces of all triangulated surfaces form a quantum trace.

## Main statements

* `SLnTriangle.exists_isSLnQuantumTrace`: the assembly, with the formula for the trace on webs
  transverse to all interior edges.
-/

open scoped Manifold ContDiff
open Set Function Surface

universe u v w

noncomputable section

namespace SLnTriangle

variable {n : ℕ} {R : Type*} [CommRing R] {q : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {φ₀ : Skein.StatedSLnSkein n o' R (q ^ n) →ₐ[R] Skein.FockGoncharovTorus R q τ n}

/-- **The assembly.**  The splitting homomorphisms and a homogeneous triangle map on one triangle
give a quantum trace. -/
theorem exists_isSLnQuantumTrace (hn : 2 ≤ n) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hφ : Skein.IsSLnTriangleMap q τ () φ₀) (hφ₀ : IsTriangleHomogeneous φ₀)
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀] (o : Manifold.Orientation (𝓡∂ 2) S)
      (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) (a b : Set S₀) (pr : S₀ → S),
      IsEdgeGluing o₀ o a b pr →
      ∃ θ : Skein.StatedSLnSkein n o R (q ^ n) →ₐ[R] Skein.StatedSLnSkein n o₀ R (q ^ n),
        Skein.StatedSLnSkein.IsSplittingHom a b pr θ) :
    ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type w) [Fintype F] (lam : IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (Skein.StatedSLnSkein n o R (q ^ n) →ₐ[R] Skein.FockGoncharovTorus R q lam n),
      Skein.IsSLnQuantumTrace n q Tr ∧
        ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
          [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type w)
          [Fintype F] (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o),
          ∃ χ, lam.IsFaceMapFamily τ χ ∧
            IsCutTrace φ₀ lam χ ((toFaceTorus n lam q).comp (Tr S o F E lam h)) := by
  have hn₀ : 0 < n := zero_lt_two.trans_le hn
  have hgen := exists_algHom_isCutTrace hn₀ hτ hφ₀ hsplit
  choose Tr χ hχ hTr using hgen
  refine ⟨fun S _ _ _ o F E _ lam h => Tr S o F E lam h, ⟨?_, hn, ?_⟩,
    fun S _ _ _ o F E _ lam h => ⟨χ S o F E lam h, hχ S o F E lam h, hTr S o F E lam h⟩⟩
  · intro S S₀ _ _ _ _ _ _ o o₀ F E E₀ _ lam lam₀ h h₀ a b pr hpr θ hθ
    refine Skein.StatedSLnSkein.algHom_ext fun W => ?_
    obtain ⟨W', hi, hW'⟩ := h.exists_isotopic_isTransverse W
    rw [Skein.StatedSLnSkein.mk_eq_of_isotopic hi]
    refine toFaceTorus_injective lam₀ q ?_
    have h1 := isCutTrace_comp hn₀ hτ h₀ hθ hpr (hχ S o F E lam h) (hχ S₀ o₀ F E₀ lam₀ h₀)
      (hTr S₀ o₀ F E₀ lam₀ h₀) W' hW'
    have h2 := hTr S o F E lam h W' hW'
    rw [← toFaceTorus_comp_cutting lam lam₀ q hpr] at h2
    exact h1.trans h2.symm
  · intro D' _ _ _ oD F E _ lam h hinj
    refine (FurtherTheorems.SLnQuantumTrace.forall_hasArcValues_iff hn h hinj).1 fun f => ?_
    exact (FurtherNotions.SLnTriangleMap.iff_hasArcValues.1 (isSLnTriangleMap_of_isCutTrace hτ h hinj
      (hχ D' oD F E lam h) hφ (hTr D' oD F E lam h) f)).2

end SLnTriangle
