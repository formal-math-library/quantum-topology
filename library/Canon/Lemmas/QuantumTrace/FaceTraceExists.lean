/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.FaceCut
import Canon.Lemmas.QuantumTrace.GluingCut
import Canon.Lemmas.QuantumTrace.TriangleIso
import Canon.Lemmas.Skein.Cut.Theorem
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Face traces exist

Every smooth triangulated surface has a face trace: the stated skein module is cut along the
edges of the triangulation, and the algebra of the triangle is presented by its corner arcs.

## Main statements

* `Skein.IsQuantumTrace.exists_forall_isFaceTrace`: a family of face traces exists.
-/

open scoped Manifold ContDiff Topology TensorProduct
open MulOpposite Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace Skein.IsQuantumTrace

variable {R : Type*} [CommRing R]

/-- **A family of face traces exists**: there is a family of algebra homomorphisms, one from
the skein algebra of every smooth triangulated surface to the balanced Chekhov–Fock algebra of
its triangulation, each of which is a face trace. -/
theorem exists_forall_isFaceTrace (w : Rˣ) :
    ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)),
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
        [Fintype F] (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o),
        IsFaceTrace w o lam (Tr S o F E lam h) := by
  have hex : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
      [Fintype F] (lam : Surface.IdealTriangulation S F E) (_ : lam.IsSmooth (𝓡∂ 2) o),
      ∃ T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side),
        IsFaceTrace w o lam T := by
    intro S _ _ _ o F E _ lam h
    obtain ⟨ψ, hψ⟩ := exists_isCornerArcPresentation.{u} R w⁻¹
    refine exists_isFaceTrace_of_isSmooth
      (fun S₁ S _ _ _ _ _ _ o₁ o F₁ F E₁ E _ _ lam₁ lam _ h G hG hG' => ?_) h hψ
    have := lam.t2Space
    have := lam.secondCountableTopology
    have := lam₁.t2Space
    obtain ⟨θ, hθ, -⟩ :=
      (G.isWallCut h hG hG').existsUnique_linearMap_finsum_lifts (R := R) (r := w⁻¹)
    exact ⟨θ, fun K hK => G.apply_mk_eq_finsum_isSelfGluing hθ hK⟩
  choose Tr hTr using hex
  exact ⟨fun S _ _ _ o F E _ lam h => Tr S o F E lam h, fun S _ _ _ o F E _ lam h =>
    hTr S o F E lam h⟩

end Skein.IsQuantumTrace
