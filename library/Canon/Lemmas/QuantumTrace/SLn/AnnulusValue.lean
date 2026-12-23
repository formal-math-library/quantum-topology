/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.AnnulusCore
import Canon.Lemmas.QuantumTrace.SLn.Classical.LimitValues
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem

/-!
# The value of a quantum trace on the core of the annulus

At `q = 1` a quantum trace takes on a vertically framed knot over a simple tight loop the
Fock–Goncharov trace, the trace of the monodromy of its itinerary, without sign.  On the annulus
of two triangles the core is such a loop, with two turns.

## Main results

* `Skein.IsSLnQuantumTrace.eval_simpleTightLoop`: the value over a simple closed curve.
* `Skein.IsSLnQuantumTrace.eval_annulusCore`: the value.
-/

open scoped Manifold ContDiff
open Surface Teichmuller

noncomputable section

universe u v t

namespace Skein

/-- **The Fock–Goncharov trace of simple closed curves.**  At `q = 1` every quantum trace takes
on a vertically framed knot over a simple, generically immersed, tight closed curve the trace of
the monodromy of its itinerary. -/
theorem IsSLnQuantumTrace.eval_simpleTightLoop {n : ℕ} (hn : 2 ≤ n)
    {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] FockGoncharovTorus ℂ (1 : ℂˣ) lam n)}
    (hTr : IsSLnQuantumTrace n 1 Tr) {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t} [Fintype F]
    {lam : Surface.IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    {α : C(AddCircle (1 : ℝ), S)} (hsimple : Function.Injective α)
    (hα : IsGenericLoop (𝓡∂ 2) α) {l : List (F × Fin 3 × Bool)} (hl : lam.IsTightLoop α l)
    {W : FramedWeb (𝓡∂ 2) S n} (hW : W.IsVerticalKnot α) (x : lam.smallVertices n → ℂˣ) :
    FockGoncharovTorus.eval x (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
      (lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace := by
  have key := ((classicalLimit_of_splitting (by omega)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg => hg.existsUnique_isSLnSplittingHom hn _) Tr hTr o lam h
    hα).2 W x hW).1 α l (ContinuousMap.Homotopic.refl _) hα hl
  have h0 : {p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p} = (∅ : Set S) :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hne, ha, hb⟩ => hne (hsimple (ha.trans hb.symm))
  simpa [h0] using key

/-- **The quantum trace of the core of the annulus at `q = 1`.** -/
theorem IsSLnQuantumTrace.eval_annulusCore {n : ℕ} (hn : 2 ≤ n)
    {Tr : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type) (E : Type) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] FockGoncharovTorus ℂ (1 : ℂˣ) lam n)}
    (hTr : IsSLnQuantumTrace n 1 Tr)
    {W : FramedWeb (𝓡∂ 2) (IdealRealization annulusSide) n} (hW : W.IsVerticalKnot annulusCore)
    (x : annulusTriangulation.smallVertices n → ℂˣ) :
    FockGoncharovTorus.eval x (Tr (IdealRealization annulusSide) IdealRealization.orientation
        (Fin 2) (Fin 4) annulusTriangulation isSmooth_annulusTriangulation
        (StatedSLnSkein.mk IdealRealization.orientation ℂ ((1 : ℂˣ) ^ n) W)) =
      (annulusTriangulation.monodromy n x [(0, 2, some true, 0), (1, 2, some false, 0)]).trace :=
  hTr.eval_simpleTightLoop hn isSmooth_annulusTriangulation annulusCore_injective
    isGenericLoop_annulusCore isTightLoop_annulusCore hW x

end Skein
