/-
The variation along a family is the rate of its data on the diagonal.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FullFaceScreen
import Canon.Lemmas.Manifold3.KKT.Stokes.FullFaceSum
import Canon.Lemmas.Manifold3.KKT.Stokes.LogVariation

/-!
# The variation along a family

The full face of a piece is the integral over its small diagonal of the rate of the data on the
diagonal, and these add up over the pieces to the integral of the rate over the manifold.  So the
logarithm of the series moves by minus the time integral of the rates.

## Main results

* `Manifold3.KKT.hasLogVariation_of_isFamily`

This file contains lemmas and auxiliary definitions only.
-/

open Set Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Interval

noncomputable section

namespace Manifold3.KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : E3 → M} {r : ℝ} {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {η η' : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The variation along a family.**  The logarithm of the series of the two ends moves by minus
the time integral of the integrals over the manifold of the data on the diagonal. -/
theorem hasLogVariation_of_isFamily (hΩ : IsFamily o e r τ B Ω)
    (h0 : ∀ x y : M, x ≠ y → slice Ω 0 (x, y) = η (x, y))
    (h1 : ∀ x y : M, x ≠ y → slice Ω 1 (x, y) = η' (x, y))
    {c : ℝ → ∀ n, Diagram (Fin (2 * n)) Empty → ℝ}
    (hc : ∀ t n, ∀ D ∈ connectedGraphs (2 * n),
      Diagram.IsIntegralOverConfigurations o (diagonalForm B D t) (c t n D)) :
    HasLogVariation o η η' fun t n D => -(c t n D) := by
  classical
  refine hasLogVariation_of_fullFace hΩ h0 h1 fun n N z ε ρ hε hρ1 hρs hρK t ht D hD X hX => ?_
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hloop : D.IsLoopFree := (mem_connectedGraphs.1 hD).1
  have hγ : ∀ k, ∀ f : BlockMap (place e (z k)), f.Nontrivial →
      IsFaceLimit Ω e (z k) (ε k) [[(0 : ℝ), 1]] f (f.faceForms e (z k) τ B Ω) := fun k f _ =>
    ⟨f.hasFaceShape_faceForms hΩ (hε k).1 (fun a b => Iff.rfl)
        (fun x hx => mem_closedBall_of_mem_pieceBox hx) _,
      fun D hD => f.hasScaledLimit_faceForms hΩ (hε k).1
        (fun a b => Iff.rfl) (fun x hx => mem_closedBall_of_mem_pieceBox hx) hD isCompact_uIcc⟩
  rw [← sum_fullFace_pieces (even_two_mul _) hΩ.frame (fun k => (hε k).1) hρ1 (fun k => (hρs k).1)
    hρK (hc t (n + 1) D hD), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ∀ v, z k v = z k 0
  · obtain ⟨f, hf⟩ := BlockMap.exists_isFullFace (cl := place e (z k)) hk
    rw [if_pos (show ∀ u, place e (z k) (some u) = place e (z k) (some 0) from hk), if_pos hk,
      ← hX k f hf]
    exact congrArg _ (f.graphFace_full (k := 2 * n + 1) hf.first_some hΩ (hε k).1
      (fun a b => Iff.rfl) (fun x hx => mem_closedBall_of_mem_pieceBox hx) hloop t
      (tsupport_pieceWeight he hr (hε k).1 (hρK k)).2
      ((integrable_pieceFace hΩ (fun k => (hε k).1) (fun k => (hε k).2) (fun k => (hρs k).1)
        hρK hγ hloop k (hf.nontrivial (by omega))).1 t ht))
  · rw [if_neg (show ¬∀ u, place e (z k) (some u) = place e (z k) (some 0) from hk), if_neg hk,
      mul_zero]

end Manifold3.KKT

end
