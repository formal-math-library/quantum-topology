import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap

/-!
# Levels under a diffeomorphism

A diffeomorphism pulls a regular level of a piece back to one of the pulled back piece, with the
same index.

## Main results

* `Canon.Sutured.Piece.IsRegularLevel.comap`
* `Canon.Sutured.Piece.levelIndex_comap`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {z : N → ℝ} {r : ℝ}

/-- A regular level is pulled back to a regular level. -/
theorem IsRegularLevel.comap (h : P.IsRegularLevel z r) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : (P.comap e).IsRegularLevel (z ∘ e) r where
  regular x hx h0 := h.regular _ hx <| ContinuousLinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := (e.mfderivToContinuousLinearEquiv (by simp) x).surjective v
    rw [mfderiv_comp x ((hz _).mdifferentiableAt (by simp))
      ((e.contMDiff x).mdifferentiableAt (by simp))] at h0
    exact DFunLike.congr_fun h0 w
  transverse x hx hxr := by
    show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ((fun y => (P.height y, z y)) ∘ e) x)
    rw [mfderiv_comp x ((P.isCompactSide.contMDiff.prodMk_space hz _).mdifferentiableAt (by simp))
      ((e.contMDiff x).mdifferentiableAt (by simp))]
    exact (h.transverse _ hx hxr).comp (e.mfderivToContinuousLinearEquiv (by simp) x).surjective

/-- The index of a pulled back level in the pulled back piece is that of the level. -/
theorem levelIndex_comap (P : Piece N) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (z : N → ℝ) (r : ℝ) :
    (P.comap e).levelIndex (z ∘ e) r = P.levelIndex z r := by
  refine Pattern.IsTransport.index_eq (f := e.symm) (g := e) ?_
  refine {
    edge_subset := fun x hx => (show P.height x = 0 from hx).ge
    edge_subset' := fun x hx => (show P.height (e x) = 0 from hx).ge
    continuousOn := e.symm.continuous.continuousOn
    continuousOn_inv := e.continuous.continuousOn
    mapsTo := fun x hx => ?_
    mapsTo_inv := fun x hx => hx
    leftInvOn := fun x _ => e.apply_symm_apply x
    rightInvOn := fun x _ => e.symm_apply_apply x
    mem_edge := fun x _ => ?_
    mem_sutures := fun x _ => ?_
    mem_filled := fun x _ => ?_
    mem_level := fun x _ => ?_ }
  · show 0 ≤ P.height (e (e.symm x))
    rw [e.apply_symm_apply]
    exact hx
  · show P.height (e (e.symm x)) = 0 ↔ P.height x = 0
    rw [e.apply_symm_apply]
  · show (P.height (e (e.symm x)) = 0 ∧ P.sign (e (e.symm x)) = 0) ↔ _
    rw [e.apply_symm_apply]
    rfl
  · show e (e.symm x) ∈ P.filled ↔ _
    rw [e.apply_symm_apply]
    rfl
  · show z (e (e.symm x)) = r ↔ _
    rw [e.apply_symm_apply]
    rfl

end Canon.Sutured.Piece

end
