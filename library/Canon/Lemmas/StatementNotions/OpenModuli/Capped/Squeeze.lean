/-
An embedding of the half plane into a half disc.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.OpenClosedTFT.Smoothing.Orientation
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.HalfPlaneShrink

/-!
# Squeezing the half plane

The half plane embeds into an open half disc by a map that is the identity on a smaller half disc.

## Main results

* `OpenClosedTFT.exists_halfPlaneSqueeze`: the embedding.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace OpenClosedTFT

open Manifold

/-- The half plane is squeezed into its part of norm less than `b`, the points of norm at most `c`
staying fixed. -/
theorem exists_halfPlaneSqueeze {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    ∃ q : EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ q ∧ Injective q ∧
      planeOrientation.Preserves planeOrientation q ∧ range q = {y | ‖y.1‖ < b} ∧
      (∀ y, ‖y.1‖ ≤ c → q y = y) ∧ ∀ y, c < ‖y.1‖ → c < ‖(q y).1‖ := by
  obtain ⟨ψ, σ, hψ, hσ, hψ2, hσψ, hψσ, hid, hray⟩ :=
    exists_radialSqueeze (E := EuclideanSpace ℝ (Fin 2)) hc.le hcb
  have h0 : ∀ y : EuclideanHalfSpace 2, 0 ≤ ψ y.1 0 := fun y => by
    obtain ⟨r, hr, h⟩ := hray y.1
    rw [h]
    exact mul_nonneg hr.le y.2
  have h1 : ∀ y : EuclideanHalfSpace 2, ‖y.1‖ < b → 0 ≤ σ y.1 0 := fun y hy => by
    obtain ⟨r, hr, h⟩ := hray (σ y.1)
    rw [hψσ y.1 hy] at h
    have h2 : 0 ≤ r * σ y.1 0 := y.2.trans_eq (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h)
    exact nonneg_of_mul_nonneg_right h2 hr
  let q : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun y => ⟨ψ y.1, h0 y⟩
  let Φ : PartialDiffeomorph (𝓡∂ 2) (𝓡∂ 2) (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) ∞ :=
    { toFun := q
      invFun := fun y => (𝓡∂ 2).symm (σ y.1)
      source := univ
      target := {y | ‖y.1‖ < b}
      map_source' := fun y _ => hψ2 _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun y _ => by
        show (𝓡∂ 2).symm (σ (ψ y.1)) = y
        rw [hσψ]
        exact (𝓡∂ 2).left_inv y
      right_inv' := fun y hy => Subtype.ext (by
        show ψ ((𝓡∂ 2).symm (σ y.1)).1 = y.1
        rw [HalfSpace.val_symm (h1 y hy), hψσ _ hy])
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_subtype_val.norm continuous_const
      contMDiffOn_toFun := by
        have h2 := HalfSpace.contMDiff_symm_comp (I := 𝓡∂ 2)
          (p := fun y : EuclideanHalfSpace 2 => ψ y.1)
          (hψ.contMDiff.comp (𝓡∂ 2).contMDiff) h0
        exact (h2.congr fun y => Subtype.ext (HalfSpace.val_symm (h0 y)).symm).contMDiffOn
      contMDiffOn_invFun := HalfSpace.contMDiffOn_symm_comp (hσ.contMDiffOn.comp
        (𝓡∂ 2).contMDiff.contMDiffOn fun (y : EuclideanHalfSpace 2) (hy : ‖y.1‖ < b) =>
          mem_ball_zero_iff.2 hy) h1 }
  have hq : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ q := fun y => ⟨Φ, mem_univ y, fun _ _ => rfl⟩
  have hinj : Injective q := fun y z h => Φ.injOn (mem_univ y) (mem_univ z) h
  have hid' : ∀ y, ‖y.1‖ ≤ c → q y = y := fun y hy => Subtype.ext (hid y.1 hy)
  refine ⟨q, hq, hinj, fun y => ?_, ?_, hid', fun y hy => ?_⟩
  · have h3 : ∀ᶠ y : EuclideanHalfSpace 2 in 𝓝 ((𝓡∂ 2).symm 0), ‖y.1‖ < c :=
      continuous_subtype_val.norm.continuousAt.eventually_lt_const (by
        show ‖((𝓡∂ 2).symm 0).1‖ < c
        rwa [HalfSpace.val_symm (by simp), norm_zero])
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => hq y) (mem_univ ((𝓡∂ 2).symm 0)) ?_ (mem_univ y)
    exact (planeOrientation.preservesAt_id _).congr_of_eventuallyEq
      (h3.mono fun y hy => (hid' y hy.le).symm)
  · exact subset_antisymm (by rintro _ ⟨y, rfl⟩; exact hψ2 _) fun y hy => ⟨_, Φ.right_inv' hy⟩
  · by_contra! h
    exact (hinj (hid' _ h) ▸ h).not_gt hy

end OpenClosedTFT
