/-
Functions that are constant along the vertical field.
-/
import Canon.Lemmas.Sutured.DiagramModel.Field

/-!
# Integrals of the vertical field

A function of the surface that on some of the tubes depends on the square of the distance from the
circle only extends over the handles at these tubes, and the vertical field does not change it.

## Main results

* `Sutured.DiagramModel.IsVertical.exists_integral`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {j : S × ℝ → N}
  {k : ι → ℂ × ℝ → N} {s : N → ℝ} {V : N → EuclideanSpace ℝ (Fin 3)}

/-- **Integrals**: a function of the surface that on the tubes of the set `T` depends on the square
of the distance from the circle only extends over the handles at these tubes, as a function that
the vertical field does not change. -/
theorem IsVertical.exists_integral (hV : IsVertical a ε j k s V) (P : IsModelSpace a ε j k)
    {ψ : S → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) {T : Set ι} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i ∈ T, ContDiff ℝ ∞ (φ i)) (hψφ : ∀ i ∈ T, ∀ z, ψ (a i z) = φ i (z.2 ^ 2)) :
    ∃ G : N → ℝ, (∀ x ∉ slits a ε, G (j x) = ψ x.1) ∧
      (∀ i ∈ T, ∀ p, G (k i p) = φ i ((‖p.1‖ * p.2) ^ 2)) ∧
      ∀ m, (∀ i ∉ T, ∀ p ∈ axis, k i p ≠ m) → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ G m ∧
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G m (V m)) = 0 := by
  classical
  obtain ⟨G, hG, hG'⟩ := P.exists_desc (f := fun x => ψ x.1)
    (g := fun i p => if i ∈ T then φ i ((‖p.1‖ * p.2) ^ 2) else ψ (handleMap a ε i p).1)
    fun i p _ => by
      split_ifs with h
      exacts [(hψφ i h (saddleMap (ε i) p).1).symm, rfl]
  have hk : ∀ i ∈ T, ∀ p, G (k i p) = φ i ((‖p.1‖ * p.2) ^ 2) := fun i hi p => by
    rw [hG', if_pos hi]
  refine ⟨G, hG, hk, fun m hm => ?_⟩
  rcases P.cover m with ⟨x, hx, rfl⟩ | ⟨i, p, hp, rfl⟩
  · have hd := P.contMDiffAt_old hG hx ((hψ _).comp x contMDiffAt_fst)
    refine ⟨hd, ?_⟩
    obtain ⟨c, hc⟩ := hV.vertical x hx
    have h1 : G ∘ j =ᶠ[𝓝 x] ψ ∘ Prod.fst :=
      eventually_of_mem (P.isClosed.isOpen_compl.mem_nhds hx) hG
    have h2 := mfderiv_comp_apply x (hd.mdifferentiableAt (by simp))
      ((P.isLocalDiffeomorphAt x hx).contMDiffAt.mdifferentiableAt (by simp)) (c • ((0, 1) : ℂ × ℝ))
    rw [h1.mfderiv_eq] at h2
    have h3 := mfderiv_comp_apply x ((hψ x.1).mdifferentiableAt (by simp))
      (mdifferentiableAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ))) (c • ((0, 1) : ℂ × ℝ))
    rw [hc]
    refine h2.symm.trans (h3.trans ?_)
    rw [mfderiv_fst]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ x.1 (c • (0 : ℂ)) = (0 : ℝ)
    rw [smul_zero]
    exact map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ψ x.1)
  · have hi : i ∈ T := by_contra fun hi => hm i hi p hp rfl
    have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => ‖q.1‖ ^ 2 * q.2 ^ 2 :=
      (contDiff_fst.norm_sq ℝ).mul (contDiff_snd.pow 2)
    have hid : ContMDiff lineModel 𝓘(ℝ, ℂ × ℝ) ∞ fun q : ℂ × ℝ => (q.1, q.2) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    have hGk : (fun q => G (k i q)) =
        (fun q : ℂ × ℝ => φ i (‖q.1‖ ^ 2 * q.2 ^ 2)) ∘ fun q => (q.1, q.2) :=
      funext fun q => by rw [hk i hi, mul_pow]; rfl
    have hd : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ G (k i p) := P.contMDiffAt_copy (by
      rw [hGk]
      exact ((hφ i hi).comp hF).contMDiff.contMDiffAt.comp p hid.contMDiffAt)
    refine ⟨hd, ?_⟩
    have hp0 : p.1 = 0 := hp
    have h0 : fderiv ℝ (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 * q.2 ^ 2) p = 0 :=
      IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun q => by
        change ‖p.1‖ ^ 2 * p.2 ^ 2 ≤ ‖q.1‖ ^ 2 * q.2 ^ 2
        rw [hp0, norm_zero, zero_pow two_ne_zero, zero_mul]
        positivity)
    have h1 : HasFDerivAt (fun q : ℂ × ℝ => φ i (‖q.1‖ ^ 2 * q.2 ^ 2)) (0 : ℂ × ℝ →L[ℝ] ℝ) p := by
      have h2 := ((hφ i hi).differentiable (by simp) (‖p.1‖ ^ 2 * p.2 ^ 2)).hasFDerivAt.comp p
        ((hF.differentiable (by simp)) p).hasFDerivAt
      rw [h0, ContinuousLinearMap.comp_zero] at h2
      exact h2
    have h2 := (h1.hasMFDerivAt.comp (f := fun q : ℂ × ℝ => (q.1, q.2)) p
      (hid.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [← hGk] at h2
    obtain ⟨v, hv⟩ :=
      ((P.isLocalDiffeomorph i p).mfderivToContinuousLinearEquiv (by simp)).surjective (V (k i p))
    have h3 := mfderiv_comp_apply p (hd.mdifferentiableAt (by simp))
      ((P.isLocalDiffeomorph i p).contMDiffAt.mdifferentiableAt (by simp)) v
    refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (k i p)) hv.symm).trans (h3.symm.trans ?_)
    exact DFunLike.congr_fun h2 v

end Sutured.DiagramModel

end
