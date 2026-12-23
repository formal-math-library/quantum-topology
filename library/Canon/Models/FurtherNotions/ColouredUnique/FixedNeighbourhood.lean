/-
Diffeomorphisms of the sphere isotopic to the identity beside a link.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Models.LasagnaBall.Radial

/-!
# Isotopies beside a link

The end of a family of diffeomorphisms of the sphere that starts at the identity and all of whose
members fix the points of an open set round a framed link acts as the identity on the homology of
the link: the radial extension of the family carries a radial diagram over a small ball to itself.

## Main results

* `Lasagna.Theory.transport_eq_self_of_family`: such a diffeomorphism gives the identity.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **A diffeomorphism isotopic to the identity beside the link gives the identity.** -/
theorem Theory.transport_eq_self_of_family {R : Type w} [CommRing R] {N : ℕ}
    (A : Theory.{v} R N) {K : SphereLink} {ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => ψ p.1 p.2)
    (h0 : ∀ y, ψ 0 y = y) {U : Set S3} (hU : IsOpen U) (hKU : K.carrier ⊆ U)
    (hfix : ∀ s, ∀ p ∈ U, ψ s p = p)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1))
    (hK : K.IsMappedTo (ψ 1) K) (p : ℤ × ℤ) (x : A.space K p) :
    A.transport (ψ 1) hg K K hK p x = x := by
  obtain ⟨D, hD, hDb⟩ := Diagram.exists_isRadial K (r := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨r, hr0, hr1, hb, hcar, -⟩ := id hD
  set v : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨Φ, hΦo, hΦ₀⟩ := exists_radialDiffeomorph v hψ h0
  have hΦ : ∀ y : E4, Φ y = ‖y‖ • ((ψ (Real.smoothTransition (4 * ‖y‖ - 1))
      (Manifold.SphereCone.radial v y) : S3) : E4) := fun y => by rw [hΦ₀]; rfl
  have hn : ∀ y, ‖Φ y‖ = ‖y‖ := fun y => by
    rw [hΦ, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
  have hn' : ∀ y, ‖Φ.symm y‖ = ‖y‖ := fun y => by rw [← hn (Φ.symm y), Φ.apply_symm_apply]
  have hball : Φ '' closedBall (0 : E4) 1 = closedBall 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ?_) fun y hy =>
      ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    · simpa [mem_closedBall_zero_iff, hn] using hy
    · simpa [mem_closedBall_zero_iff, hn'] using hy
  have hone : ∀ q : S3, Φ (q : E4) = ψ 1 q := fun q => by
    have hq : ‖(q : E4)‖ = 1 := norm_eq_of_mem_sphere q
    have h1 : Manifold.SphereCone.radial v (q : E4) = q := by
      have h := Manifold.SphereCone.radial_smul v (one_pos : (0 : ℝ) < 1) q
      rwa [one_smul] at h
    rw [hΦ, hq, h1, one_smul,
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4 * 1 - 1)]
  have hlow : ∀ y : E4, ‖y‖ ≤ 1 / 4 → Φ y = y := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [hΦ, norm_zero, zero_smul]
    · rw [hΦ, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * ‖y‖ - 1 ≤ 0), h0]
      exact Manifold.SphereCone.norm_smul_radial v hy0
  have hsmall : ∀ q ∈ closedBall (0 : E4) 1, Φ ((D.ball ()).toFun q) = (D.ball ()).toFun q := by
    intro q hq
    refine hlow _ ?_
    rw [hDb q hq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    linarith [mem_closedBall_zero_iff.1 hq]
  -- the extension rests on a neighbourhood of the surface
  have hrest : ∀ y ∈ D.surface.carrier, ∀ᶠ z in 𝓝 y, Φ z = z := by
    intro y hy
    rw [hcar] at hy
    obtain ⟨q, hq, t, ht, rfl⟩ := hy
    have ht0 : 0 < t := hr0.trans_le ht.1
    have hne : t • (q : E4) ≠ 0 := smul_ne_zero ht0.ne' (ne_zero_of_mem_unit_sphere q)
    have hc : ContinuousAt (Manifold.SphereCone.radial v) (t • (q : E4)) :=
      ((Manifold.SphereCone.contMDiffOn_radial (n := 3) v).continuousOn.continuousAt
        (isOpen_ne.mem_nhds hne))
    filter_upwards [isOpen_ne.mem_nhds hne, hc.preimage_mem_nhds
      (hU.mem_nhds (by rw [Manifold.SphereCone.radial_smul v ht0]; exact hKU hq))] with z hz hzU
    rw [hΦ, hfix _ _ hzU]
    exact Manifold.SphereCone.norm_smul_radial v hz
  have hfix' : ∀ w : TangentBundle (𝓡 4) E4, w.proj ∈ D.surface.carrier →
      tangentMap (𝓡 4) (𝓡 4) Φ w = w := fun w hw => by
    have he : (Φ : E4 → E4) =ᶠ[𝓝 w.proj] id := hrest _ hw
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    show mfderiv (𝓡 4) (𝓡 4) Φ w.proj w.2 = w.2
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  have hG : IsCarriedTo Φ (Equiv.refl Unit) (fun _ => Diffeomorph.refl (𝓡 3) S3 ∞) D.ball
      (fun _ => K) D.surface D.ball (fun _ => K) D.surface := by
    refine ⟨?_, ?_, ?_, fun i => ?_, fun i q => hsmall q (sphere_subset_closedBall q.2),
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => K.isMappedTo_refl⟩
    · exact (image_congr fun y hy => (hrest y hy).self_of_nhds).trans (image_id' _)
    · refine (image_congr fun q hq => ?_).trans (image_id' _)
      exact Prod.ext (hfix' _ (D.surface.proj_mem_carrier_of_mem_frames hq).1)
        (hfix' _ (D.surface.proj_mem_carrier_of_mem_frames hq).2)
    · exact (image_congr fun w hw =>
        hfix' w (D.surface.proj_mem_carrier_of_mem_normal hw)).trans (image_id' _)
    · show Φ '' ((D.ball i).toFun '' closedBall 0 1) = (D.ball i).toFun '' closedBall 0 1
      rw [image_image]
      exact image_congr hsmall
  have key := A.evaluate_natural' D D Φ (Equiv.refl Unit) (fun _ => Diffeomorph.refl (𝓡 3) S3 ∞)
    (ψ 1) hG hΦo hball hone hg hK (fun _ => p) (fun _ => p) (fun _ => x) (fun _ => x) fun _ =>
      congrArg _ (A.transport_refl' _ _ _ _ _).symm
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul] at key
  have hrad := A.evaluate_radial' D hD p x
  have h' := congrArg (DirectSum.map fun q => (A.transport (ψ 1) hg K K hK q).toLinearMap.toAddMonoidHom)
    hrad
  rw [DirectSum.map_of, DirectSum.map_of] at h'
  exact DirectSum.of_injective (β := fun q => A.space K q) p
    ((h'.symm.trans key.symm).trans hrad)

end Lasagna

end
