import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Band
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscParam
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Smooth parametrisations of surfaces homeomorphic to the disc

A marked surface homeomorphic to the closed disc is parametrised by the closed disc of `ℂ` by a
homeomorphism that is a local diffeomorphism with positive frames on the open disc.

## Main results

* `Canon.MarkedSurface.exists_discParametrisation`
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A homeomorphism to the closed disc carries exactly the boundary to the circle. -/
lemma norm_eq_one_iff_mem_boundary (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1) (x : S.carrier) :
    ‖(e x : ℂ)‖ = 1 ↔ x ∈ S.boundary := by
  let L := Complex.orthonormalBasisOneI.repr
  let e' : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    L.toHomeomorph.subtype fun z => by simp
  show _ ↔ x ∈ (𝓡∂ 2).boundary S.carrier
  rw [← manifoldBoundary_eq_boundary, ← (e.trans e').injective.mem_set_image,
    image_manifoldBoundary, mem_manifoldBoundary_closedBall_iff]
  show _ ↔ ‖L (e x : ℂ)‖ = 1
  rw [L.norm_map]

/-- A local diffeomorphism of the open disc has frames of one sign, so it has positive frames
after a reflection of the disc if need be. -/
private lemma exists_positive {H : ℂ → S.carrier}
    (hd : ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ H z) :
    ∃ σ : ℂ ≃L[ℝ] ℂ, (∀ z, ‖σ z‖ = ‖z‖) ∧ ∀ z ∈ ball (0 : ℂ) 1, IsPositiveFrame (H (σ z))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (H ∘ σ) z (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (H ∘ σ) z Complex.I) := by
  set E : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  set s : Set (ℝ × ℝ) := E ⁻¹' ball 0 1
  have hs : IsOpen s := isOpen_ball.preimage E.continuous
  have hsc : IsPreconnected s :=
    ((convex_ball (0 : ℂ) 1).linear_preimage (E : ℝ × ℝ →ₗ[ℝ] ℂ)).isPreconnected
  have hz₀ : (0 : ℝ × ℝ) ∈ s := by simp [s]
  have hE : E (1, 0) = 1 ∧ E (0, 1) = Complex.I := by
    constructor <;> apply Complex.ext <;> simp [E]
  have hmem : ∀ σ : ℂ ≃L[ℝ] ℂ, (∀ z, ‖σ z‖ = ‖z‖) → ∀ p ∈ s, σ (E p) ∈ ball (0 : ℂ) 1 :=
    fun σ hσ p hp => by
      rw [mem_ball_zero_iff, hσ]
      exact mem_ball_zero_iff.1 hp
  -- the two candidates, seen on the plane of pairs
  have hder : ∀ (σ : ℂ ≃L[ℝ] ℂ), (∀ z, ‖σ z‖ = ‖z‖) → ∀ p ∈ s,
      HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => H (σ (E p))) p
        ((mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H (σ (E p))).comp ((σ : ℂ →L[ℝ] ℂ).comp (E : ℝ × ℝ →L[ℝ] ℂ))) :=
    fun σ hσ p hp => ((hd _ (hmem σ hσ p hp)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        ((σ : ℂ →L[ℝ] ℂ).comp (E : ℝ × ℝ →L[ℝ] ℂ)).hasFDerivAt.hasMFDerivAt
  have hall : ∀ (σ : ℂ ≃L[ℝ] ℂ), (∀ z, ‖σ z‖ = ‖z‖) →
      IsPositiveFrame (H (σ 0)) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H (σ 0) (σ 1))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H (σ 0) (σ Complex.I)) →
      ∀ z ∈ ball (0 : ℂ) 1, IsPositiveFrame (H (σ z))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (H ∘ σ) z (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (H ∘ σ) z Complex.I) := by
    intro σ hσ h0 z hz
    have hK : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p => H (σ (E p))) s := fun p hp =>
      (((hd _ (hmem σ hσ p hp)).contMDiffAt).comp p
        ((σ : ℂ →L[ℝ] ℂ).comp (E : ℝ × ℝ →L[ℝ] ℂ)).contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
    have hinj : ∀ p ∈ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => H (σ (E p))) p) :=
      fun p hp => by
        rw [(hder σ hσ p hp).mfderiv]
        exact ((hd _ (hmem σ hσ p hp)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
          (σ.injective.comp E.injective)
    have key := isPositiveFrame_of_isPreconnected hs hsc hK hinj hz₀ (by
      rw [(hder σ hσ 0 hz₀).mfderiv]
      show IsPositiveFrame (H (σ (E 0)))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H (σ (E 0)) (σ (E (1, 0))))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H (σ (E 0)) (σ (E (0, 1))))
      rw [hE.1, hE.2, map_zero]
      exact h0) (E.symm z) (by simpa [s] using hz)
    rw [(hder σ hσ _ (by simpa [s] using hz)).mfderiv] at key
    replace key : IsPositiveFrame (H (σ (E (E.symm z))))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H (σ (E (E.symm z))) (σ (E (1, 0))))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H (σ (E (E.symm z))) (σ (E (0, 1)))) := key
    rw [hE.1, hE.2, E.apply_symm_apply] at key
    have hd' : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (H ∘ σ) z
        ((mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H (σ z)).comp (σ : ℂ →L[ℝ] ℂ)) :=
      ((hd _ (by rw [mem_ball_zero_iff, hσ]; exact mem_ball_zero_iff.1 hz)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp z (σ : ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt
    rw [hd'.mfderiv]
    exact key
  by_cases hpos : IsPositiveFrame (H 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H 0 (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H 0 Complex.I)
  · exact ⟨.refl ℝ ℂ, fun _ => rfl, hall _ (fun _ => rfl) hpos⟩
  refine ⟨Complex.conjCLE, Complex.norm_conj, hall _ Complex.norm_conj ?_⟩
  rw [show Complex.conjCLE (0 : ℂ) = 0 from map_zero _, show Complex.conjCLE (1 : ℂ) = 1 by simp,
    show Complex.conjCLE Complex.I = -Complex.I by simp]
  obtain ⟨κ, hκ, hiff⟩ := exists_isPositiveFrame_iff (H 0)
  set A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H 0
  show IsPositiveFrame (H 0) (A 1) (A (-Complex.I))
  replace hpos : ¬IsPositiveFrame (H 0) (A 1) (A Complex.I) := hpos
  rw [hiff] at hpos ⊢
  have hA : Injective A :=
    ((hd 0 (mem_ball_self one_pos)).mfderivToContinuousLinearEquiv (by simp)).injective
  have hne : A 1 0 * A Complex.I 1 - A Complex.I 0 * A 1 1 ≠ 0 := fun h0 => by
    have k : ∀ i, A (A Complex.I i • 1 - A 1 i • Complex.I) = 0 := fun i => by
      refine PiLp.ext fun j => ?_
      rw [map_sub, map_smul, map_smul, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        first | ring1 | linear_combination h0 | linear_combination -h0
    have e₀ := hA ((k 0).trans (map_zero A).symm)
    have e₁ := hA ((k 1).trans (map_zero A).symm)
    simp [Complex.ext_iff] at e₀ e₁
    have : A 1 = 0 := PiLp.ext fun j => by fin_cases j <;> simp [e₀.2, e₁.2]
    exact one_ne_zero (hA (this.trans (map_zero A).symm))
  simp only [map_neg, PiLp.neg_apply]
  rcases (mul_ne_zero hκ hne).lt_or_gt with h | h
  · linarith
  · exact absurd h hpos

/-- **Parametrisation.** A marked surface homeomorphic to the closed disc is parametrised by the
closed disc bijectively and continuously, the circle over the boundary, with positive frames and
local inverses on the open disc. -/
theorem exists_discParametrisation (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1) :
    ∃ H : ℂ → S.carrier, ContinuousOn H (closedBall 0 1) ∧ BijOn H (closedBall 0 1) univ ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, H z ∈ S.boundary ↔ ‖z‖ = 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ H z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, IsPositiveFrame (H z) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H z (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H z Complex.I) := by
  classical
  set G : ℂ → S.carrier := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then e.symm ⟨z, hz⟩
    else e.symm ⟨0, mem_closedBall_self zero_le_one⟩
  have hG : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), G z = e.symm ⟨z, hz⟩ := fun z hz => dif_pos hz
  have hGc : ContinuousOn G (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2 <| by
    have : (closedBall (0 : ℂ) 1).domRestrict G = e.symm := funext fun z => hG z z.2
    rw [this]
    exact e.symm.continuous
  have hGi : InjOn G (closedBall 0 1) := fun z hz w hw h => by
    rw [hG z hz, hG w hw] at h
    exact congrArg Subtype.val (e.symm.injective h)
  have hGb : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∈ S.boundary ↔ ‖z‖ = 1 := fun z hz => by
    rw [hG z hz, ← norm_eq_one_iff_mem_boundary e, e.apply_symm_apply]
  obtain ⟨G', hc, heq, hi, him, hd⟩ := exists_smooth_disc hGc (hGi.mono ball_subset_closedBall)
    fun z hz => ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (G z)).resolve_right fun h =>
      (mem_ball_zero_iff.1 hz).ne ((hGb z (ball_subset_closedBall hz)).1 h)
  obtain ⟨σ, hσ, hpos⟩ := exists_positive hd
  have hσb : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → σ z ∈ closedBall (0 : ℂ) 1 := fun {z} hz => by
    rw [mem_closedBall_zero_iff, hσ]
    exact mem_closedBall_zero_iff.1 hz
  have hb : ∀ z ∈ closedBall (0 : ℂ) 1, G' z ∈ S.boundary ↔ ‖z‖ = 1 := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · obtain ⟨w, hw, hwz⟩ := him.subset (mem_image_of_mem _ (mem_ball_zero_iff.2 h))
      rw [← hwz, hGb w (ball_subset_closedBall hw)]
      exact iff_of_false (mem_ball_zero_iff.1 hw).ne h.ne
    · rw [heq (mem_sphere_zero_iff_norm.2 h), hGb z hz]
  have hbij : BijOn G' (closedBall 0 1) univ := by
    refine ⟨mapsTo_univ _ _, fun z hz w hw h => ?_, fun x _ => ?_⟩
    · rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h₁ | h₁ <;>
        rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h₂ | h₂
      · exact hi (mem_ball_zero_iff.2 h₁) (mem_ball_zero_iff.2 h₂) h
      · exact absurd ((hb z hz).1 (h ▸ (hb w hw).2 h₂)) h₁.ne
      · exact absurd ((hb w hw).1 (h ▸ (hb z hz).2 h₁)) h₂.ne
      · rw [heq (mem_sphere_zero_iff_norm.2 h₁), heq (mem_sphere_zero_iff_norm.2 h₂)] at h
        exact hGi hz hw h
    · have hx : G (e x) = x := by rw [hG _ (e x).2, Subtype.coe_eta, e.symm_apply_apply]
      rcases (mem_closedBall_zero_iff.1 (e x).2).lt_or_eq with h | h
      · obtain ⟨w, hw, hwx⟩ := him.superset (mem_image_of_mem G (mem_ball_zero_iff.2 h))
        exact ⟨w, ball_subset_closedBall hw, hwx.trans hx⟩
      · exact ⟨_, (e x).2, (heq (mem_sphere_zero_iff_norm.2 h)).trans hx⟩
  refine ⟨G' ∘ σ, hc.comp σ.continuous.continuousOn fun z hz => hσb hz,
    ⟨mapsTo_univ _ _, fun z hz w hw h => σ.injective (hbij.injOn (hσb hz) (hσb hw) h),
      fun x hx => ?_⟩, fun z hz => by rw [comp_apply, hb _ (hσb hz), hσ],
    fun z hz => IsLocalDiffeomorphAt.comp (𝓡∂ 2) S.carrier (σ.toDiffeomorph.isLocalDiffeomorph z)
      (hd (σ z) ?_), hpos⟩
  · obtain ⟨w, hw, hwx⟩ := hbij.surjOn hx
    refine ⟨σ.symm w, ?_, by rw [comp_apply, σ.apply_symm_apply]; exact hwx⟩
    rw [mem_closedBall_zero_iff, ← hσ, σ.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hw
  · rw [mem_ball_zero_iff, hσ]
    exact mem_ball_zero_iff.1 hz

end Canon.MarkedSurface

end
