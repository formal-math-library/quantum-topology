/-
Coframes of a cobordism near its boundary and along a tube.
-/
import Canon.Lemmas.Manifold.CornerNumber.CoframeFamily
import Canon.Lemmas.Manifold.CornerNumber.EndsCoframe
import Canon.Lemmas.Manifold.CornerNumber.Tube
import Canon.Lemmas.Manifold.Pontryagin.CoframeOn

/-!
# Coframes near the boundary and along the tube

Let a cobordism from the three-sphere to `M` have a tube, and let framings of the sphere and of `M`
be given which are the images of one frame `h` of the ball at the ends of the tube.  The coframe of
the collar given by the framings and that of the tube given by `h` agree where both are defined.

## Main results

* `Manifold.TubedCobordism.exists_coframes`.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The differential of the passage from a tube to the collar at one of its ends. -/
theorem hasMFDerivAt_endPoint {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {k : EuclideanSpace ℝ (Fin 3) → N}
    {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hk : MDifferentiableAt (𝓡 3) (𝓡 3) k p.2) {ψ : ℝ → ℝ}
    {c : ℝ} (hψ : HasDerivAt ψ c p.1) (h0 : 0 < ψ p.1) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (halfLineMk (ψ p.1), k p.2)) p
      ((c • ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))).prodMap
        (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓡 3) (𝓡 3) k p.2)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun t : ℝ => halfLineMk (ψ t)) p.1
      (c • ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) := by
    have h := HasMFDerivAt.comp (g := halfLineMk) (f := ψ) p.1
      (hasMFDerivAt_halfLineMk h0) hψ.hasFDerivAt.hasMFDerivAt
    refine h.congr_mfderiv (ContinuousLinearMap.ext fun u => ?_)
    show ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
        ((show ℝ from u) • c) = c •
      ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
        (show ℝ from u)
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul, map_smul]
  refine HasMFDerivAt.congr_mfderiv (h1.prodMap hk.hasMFDerivAt) ?_
  rw [h1.mfderiv]
  rfl

section Ends

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {σ : (p : S) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h : (p : EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}

/-- At the end in `S` the coframe of the collar is that of the tube. -/
theorem endsCoframe_comp_inl {k : EuclideanSpace ℝ (Fin 3) → S}
    (hk : MDifferentiableAt (𝓡 3) (𝓡 3) k w) (ht : 0 < t)
    (hσ : ∀ v, σ (k w) v = mfderiv (𝓡 3) (𝓡 3) k w (h w v)) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (halfLineMk p.1, (Sum.inl (k p.2) : S ⊕ M)))
      (t, w) ∧
    (endsCoframe σ τ (halfLineMk t, Sum.inl (k w))).comp
      (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] BoundingModel from
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners
          (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (halfLineMk p.1, (Sum.inl (k p.2) : S ⊕ M)))
          (t, w)) = neckCoframe h (t, w) := by
  have hc : HasMFDerivAt (𝓡 3) (𝓡 3) (fun x => (Sum.inl (k x) : S ⊕ M)) w
      (mfderiv (𝓡 3) (𝓡 3) k w) := hasMFDerivAt_inl.comp w hk.hasMFDerivAt
  have hj := hasMFDerivAt_endPoint (p := (t, w)) hc.mdifferentiableAt (hasDerivAt_id t) ht
  refine ⟨hj.mdifferentiableAt, ContinuousLinearMap.ext fun v => ?_⟩
  have h1 : (((1 : ℝ) • ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) v.1) = EuclideanSpace.single 0 v.1 := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  have h2 : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 3) (𝓡 3) (fun x => (Sum.inl (k x) : S ⊕ M)) w v.2) =
        σ (k w) (framingCoframe h w v.2) := by
    rw [hc.mfderiv, hσ]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) k w) ((h w).apply_symm_apply v.2).symm
  have h3 : (show BoundingModel from mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (halfLineMk p.1, (Sum.inl (k p.2) : S ⊕ M)))
      (t, w) v) = (EuclideanSpace.single 0 v.1,
        show EuclideanSpace ℝ (Fin 3) from σ (k w) (framingCoframe h w v.2)) :=
    (DFunLike.congr_fun hj.mfderiv v).trans (Prod.ext h1 h2)
  exact (congrArg (endsCoframe σ τ (halfLineMk t, Sum.inl (k w))) h3).trans
    (endsCoframe_inl σ τ _ _ _ _)

/-- At the end in `M` the coframe of the collar is that of the tube. -/
theorem endsCoframe_comp_inr {k : EuclideanSpace ℝ (Fin 3) → M}
    (hk : MDifferentiableAt (𝓡 3) (𝓡 3) k w) (ht : t < 1)
    (hτ : ∀ v, τ (k w) v = mfderiv (𝓡 3) (𝓡 3) k w (h w v)) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (halfLineMk (1 - p.1), (Sum.inr (k p.2) : S ⊕ M)))
      (t, w) ∧
    (endsCoframe σ τ (halfLineMk (1 - t), Sum.inr (k w))).comp
      (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] BoundingModel from
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners
          (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
            (halfLineMk (1 - p.1), (Sum.inr (k p.2) : S ⊕ M)))
          (t, w)) = neckCoframe h (t, w) := by
  have hc : HasMFDerivAt (𝓡 3) (𝓡 3) (fun x => (Sum.inr (k x) : S ⊕ M)) w
      (mfderiv (𝓡 3) (𝓡 3) k w) := hasMFDerivAt_inr.comp w hk.hasMFDerivAt
  have hj := hasMFDerivAt_endPoint (p := (t, w)) hc.mdifferentiableAt
    ((hasDerivAt_id t).const_sub 1) (sub_pos.2 ht)
  refine ⟨hj.mdifferentiableAt, ContinuousLinearMap.ext fun v => ?_⟩
  have h1 : (((-1 : ℝ) • ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) v.1) = EuclideanSpace.single 0 (-v.1) := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  have h2 : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 3) (𝓡 3) (fun x => (Sum.inr (k x) : S ⊕ M)) w v.2) =
        τ (k w) (framingCoframe h w v.2) := by
    rw [hc.mfderiv, hτ]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) k w) ((h w).apply_symm_apply v.2).symm
  have h3 : (show BoundingModel from mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (halfLineMk (1 - p.1), (Sum.inr (k p.2) : S ⊕ M)))
      (t, w) v) = (EuclideanSpace.single 0 (-v.1),
        show EuclideanSpace ℝ (Fin 3) from τ (k w) (framingCoframe h w v.2)) :=
    (DFunLike.congr_fun hj.mfderiv v).trans (Prod.ext h1 h2)
  exact (congrArg (endsCoframe σ τ (halfLineMk (1 - t), Sum.inr (k w))) h3).trans
    (endsCoframe_inr σ τ _ _ _ _)

end Ends

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M} {r b : ℝ}
  {σ : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h : (p : EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

namespace TubedCobordism

variable (W : TubedCobordism o e r)

/-- **Coframes near the boundary and along the tube.** -/
theorem exists_coframes (he : IsEndParametrisation o e) (hr : r ≤ 1) (hb : b < r)
    (hσ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => σ q (EuclideanSpace.single i 1)) univ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    (hh : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => h q (EuclideanSpace.single i 1)) univ)
    (hσe : ∀ w ∈ ball 0 r, ∀ v, σ (W.infinity w) v = mfderiv (𝓡 3) (𝓡 3) W.infinity w (h w v))
    (hτe : ∀ w ∈ ball 0 r, ∀ v, τ (e w) v = mfderiv (𝓡 3) (𝓡 3) e w (h w v)) :
    ∃ ε > 0, (∀ t ∈ Ico 0 ε, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
        W.tube (t, w) = W.cobordism.collar (halfLineMk t, Sum.inl (W.infinity w)) ∧
          W.tube (1 - t, w) = W.cobordism.collar (halfLineMk t, Sum.inr (e w))) ∧
      ∃ Φ Ψ : W.cobordism.carrier → BoundingModel →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3),
        IsCoframeOn boundingCorners Φ (range W.cobordism.collar) ∧
        IsCoframeOn boundingCorners Ψ (W.tube '' (Ioo 0 1 ×ˢ ball 0 r)) ∧
        (∀ p, (Φ (W.cobordism.collar p)).comp (show BoundingModel →L[ℝ] BoundingModel from
          mfderiv boundingCorners boundingCorners W.cobordism.collar p) = endsCoframe σ τ p) ∧
        (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) r, (Ψ (W.tube p)).comp
          (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] BoundingModel from
            mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners W.tube p) = neckCoframe h p) ∧
        ∀ x ∈ W.cobordism.collar '' {p | p.1.1 0 < ε}, x ∈ W.tube '' (Ioo 0 1 ×ˢ ball 0 b) →
          Φ x = Ψ x := by
  have hcont : ContinuousOn e (ball 0 r) := fun w hw =>
    (he.1 ⟨w, ball_subset_ball hr hw⟩).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨ε, hε, hends, hstraight⟩ := W.exists_tube_eq_collar hcont hr hb
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_pushforward_coframeOn (J := boundingCorners) (I := boundingCorners)
    (h := W.cobordism.collar) isOpen_univ (fun p _ => W.cobordism.isLocalDiffeomorph_collar p)
    W.cobordism.injective_collar.injOn (fun p _ => isSmoothCoframeAt_endsCoframe hσ hτ p)
    (fun p _ => isInvertible_endsCoframe σ τ p)
  have hV : IsOpen (Ioo (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) r) :=
    isOpen_Ioo.prod isOpen_ball
  have hV' : Ioo (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ Icc 0 1 ×ˢ ball 0 r :=
    prod_mono_left Ioo_subset_Icc_self
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_pushforward_coframeOn (J := 𝓘(ℝ, ℝ).prod (𝓡 3))
    (I := boundingCorners) (h := W.tube) hV (fun p hp => W.isLocalDiffeomorphOn_tube ⟨p, hp⟩)
    (W.injOn_tube.mono hV') (fun p _ => isSmoothCoframeAt_neckCoframe hh p)
    (fun p _ => isInvertible_neckCoframe h p)
  refine ⟨ε, hε, hends, Φ, Ψ, fun x hx => hΦ x (image_univ ▸ hx), hΨ, fun p => (hΦc p trivial).1,
    fun p hp => (hΨc p hp).1, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ ⟨⟨t, w⟩, ⟨ht, hw⟩, htw⟩
  have hwr : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r := ball_subset_ball hb.le hw
  have hw1 : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := ball_subset_ball hr hwr
  have hsurj : Function.Surjective (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] BoundingModel from
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) boundingCorners W.tube (t, w)) := by
    have hl := W.isLocalDiffeomorphOn_tube ⟨(t, w), ht, hwr⟩
    have := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective
    rwa [← ContinuousLinearEquiv.coe_coe, hl.mfderivToContinuousLinearEquiv_coe] at this
  rw [← htw]
  rcases hstraight p hp t (Ioo_subset_Icc_self ht) w (ball_subset_closedBall hw) htw with
    ⟨htε, rfl⟩ | ⟨htε, rfl⟩
  · obtain ⟨hj, hΘ⟩ := endsCoframe_comp_inl (τ := τ) ((W.isEndParametrisation.1
      ⟨w, hw1⟩).contMDiffAt.mdifferentiableAt (by simp)) ht.1 (hσe w hwr)
    refine coframe_eq_of_comp_eq (g₁ := W.cobordism.collar) (g₂ := W.tube) (p := (t, w))
      ((W.cobordism.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp)) hj ?_ hsurj
      (htw ▸ (hΦc _ trivial).1) (hΨc (t, w) ⟨ht, hwr⟩).1 hΘ
    filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds
      (show (t, w) ∈ Ioo 0 ε ×ˢ ball 0 r from ⟨⟨ht.1, htε⟩, hwr⟩)] with q hq
    exact (hends q.1 (Ioo_subset_Ico_self hq.1) q.2 hq.2).1
  · obtain ⟨hj, hΘ⟩ := endsCoframe_comp_inr (σ := σ) ((he.1
      ⟨w, hw1⟩).contMDiffAt.mdifferentiableAt (by simp)) ht.2 (hτe w hwr)
    refine coframe_eq_of_comp_eq (g₁ := W.cobordism.collar) (g₂ := W.tube) (p := (t, w))
      ((W.cobordism.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp)) hj ?_ hsurj
      (htw ▸ (hΦc _ trivial).1) (hΨc (t, w) ⟨ht, hwr⟩).1 hΘ
    filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds
      (show (t, w) ∈ Ioo (1 - ε) 1 ×ˢ ball 0 r from ⟨⟨by linarith, ht.2⟩, hwr⟩)] with q hq
    have h' := (hends (1 - q.1) ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩ q.2 hq.2).2
    rwa [sub_sub_cancel] at h'

end TubedCobordism

end Manifold

end
