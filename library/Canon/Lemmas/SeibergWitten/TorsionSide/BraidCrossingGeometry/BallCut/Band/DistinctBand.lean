/-
Polar coordinates on the band of two components.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.DistinctBase
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.PlaneNormal

/-!
# The band of two components in polar coordinates

Read in the plane less `0` and `1`, the band of two components has the far part of the second
solid torus around `0`, that of the first around `1`, and a punctured neighbourhood of the joined
component around infinity, all in polar coordinates about these points.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.circleRot`: multiplication by a point of the circle.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_distinctPolar`: the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M} {L' : Link (𝓡 3) Y m}
  {oY : Manifold.Orientation (𝓡 3) Y}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The angle counted from another point. -/
theorem tubeMap_zero (i : Fin n) (b : ℝ) (a : Circle) (w : ℂ) :
    tubeMap T i 0 (a, w) = tubeMap T i b ((Circle.exp b)⁻¹ * a, w) := by
  rw [tubeMap, tubeMap, Circle.exp_zero, one_mul, mul_inv_cancel_left]

/-- Multiplication by a point of the circle. -/
def circleRot (c : Circle) : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := Equiv.mulLeft c
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left

/-- A multiple of a point of the disc in polar coordinates. -/
theorem mul_discPoint (k : ℂ) (c a : Circle) (w : ℂ) :
    k * discPoint (c * a, w) =
      (‖k‖ * (coreRadius w - ‖w‖)) • ((circleRot (Pants.direction k * c) a : Circle) : ℂ) := by
  show k * (((coreRadius w - ‖w‖ : ℝ) : ℂ) * ((c * a : Circle) : ℂ)) =
    (‖k‖ * (coreRadius w - ‖w‖)) • ((Pants.direction k * c * a : Circle) : ℂ)
  conv_lhs => rw [← Pants.norm_smul_direction k]
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- **The band of two components in polar coordinates.** -/
theorem BallSum.exists_distinctPolar (S : BallSum T o L' oY) (hne : S.comp 0 ≠ S.comp 1) :
    ∃ (Φ : Circle × ℂ → Y) (γ : Fin 3 → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (ρ : Fin 3 → ℝ → ℝ)
      (V : Circle × ℂ → Y) (η : ℝ), 0 < η ∧
      (∀ p : Circle × ℂ, p.2 ≠ 0 → p.2 ≠ 1 →
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ p) ∧
      InjOn Φ {p | p.2 ≠ 0 ∧ p.2 ≠ 1} ∧
      Φ '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} = S.toFun '' S.band ∧
      (∀ (a : Circle) (w : ℂ), 1 ≤ ‖w‖ →
        S.toFun (tubeMap T (S.comp 0) 0 (a, w)) =
          Φ (Pants.direction w, 1 + ρ 0 ‖w‖ • (γ 0 a : ℂ)) ∧
        0 < ρ 0 ‖w‖ ∧ ρ 0 ‖w‖ < 1 / 4) ∧
      (∀ (a : Circle) (w : ℂ), 1 ≤ ‖w‖ →
        S.toFun (tubeMap T (S.comp 1) 0 (a, w)) =
          Φ (Pants.direction w, 0 + ρ 1 ‖w‖ • (γ 1 a : ℂ)) ∧
        0 < ρ 1 ‖w‖ ∧ ρ 1 ‖w‖ < 1 / 2) ∧
      (∀ p : Circle × ℂ, ‖p.2‖ < η →
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ V p) ∧
      InjOn V {p | ‖p.2‖ < η} ∧
      (∀ a : Circle, V (a, 0) ∈ L'.carrier ∧
        V (a, 0) ∈ S.toFun '' ((⋃ k, range (T (S.comp k))) \ S.openBalls)) ∧
      (∀ (a : Circle) (w : ℂ), w ≠ 0 → ‖w‖ < η →
        V (a, w) = Φ (Pants.direction w, 0 + ρ 2 ‖w‖ • (γ 2 a : ℂ)) ∧
        0 < ρ 2 ‖w‖ ∧ 2 < ρ 2 ‖w‖) ∧
      S.toFun '' (((⋃ k, range (T (S.comp k))) ∩ L₀.carrier) \ S.openBalls) ⊆
        range fun a : Circle => V (a, 0) := by
  obtain ⟨K, J, Ω, d, hd0, hd1, hKd, hKi, hKimg, hsep, hends, hΩ, hΩ0, hJd, hJi, hcore, hcover,
    hJK⟩ := S.exists_distinctBase hne
  set r₀ : ℝ := √2 - 1 with hr₀
  have hr0 : 0 < r₀ := sub_pos.2 ((Real.lt_sqrt zero_le_one).2 (by norm_num))
  have hr01 : r₀ < 1 := by
    rw [hr₀, sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]
    norm_num
  -- the two ends stay apart a little further
  have hcont : ContinuousOn (fun x => ‖discMoebius d x‖) (ball 0 1) := fun x hx =>
    ((discMoebius_spec hd0.le hd1 (mem_ball_zero_iff.1 hx).le).1.continuousAt.norm
      ).continuousWithinAt
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_thickening_subset_open
    (hcont.isOpen_inter_preimage isOpen_ball isOpen_Ioi)
    (fun x hx => ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt hr01),
      hsep x (mem_closedBall_zero_iff.1 hx)⟩)
  rw [thickening_closedBall hδ hr0.le] at hδU
  have hball : ∀ x ∈ ball (0 : ℂ) (δ + r₀), ‖x‖ < 1 ∧ r₀ < ‖discMoebius d x‖ := fun x hx =>
    ⟨mem_ball_zero_iff.1 (hδU hx).1, (hδU hx).2⟩
  obtain ⟨N, hNs, hNt, k₀, k₁, hk₀, hk₁, hb₀, hb₁, hN₀, hN₁, η, hη, s, hNout⟩ :=
    exists_discNormal (μ := discMoebius d) hr0 (show r₀ < δ + r₀ by linarith)
      (fun x hx => (discMoebius_spec hd0.le hd1 (hball x hx).1.le).1)
      (fun x hx y hy e => (discMoebius_spec hd0.le hd1 (hball x hx).1.le).2.2.2 y
        (hball y hy).1.le e)
      (fun x hx => (discMoebius_spec hd0.le hd1 (hball x hx).1.le).2.1)
      (hasDerivAt_discMoebius (by simp)) (div_ne_zero (sq_sub_one_ne_zero hd0.le hd1) (by simp))
      (discMoebius_zero d) hd0 (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨mem_ball_zero_iff.2
          ((discMoebius_spec hd0.le hd1 (hball x hx).1.le).2.2.1 (hball x hx).1),
          fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 (hball x hx).2)⟩)
  have hsrc : ∀ {z : ℂ}, z ≠ 0 → z ≠ 1 → z ∈ N.target := fun h h' => by
    rw [hNt]
    exact ⟨h, h'⟩
  have hmem : ∀ {z : ℂ}, z ≠ 0 → z ≠ 1 →
      N.symm z ≠ 0 ∧ ‖N.symm z‖ < 1 ∧ N.symm z ≠ (d : ℂ) := fun h h' => by
    have h2 := N.map_target (hsrc h h')
    rw [hNs] at h2
    exact h2
  let Φ : Circle × ℂ → Y := fun p => K (p.1, N.symm p.2)
  have hΦ : ∀ (b : Circle) {u : ℂ}, u ∈ N.source → K (b, u) = Φ (b, N u) := fun b u hu => by
    show _ = K (b, N.symm (N u))
    erw [N.left_inv hu]
  -- a tube about the joined component
  obtain ⟨U, W, hU, hW, hUu, hW0, hUW⟩ := generalized_tube_lemma (s := (univ : Set Circle))
    isCompact_univ (isCompact_singleton (x := (0 : ℂ))) hΩ (fun p hp => by
      rw [show p = (p.1, (0 : ℂ)) from Prod.ext rfl hp.2]
      exact hΩ0 _)
  obtain ⟨η₁, hη₁, hη₁W⟩ := Metric.isOpen_iff.1 hW 0 (hW0 rfl)
  let η₂ := min η (1 - d)
  have hη₂ : 0 < η₂ := lt_min hη (sub_pos.2 hd1)
  have hnear : ∀ p : Circle × ℂ, ‖p.2‖ < min η₁ η₂ → p ∈ Ω := fun p hp =>
    hUW ⟨hUu (mem_univ _), hη₁W (mem_ball_zero_iff.2 (hp.trans_le (min_le_left _ _)))⟩
  let e₀ := Pants.direction k₁ * (Circle.exp (S.base 0))⁻¹
  let e₁ := Pants.direction k₀ * (Circle.exp (S.base 1))⁻¹
  refine ⟨Φ, ![circleRot e₀, circleRot e₁, Diffeomorph.refl _ _ _],
    ![fun r => ‖k₁‖ * (√(1 + r ^ 2) - r), fun r => ‖k₀‖ * (√(1 + r ^ 2) - r),
      fun r => s (√(1 + r ^ 2) - r) * (√(1 + r ^ 2) - r)], J, min η₁ η₂, lt_min hη₁ hη₂,
    fun p h0 h1 => ?_, ?_, ?_, fun a w hw => ?_, fun a w hw => ?_, fun p hp => hJd p (hnear p hp),
    hJi.mono fun p hp => hnear p hp, hcore, fun a w hw0 hw => ?_, hcover⟩
  · refine IsLocalDiffeomorphAt.comp (𝓡 3) Y ?_ (hKd _ (hmem h0 h1).1 (hmem h0 h1).2.1
      (hmem h0 h1).2.2)
    exact ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
      (PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ N.symm (hsrc h0 h1))
  · rintro p ⟨h0, h1⟩ p' ⟨h0', h1'⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hKi (hmem h0 h1) (hmem h0' h1') e)
    exact Prod.ext e1 (N.symm.injOn (hsrc h0 h1) (hsrc h0' h1') e2)
  · rw [← hKimg]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨h0, h1⟩, rfl⟩
      exact ⟨_, hmem h0 h1, rfl⟩
    · rintro _ ⟨⟨b, u⟩, hu, rfl⟩
      have hu' : u ∈ N.source := by
        rw [hNs]
        exact hu
      refine ⟨(b, N u), ?_, (hΦ b hu').symm⟩
      have h := N.map_source hu'
      rw [hNt] at h
      exact h
  · have hle := coreRadius_sub_norm_le hw
    have hpos := coreRadius_sub_norm_pos w
    set q : Circle × ℂ := ((Circle.exp (S.base 0))⁻¹ * a, w)
    have hn : ‖discPoint q‖ ≤ r₀ := (norm_discPoint q).trans_le hle
    have hmb := hsep _ hn
    have hsrc0 : discMoebius d (discPoint q) ∈ N.source := by
      rw [hNs]
      refine ⟨norm_pos_iff.1 (hr0.trans hmb), (discMoebius_spec hd0.le hd1
        (hn.trans hr01.le)).2.2.1 (hn.trans_lt hr01), fun e => discPoint_ne_zero q ?_⟩
      exact (discMoebius_spec hd0.le hd1 (hn.trans hr01.le)).2.2.2 0 (by simp)
        (e.trans (discMoebius_zero d).symm)
    refine ⟨?_, mul_pos (norm_pos_iff.2 hk₁) hpos,
      (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt hb₁⟩
    rw [tubeMap_zero _ (S.base 0), (hends _ w hw).2, hΦ _ hsrc0,
      hN₁ _ hn, mul_discPoint]
    rfl
  · have hle := coreRadius_sub_norm_le hw
    have hpos := coreRadius_sub_norm_pos w
    set q : Circle × ℂ := ((Circle.exp (S.base 1))⁻¹ * a, w)
    have hn : ‖discPoint q‖ ≤ r₀ := (norm_discPoint q).trans_le hle
    have hsrc1 : discPoint q ∈ N.source := by
      rw [hNs]
      refine ⟨discPoint_ne_zero q, hn.trans_lt hr01, fun e => ?_⟩
      have h := hsep 0 (by rw [norm_zero]; exact hr0.le)
      rw [discMoebius_zero, ← e] at h
      exact absurd hn (not_le.2 h)
    refine ⟨?_, mul_pos (norm_pos_iff.2 hk₀) hpos,
      (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_lt hb₀⟩
    rw [tubeMap_zero _ (S.base 1), (hends _ w hw).1, hΦ _ hsrc1,
      hN₀ _ hn, mul_discPoint, zero_add]
    rfl
  · have hn := norm_discPoint (a, w)
    have hlt := norm_discPoint_lt_one (q := (a, w)) hw0
    have hbig : 1 - η < ‖discPoint (a, w)‖ := by
      rw [hn]
      linarith [one_le_coreRadius w, hw.trans_le (min_le_right η₁ η₂), min_le_left η (1 - d)]
    obtain ⟨hspos, hNu, h2⟩ := hNout _ hbig hlt
    have hρ : 0 < s (coreRadius w - ‖w‖) * (coreRadius w - ‖w‖) :=
      mul_pos (hn ▸ hspos) (coreRadius_sub_norm_pos w)
    have hval : N (discPoint (a, w)) =
        (s (coreRadius w - ‖w‖) * (coreRadius w - ‖w‖)) • (a : ℂ) := by
      rw [hNu, hn, discPoint, ← Complex.real_smul, smul_smul]
    refine ⟨?_, hρ, ?_⟩
    · rw [hJK (a, w) hw0]
      by_cases hsrc2 : discPoint (a, w) ∈ N.source
      · rw [hΦ _ hsrc2, hval, zero_add]
        rfl
      · exfalso
        refine hsrc2 ?_
        rw [hNs]
        refine ⟨discPoint_ne_zero _, hlt, fun e => ?_⟩
        have h1 := hn.symm.trans (congrArg norm e)
        rw [Complex.norm_real, Real.norm_of_nonneg hd0.le] at h1
        linarith [one_le_coreRadius w, hw.trans_le (min_le_right η₁ η₂), min_le_right η (1 - d)]
    · rw [hval, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ.le] at h2
      exact h2

end SeibergWitten.TorsionSide.BallCut

end
