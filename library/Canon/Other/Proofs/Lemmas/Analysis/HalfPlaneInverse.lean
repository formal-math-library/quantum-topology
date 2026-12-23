import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The inverse function theorem at the edge of a half plane

A map of a half plane into a half plane, smooth up to the edge, which carries only the edge to the
edge and has an invertible differential at a point of the edge, is there a bijection of half discs
with smooth inverse.

## Main results

* `Canon.exists_halfPlane_inverse`
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology ContDiff

namespace Canon

/-- A map of the half plane `0 ≤ z 0` to the half plane `0 ≤ t`, smooth up to the edge, respecting
the edges and with bijective differential at a point of the edge, has there a smooth inverse on a
half disc. -/
theorem exists_halfPlane_inverse {h : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ}
    {N : Set (EuclideanSpace ℝ (Fin 2))} (hN : IsOpen N) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ N) (h0 : z₀ 0 = 0) (hs : ContDiffOn ℝ ∞ h (N ∩ {z | 0 ≤ z 0}))
    (hedge : ∀ z ∈ N, 0 ≤ z 0 → 0 ≤ (h z).2 ∧ ((h z).2 = 0 ↔ z 0 = 0))
    (hd : Bijective (fderivWithin ℝ h {z | 0 ≤ z 0} z₀)) :
    ∃ r > 0, ∃ δ > 0, ∃ u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), ball z₀ r ⊆ N ∧
      ContDiffOn ℝ ∞ u (ball (h z₀) δ ∩ {p | 0 ≤ p.2}) ∧
      (∀ p ∈ ball (h z₀) δ ∩ {p | 0 ≤ p.2}, u p ∈ ball z₀ r ∩ {z | 0 ≤ z 0} ∧ h (u p) = p) ∧
      InjOn h (ball z₀ r ∩ {z | 0 ≤ z 0}) := by
  set H : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0}
  have hproj : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 := PiLp.continuous_apply 2 _ 0
  have hHc : Convex ℝ H := convex_halfSpace_ge
    ⟨fun x y => by simp, fun c x => by simp⟩ 0
  have hHi : ({z | 0 < z 0} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ interior H :=
    interior_maximal (fun z hz => (show (0 : ℝ) < z 0 from hz).le)
      (isOpen_lt continuous_const hproj)
  have hHu : UniqueDiffOn ℝ H := uniqueDiffOn_convex hHc
    ⟨EuclideanSpace.single 0 1, hHi (show (0 : ℝ) < EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 0
      by simp)⟩
  have hu : UniqueDiffOn ℝ (N ∩ H) := inter_comm H N ▸ hHu.inter hN
  have hz₀H : z₀ ∈ H := (show (0 : ℝ) ≤ z₀ 0 from h0.ge)
  set D := fun z => fderivWithin ℝ h H z
  have hD : ∀ z ∈ N ∩ H, HasFDerivWithinAt h (D z) H z := fun z hz => by
    have h1 := (hs z hz).differentiableWithinAt (by simp)
    rw [inter_comm, differentiableWithinAt_inter (hN.mem_nhds hz.1)] at h1
    exact h1.hasFDerivWithinAt
  have hDc : ContinuousOn D (N ∩ H) :=
    (hs.continuousOn_fderivWithin hu (by simp)).congr fun z hz => by
      rw [inter_comm, fderivWithin_inter (hN.mem_nhds hz.1)]
  set L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (D z₀).toLinearMap hd).toContinuousLinearEquiv
  have hL : (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) = D z₀ := by
    ext v : 1
    rfl
  set M := ‖(L.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ + 1
  have hM : 0 < M := by positivity
  have hLM : ∀ v, ‖v‖ ≤ M * ‖D z₀ v‖ := fun v => by
    have := (L.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).le_opNorm (L v)
    rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at this
    rw [← hL, ContinuousLinearEquiv.coe_coe]
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  -- a small half disc
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ N ∧ (z ∈ H → ‖D z - D z₀‖ ≤ 1 / (2 * M) ∧ (D z).IsInvertible) := by
    have hc := hDc z₀ ⟨hz₀, hz₀H⟩
    have h1 : ∀ᶠ z in 𝓝[N ∩ H] z₀, ‖D z - D z₀‖ ≤ 1 / (2 * M) ∧ (D z).IsInvertible := by
      refine (hc.eventually (closedBall_mem_nhds _ (show (0 : ℝ) < 1 / (2 * M) by positivity))).and
        (hc.eventually (show range ((↑) : (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) →
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) ∈ 𝓝 (D z₀) from hL ▸ ContinuousLinearEquiv.nhds L))
        |>.mono fun z hz => ⟨?_, hz.2⟩
      exact (dist_eq_norm (D z) (D z₀)) ▸ mem_closedBall.1 hz.1
    filter_upwards [hN.eventually_mem hz₀, eventually_nhdsWithin_iff.1 h1] with z hz h
    exact ⟨hz, fun hzH => h ⟨hz, hzH⟩⟩
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  set K := closedBall z₀ r ∩ H
  have hKN : K ⊆ N ∩ H := fun z hz => ⟨(hrK hz.1).1, hz.2⟩
  have hKc : IsCompact K :=
    (isCompact_closedBall z₀ r).inter_right (isClosed_le continuous_const hproj)
  have hanti : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ 2 * M * ‖h a - h b‖ := fun a ha b hb => by
    have h1 := ((convex_closedBall z₀ r).inter hHc).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hD z (hKN hz)).mono inter_subset_right)
      (fun z hz => ((hrK hz.1).2 hz.2).1) hb ha
    have h2 := hLM (a - b)
    have h3 : ‖D z₀ (a - b)‖ ≤ ‖h a - h b‖ + 1 / (2 * M) * ‖a - b‖ := by
      linarith [norm_le_norm_add_norm_sub' (D z₀ (a - b)) (h a - h b),
        norm_sub_rev (D z₀ (a - b)) (h a - h b)]
    have h4 : M * (1 / (2 * M) * ‖a - b‖) = ‖a - b‖ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h3 hM.le]
  have hinj : InjOn h K := fun a ha b hb e => by
    simpa [e, sub_eq_zero] using hanti a ha b hb
  set q := h z₀
  set δ := r / (4 * M)
  have hδ : 0 < δ := by positivity
  have hnear : ∀ z ∈ K, h z ∈ ball q δ → z ∈ ball z₀ r := fun z hz hq => by
    rw [mem_ball, dist_eq_norm] at hq ⊢
    calc ‖z - z₀‖ ≤ 2 * M * ‖h z - q‖ := hanti z hz z₀ ⟨mem_closedBall_self hr.le, hz₀H⟩
      _ < 2 * M * δ := by gcongr
      _ = r / 2 := by simp only [δ]; field_simp; ring
      _ ≤ r := by linarith
  -- the open half disc is covered
  set U := h '' (ball z₀ r ∩ {z | 0 < z 0})
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun p ⟨z, hz, hzp⟩ => by
    have hzK : z ∈ K := ⟨ball_subset_closedBall hz.1, (show (0 : ℝ) < z 0 from hz.2).le⟩
    have hzH : H ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 (hHi hz.2)
    obtain ⟨A, hA⟩ := ((hrK hzK.1).2 hzK.2).2
    have hzs : ContDiffAt ℝ ∞ h z := hs.contDiffAt (inter_mem (hN.mem_nhds (hKN hzK).1) hzH)
    have hst : HasStrictFDerivAt h (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) z :=
      hzs.hasStrictFDerivAt' (hA ▸ (hD z (hKN hzK)).hasFDerivAt hzH) (by simp)
    rw [← hzp, ← hst.map_nhds_eq_of_equiv]
    exact image_mem_map ((isOpen_ball.inter (isOpen_lt continuous_const hproj)).mem_nhds hz)
  have himc : IsClosed (h '' K) :=
    (hKc.image_of_continuousOn (hs.continuousOn.mono hKN)).isClosed
  set Ω := ball q δ ∩ {p : ℝ × ℝ | 0 < p.2}
  have hΩ : Ω ⊆ h '' K := by
    refine subset_trans ?_ (image_mono (show ball z₀ r ∩ {z | 0 < z 0} ⊆ K from fun z hz =>
      ⟨ball_subset_closedBall hz.1, (show (0 : ℝ) < z 0 from hz.2).le⟩))
    refine ((convex_ball q δ).inter (convex_halfSpace_gt (f := fun p : ℝ × ℝ => p.2)
      ⟨fun x y => rfl, fun c x => rfl⟩ 0)).isPreconnected.subset_left_of_subset_union hU
      himc.isOpen_compl (disjoint_compl_right.mono_left (show U ⊆ h '' K from image_mono
        fun z hz => ⟨ball_subset_closedBall hz.1, (show (0 : ℝ) < z 0 from hz.2).le⟩))
      (fun p hp => ?_) ?_
    · rcases em (p ∈ h '' K) with ⟨z, hz, hzp⟩ | hn
      · left
        refine ⟨z, ⟨hnear z hz (hzp ▸ hp.1), ?_⟩, hzp⟩
        refine lt_of_le_of_ne (show (0 : ℝ) ≤ z 0 from hz.2) fun e => ?_
        exact (show (0 : ℝ) < p.2 from hp.2).ne' (hzp ▸ ((hedge z (hKN hz).1 hz.2).2.2 e.symm))
      · exact Or.inr hn
    · set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => z₀ + s • EuclideanSpace.single 0 1
      have hγ : Tendsto γ (𝓝[>] 0) (𝓝[K] z₀) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 z₀
            (by simp)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hr] with s hs'
          refine ⟨?_, show (0 : ℝ) ≤ γ s 0 by simp [γ, h0, hs'.1.le]⟩
          simp [γ, norm_smul, abs_of_pos hs'.1, hs'.2.le]
      have hlim : Tendsto (fun s => h (γ s)) (𝓝[>] 0) (𝓝 q) :=
        ((hs.continuousOn.mono hKN) z₀ ⟨mem_closedBall_self hr.le, hz₀H⟩).tendsto.comp hγ
      obtain ⟨s, ⟨hsq, hsK⟩, hs0⟩ := (((hlim.eventually (ball_mem_nhds q hδ)).and
        (hγ.eventually self_mem_nhdsWithin)).and self_mem_nhdsWithin).exists
      have hpos : 0 < γ s 0 := by simpa [γ, h0] using hs0
      exact ⟨h (γ s), ⟨hsq, lt_of_le_of_ne (hedge _ (hKN hsK).1 hsK.2).1
        fun e => hpos.ne' ((hedge _ (hKN hsK).1 hsK.2).2.1 e.symm)⟩, γ s,
        ⟨hnear _ hsK hsq, hpos⟩, rfl⟩
  set J := ball q δ ∩ {p : ℝ × ℝ | 0 ≤ p.2}
  have hJ : J ⊆ h '' K := fun p hp => himc.closure_subset_iff.2 hΩ <|
    mem_closure_of_tendsto (f := fun s : ℝ => p + (0, s)) (b := 𝓝[>] (0 : ℝ))
      ((Continuous.tendsto' (by fun_prop) 0 p (by simp)).mono_left nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin, ((Continuous.tendsto' (f := fun s : ℝ => p + (0, s))
          (by fun_prop) 0 p (by simp)).mono_left nhdsWithin_le_nhds).eventually
            (isOpen_ball.mem_nhds hp.1)] with s hs' hb
        exact ⟨hb, show (0 : ℝ) < p.2 + s from
          add_pos_of_nonneg_of_pos (show (0 : ℝ) ≤ p.2 from hp.2) hs'⟩)
  set u := invFunOn h K
  have hu' : ∀ p ∈ J, u p ∈ K ∧ h (u p) = p := fun p hp => invFunOn_pos (hJ hp)
  have hmaps : MapsTo u J (ball z₀ r ∩ H) := fun p hp =>
    ⟨hnear _ (hu' p hp).1 ((hu' p hp).2.symm ▸ hp.1), (hu' p hp).1.2⟩
  have huc : ContinuousOn u J := (LipschitzOnWith.of_dist_le' (K := 2 * M) fun a ha b hb => by
    have := hanti _ (hu' a ha).1 _ (hu' b hb).1
    rwa [(hu' a ha).2, (hu' b hb).2, ← dist_eq_norm, ← dist_eq_norm] at this).continuousOn
  refine ⟨r, hr, δ, hδ, u, fun z hz => (hrK (ball_subset_closedBall hz)).1, ?_,
    fun p hp => ⟨hmaps hp, (hu' p hp).2⟩,
    hinj.mono (inter_subset_inter_left _ ball_subset_closedBall)⟩
  have hJu : UniqueDiffOn ℝ J := by
    rw [show J = {p : ℝ × ℝ | 0 ≤ p.2} ∩ ball q δ from inter_comm _ _,
      show {p : ℝ × ℝ | 0 ≤ p.2} = univ ×ˢ Ici (0 : ℝ) by ext; simp]
    exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)).inter isOpen_ball
  refine contDiffOn_of_comp_eq_of_isInvertible hJu
    (inter_comm H (ball z₀ r) ▸ hHu.inter isOpen_ball) contDiffOn_id
    (hs.mono fun z hz => hKN ⟨ball_subset_closedBall hz.1, hz.2⟩) huc hmaps
    (fun p hp => (hu' p hp).2) fun w hw => ?_
  rw [inter_comm, fderivWithin_inter (isOpen_ball.mem_nhds hw.1)]
  exact ((hrK (ball_subset_closedBall hw.1)).2 hw.2).2

end Canon

end
