/-
The zeros of solutions near the sheets of a holomorphic current in a flat tube.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.WeightedCurve.GraphCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SheetCount
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatLine
import Canon.Lemmas.SeibergWitten.VortexPosition.StableTube
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickLimit

/-!
# Zeros near sheets

In a flat tube about an elliptic orbit a holomorphic current has sheets. If the zeros of
trajectories of the Seiberg-Witten equations converge to the current, then in each fibre of the tube
they are near the sheets, with the same numbers on circles.

## Main result

* `SeibergWitten.VortexPosition.HasThickLimit.eventually_hasRootsNear`
-/

open Complex EmbeddedContact Filter Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine Topology
open SeibergWitten.VortexSurface (IsReebFrame imQ_mul_orbitSpinor norm_orbitSpinor orbitSpinor)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {E : ℝ} {r a : ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ} {𝒞 : Set (ℝ × Y) →₀ ℕ}
  (h : HasThickLimit he u v b α E r a z p m 𝒞) {T : LinearTube e} {ν : ℝ} {N : ℕ}
  {B : Fin N → ℂ → ℂ} {R ε s t : ℝ}

omit [CompactSpace Y] [T2Space Y] in
include h in
/-- The spinors are small only near the sheets. -/
theorem HasThickLimit.eventually_exists_norm_sub_lt
    (hB : ∀ i, ContinuousOn (B i) (re ⁻¹' Icc s t)) (hR : R < T.radius)
    (hBR : ∀ i, ∀ b : ℂ, b.re ∈ Icc s t → ‖B i b‖ ≤ R)
    (hm : ∀ b x : ℂ, b.re ∈ Icc s t → ‖x‖ ≤ R →
      (currentWeight 𝒞 (T.flatBox ν (b, x)) ≠ 0 ↔ ∃ i, B i b = x)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b x : ℂ, b.re ∈ Icc s t → ‖x‖ ≤ R →
      raise (a n) (T.flatBox ν (b, x)) ∈ smallSet he u v (z n) → ∃ i, ‖x - B i b‖ < ε := by
  obtain ⟨c, -, hc⟩ := h.exists_isBrokenLimit
  let K : Set ℂ := Icc s t ×ℂ Icc 0 T.period
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  let Q : Set (ℂ × ℂ) := {c | c ∈ K ×ˢ closedBall 0 R ∧ ∀ i, ε ≤ ‖c.2 - B i c.1‖}
  have hQ : IsCompact Q := by
    have h1 : ContinuousOn (fun (c : ℂ × ℂ) i => ‖c.2 - B i c.1‖) (K ×ˢ closedBall 0 R) :=
      continuousOn_pi.2 fun i => (continuousOn_snd.sub ((hB i).comp continuousOn_fst
        fun c hc => hc.1.1)).norm
    exact (hK.prod (isCompact_closedBall 0 R)).of_isClosed_subset (h1.preimage_isClosed_of_isClosed
      (hK.prod (isCompact_closedBall 0 R)).isClosed (isClosed_Ici (a := fun _ => ε)))
        inter_subset_left
  have hQK (c : ℂ × ℂ) (hc : c ∈ Q) : c.1.re ∈ Icc s t ∧ ‖c.2‖ ≤ R :=
    ⟨hc.1.1.1, mem_closedBall_zero_iff.1 hc.1.2⟩
  have h0 := (hc.tendstoCurve 0).eventually_notMem (T.flatBox ν '' Q)
    (hQ.image_of_continuousOn ((LinearTube.contMDiffOn_flatBox T ν).continuousOn.mono fun c hc =>
      (hQK c hc).2.trans_lt hR)) (subset_univ _) ?_
  · filter_upwards [h0] with n hn b x hb hx hZ
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico T.period_pos b.im 0
    obtain ⟨b', hb'⟩ : ∃ b' : ℂ, b' = b + k * T.period * I := ⟨_, rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, θ = exp ((-k : ℤ) * (ν * T.period : ℝ) * I) := ⟨_, rfl⟩
    have hθ1 : ‖θ‖ = 1 := by
      rw [hθ, ← ofReal_intCast, ← ofReal_mul, norm_exp_ofReal_mul_I]
    have hθ0 : θ ≠ 0 := norm_ne_zero_iff.1 (hθ1 ▸ one_ne_zero)
    have h1 (x : ℂ) (hx : ‖x‖ ≤ R) : T.flatBox ν (b, x) = T.flatBox ν (b', θ * x) := by
      rw [hθ, ← LinearTube.flatBox_add_zsmul T ν _ _ (hx.trans_lt hR), hb']
      congr 2
      push_cast
      ring
    have hb'K : b' ∈ K := by
      refine ⟨?_, ?_⟩
      · simpa [hb'] using hb
      · simpa [hb'] using Ico_subset_Icc_self hk
    have h2 : (b', θ * x) ∉ Q := fun h2 => hn _ (mem_image_of_mem _ h2) (h1 x hx ▸ hZ)
    have h3 : ‖θ * x‖ ≤ R := by rwa [norm_mul, hθ1, one_mul]
    obtain ⟨i, hi⟩ : ∃ i, ‖θ * x - B i b'‖ < ε := by
      by_contra! h4
      exact h2 ⟨⟨hb'K, mem_closedBall_zero_iff.2 h3⟩, h4⟩
    have h4 : ‖θ⁻¹ * B i b'‖ ≤ R := by
      rw [norm_mul, norm_inv, hθ1, inv_one, one_mul]
      exact hBR i b' hb'K.1
    obtain ⟨j, hj⟩ := (hm b (θ⁻¹ * B i b') hb h4).1 (by
      rw [h1 _ h4, mul_inv_cancel_left₀ hθ0]
      exact (hm _ _ hb'K.1 (hBR i b' hb'K.1)).2 ⟨i, rfl⟩)
    refine ⟨j, ?_⟩
    rw [hj]
    have h5 : x - θ⁻¹ * B i b' = θ⁻¹ * (θ * x - B i b') := by
      rw [mul_sub, inv_mul_cancel_left₀ hθ0]
    rwa [h5, norm_mul, norm_inv, hθ1, inv_one, one_mul]
  · rintro _ ⟨c, hc, rfl⟩
    by_contra h1
    obtain ⟨i, hi⟩ := (hm c.1 c.2 (hQK c hc).1 (hQK c hc).2).1 h1
    have h2 := hc.2 i
    rw [hi, sub_self, norm_zero] at h2
    exact h2.not_gt hε

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The flat coordinates of a smaller tube as a smooth map of the plane. -/
theorem _root_.SeibergWitten.VortexLine.LinearTube.exists_contMDiff_eq_flatBox (T : LinearTube e)
    (ν : ℝ) (hR0 : 0 < R) (hR : R < T.radius) : ∃ G : ℂ × ℂ → ℝ × Y,
      ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G ∧
        ∀ b x, ‖x‖ ≤ R → G =ᶠ[𝓝 (b, x)] T.flatBox ν := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR0.ne'
  obtain ⟨g, hg, hgR, hg1⟩ := exists_contDiff_eventuallyEq_id (isOpen_ball (x := (0 : ℂ)))
    (closedBall_subset_ball ((one_lt_div hR0).2 hR))
  have h1 : ContDiff ℝ ∞ fun c : ℂ × ℂ => (c.1, R * g ((R : ℂ)⁻¹ * c.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_snd)))
  refine ⟨fun c => T.flatBox ν (c.1, R * g ((R : ℂ)⁻¹ * c.2)), contMDiffOn_univ.1
    ((LinearTube.contMDiffOn_flatBox T ν).comp h1.contMDiff.contMDiffOn fun c _ => ?_),
    fun b x hx => ?_⟩
  · have h2 := mem_ball_zero_iff.1 (hgR ((R : ℂ)⁻¹ * c.2))
    change ‖R * g ((R : ℂ)⁻¹ * c.2)‖ < T.radius
    rwa [norm_mul, norm_real, Real.norm_of_nonneg hR0.le, mul_comm, ← lt_div_iff₀ hR0]
  · have h2 : ‖(R : ℂ)⁻¹ * x‖ ≤ 1 := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hR0.le, inv_mul_le_iff₀ hR0, mul_one]
      exact hx
    have h3 : Tendsto (fun c : ℂ × ℂ => (R : ℂ)⁻¹ * c.2) (𝓝 (b, x)) (𝓝 ((R : ℂ)⁻¹ * x)) :=
      (continuous_const.mul continuous_snd).tendsto (b, x)
    filter_upwards [h3.eventually (hg1 _ h2)] with c hc
    rw [hc, id, mul_inv_cancel_left₀ hR']

open Classical in
include h in
/-- **The zeros are near the sheets**, with the same numbers on circles. -/
theorem HasThickLimit.eventually_hasRootsNear
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hα : IsReebFrame o he α v)
    (hT : T.IsAdapted he u v b) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hst : re ⁻¹' Icc s t ⊆ Ω) (hs : s ≤ t)
    (hB : ∀ i, DifferentiableOn ℂ (B i) Ω) (hR0 : 0 < R) (hR : R < T.radius) {R' κ : ℝ}
    (hR' : R' < R) (hBR : ∀ i, ∀ b : ℂ, b.re ∈ Icc s t → ‖B i b‖ ≤ R') (hm : ∀ b ∈ Ω, ∀ x, ‖x‖ ≤ R →
      currentWeight 𝒞 (T.flatBox ν (b, x)) = ({i | B i b = x} : Finset (Fin N)).card)
    (hκ : 0 < κ) (hsep : ∀ i j, (∀ b ∈ Ω, B i b = B j b) ∨
      ∀ b : ℂ, b.re ∈ Icc s t → κ ≤ ‖B i b - B j b‖) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : ℂ, b.re ∈ Icc s t → HasRootsNear (fun x => lineCoordinate he u v (z n)
      (T.flatBox ν) (fun _ => orbitSpinor 1) (b + a n, x)) R ε (B · b) := by
  have hX := isTamedStructure_leftMul hα
  obtain ⟨c, hc, hlim⟩ := h.exists_isBrokenLimit
  obtain ⟨G, hG, hGR⟩ := T.exists_contMDiff_eq_flatBox ν hR0 hR
  obtain ⟨ε', hε', hε1, hε2, hε3⟩ : ∃ ε' > 0, ε' ≤ ε ∧ 4 * ε' ≤ κ ∧ R' + ε' ≤ R := by
    refine ⟨min ε (min (κ / 4) (R - R')), by positivity, min_le_left _ _, ?_, ?_⟩ <;>
      linarith [min_le_right ε (min (κ / 4) (R - R')), min_le_left (κ / 4) (R - R'),
        min_le_right (κ / 4) (R - R')]
  have hb₀ : (s : ℂ).re ∈ Icc s t := by simpa using hs
  have hm' (b x : ℂ) (hb : b.re ∈ Icc s t) (hx : ‖x‖ ≤ R) :
      currentWeight 𝒞 (T.flatBox ν (b, x)) ≠ 0 ↔ ∃ i, B i b = x := by
    rw [hm b (hst hb) x hx, Finset.card_ne_zero]
    simp [Finset.Nonempty]
  -- small discs across the sheets in one fibre
  have h1 (i : Fin N) : ∀ᶠ n in atTop, c n (fun ζ => raise (a n) (G (s, B i s + ε' * ζ))) =
      (({j | B j s = B i s} : Finset (Fin N)).card : ℤ) := by
    have hi : ‖B i s‖ ≤ R' := hBR i s hb₀
    have hi' (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : ‖B i s + ε' * ζ‖ ≤ R := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_real, Real.norm_of_nonneg hε'.le]
      nlinarith
    have h2 := (hlim.tendstoCurve 0).eventually_eq_graph hX
      (LinearTube.isBox_flatBox (he := he) hν hT.field_eq 0) ?_ (f := B i) (b := s) (ε := ε')
      (D := fun ζ => G (s, B i s + ε' * ζ)) ?_ ?_ ?_ ?_ hε' ?_ ?_
    · refine h2.mono fun n hn => hn.trans ?_
      rw [hm _ (hst hb₀) _ (hi.trans hR'.le)]
    · exact (isOpen_lt continuous_snd.norm continuous_const).inter (isOpen_lt
        ((continuous_im.comp continuous_fst).sub continuous_const).abs continuous_const)
    · filter_upwards [hΩ.mem_nhds (hst hb₀)] with b hb using
        (hB i).differentiableAt (hΩ.mem_nhds hb)
    · exact ⟨hi.trans_lt (hR'.trans hR), by simpa using T.period_pos⟩
    · have h3 (j : Fin N) : ∀ᶠ p : ℂ × ℂ in 𝓝 (↑s, B i s),
          (∀ b ∈ Ω, B i b = B j b) ∨ B j p.1 ≠ p.2 := by
        rcases hsep i j with h3 | h3
        · exact .of_forall fun p => .inl h3
        · have h4 : B j s ≠ B i s := fun h4 => by
            have h5 := h3 s hb₀
            rw [h4, sub_self, norm_zero] at h5
            linarith
          have h5 : Tendsto (B j) (𝓝 ↑s) (𝓝 (B j s)) :=
            (hB j).continuousOn.continuousAt (hΩ.mem_nhds (hst hb₀))
          have h6 : Tendsto (fun p : ℂ × ℂ => B j p.1 - p.2) (𝓝 (↑s, B i s))
              (𝓝 (B j s - B i s)) :=
            (h5.comp (continuous_fst.tendsto ((s : ℂ), B i s))).sub
              (continuous_snd.tendsto ((s : ℂ), B i s))
          exact (h6.eventually_ne (sub_ne_zero.2 h4)).mono fun p hp => .inr (sub_ne_zero.1 hp)
      have h4 : ∀ᶠ p : ℂ × ℂ in 𝓝 (↑s, B i s), ‖p.2‖ < R :=
        (continuous_snd.norm.tendsto ((s : ℂ), B i s)).eventually_lt_const (hi.trans_lt hR')
      have h5 : ∀ᶠ p : ℂ × ℂ in 𝓝 (↑s, B i s), p.1 ∈ Ω :=
        (continuous_fst.tendsto ((s : ℂ), B i s)).eventually (hΩ.mem_nhds (hst hb₀))
      filter_upwards [eventually_all.2 h3, h4, h5] with p h3 h4 h5 h6
      rw [hm _ h5 _ h4.le] at h6 ⊢
      rw [hm _ (hst hb₀) _ (hi.trans hR'.le)]
      obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 h6
      replace hj : B j p.1 = p.2 := by simpa using hj
      have h7 : B i p.1 = p.2 := ((h3 j).resolve_right (not_not.2 hj) _ h5).trans hj
      refine ⟨h7.symm, ?_⟩
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h8
        exact ((h3 j).resolve_right (not_not.2 h8) _ (hst hb₀)).symm
      · intro h8
        refine ((hsep i j).resolve_right (fun h9 => ?_) _ h5).symm.trans h7
        have h10 := h9 s hb₀
        rw [h8, sub_self, norm_zero] at h10
        linarith
    · exact hG.comp (contDiff_const.prodMk
        (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiff
    · have h3 : Continuous fun ζ : ℂ => ((s : ℂ), B i s + ε' * ζ) := by fun_prop
      exact h3.continuousAt.eventually (hGR _ _ (hi' 0 (by simp)))
    · intro ζ hζ
      have hζ' := hi' ζ (mem_closedBall_zero_iff.1 hζ)
      rw [(hGR _ _ hζ').self_of_nhds, hm' _ _ hb₀ hζ']
      have hε0 : (ε' : ℂ) ≠ 0 := ofReal_ne_zero.2 hε'.ne'
      refine ⟨fun ⟨j, hj⟩ => ?_, fun h3 => ⟨i, by simp [h3]⟩⟩
      rcases hsep i j with h3 | h3
      · rw [← h3 _ (hst hb₀)] at hj
        simpa [hε0] using hj
      · have h4 := h3 s hb₀
        rw [hj, sub_add_cancel_left, norm_neg, norm_mul, norm_real,
          Real.norm_of_nonneg hε'.le] at h4
        nlinarith [mem_closedBall_zero_iff.1 hζ]
  filter_upwards [eventually_all.2 h1, h.eventually_exists_norm_sub_lt
    (fun i => (hB i).continuousOn.mono hst) hR (fun i b hb => (hBR i b hb).trans hR'.le) hm' hε',
    h.eventually_isThickPath] with n h1 h2 h3 b hb
  have h4 (x : ℂ) : T.flatBox ν (b + a n, x) = raise (a n) (T.flatBox ν (b, x)) := by
    simp [LinearTube.flatBox, raise]
  refine ⟨fun x hx h0 => ?_, fun y ρ hρ hyρ hy => ?_⟩
  · have hxR := mem_ball_zero_iff.1 hx
    have h5 := norm_lineCoordinate_flatBox (he := he) (ν := ν) hn hα.dotProduct_self hT (z n)
      (c := (b + a n, x)) (hxR.trans hR)
    obtain ⟨i, hi⟩ := h2 b x hb hxR.le (by
      rw [smallSet, mem_ofPred_eq, ← h4, ← h5]
      beta_reduce at h0
      rw [h0, norm_zero]
      norm_num)
    exact ⟨i, hi.le.trans hε1⟩
  · obtain ⟨hcn, τ, hτ, hcτ⟩ := hc n
    obtain ⟨c', -, hc', h5⟩ :=
      hτ.exists_isDiscCount hdir hn hα.contMDiff hα.dotProduct_self h3.smooth
    have hr : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (raise (a n) : ℝ × Y → ℝ × Y) := by
      have h6 : ContDiff ℝ ∞ fun t : ℝ => t + a n := by fun_prop
      have h7 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × Y => q.1 + a n :=
        h6.contMDiff.comp contMDiff_fst
      exact h7.prodMk contMDiff_snd
    have hG' : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun c => raise (a n) (G c) :=
      hr.comp hG
    have h6 := hcn.eq_card hG' (Ω := re ⁻¹' Icc s t) (B := B) (R := R) ?_ ?_ hε' ?_ ?_ ?_
      (fun i => ⟨s, hb₀, h1 i⟩) hb hρ (hyρ.trans ball_subset_closedBall) fun i =>
        hε1.trans_lt (hy i)
    · have hy1 (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : y + ρ * ζ ∈ closedBall y ρ := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
          Real.norm_of_nonneg hρ.le]
        exact mul_le_of_le_one_right hρ.le hζ
      have hy2 (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : ‖y + ρ * ζ‖ < R :=
        mem_ball_zero_iff.1 (hyρ (hy1 ζ hζ))
      have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun ζ => raise (a n) (G (b, y + ρ * ζ)) :=
        hG'.comp (contDiff_const.prodMk
          (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiff
      have hD1 (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) :
          raise (a n) (G (b, y + ρ * ζ)) = T.flatBox ν (b + a n, y + ρ * ζ) := by
        rw [(hGR _ _ (hy2 ζ hζ).le).self_of_nhds, h4]
      have hDZ (ζ : ℂ) (hζ : ‖ζ‖ = 1) : raise (a n) (G (b, y + ρ * ζ)) ∉ smallSet he u v (z n) := by
        intro h7
        rw [(hGR _ _ (hy2 ζ hζ.le).le).self_of_nhds] at h7
        obtain ⟨i, hi⟩ := h2 b _ hb (hy2 ζ hζ.le).le h7
        have h8 := abs_norm_sub_norm_le (B i b - y) (ρ * ζ)
        rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le, hζ, mul_one,
          show B i b - y - ρ * ζ = -(y + ρ * ζ - B i b) by ring, norm_neg] at h8
        have h9 : ε < |‖B i b - y‖ - ρ| := hy i
        linarith
      have h7 := h5 _ (orbitSpinor 1) hD hDZ fun ζ hζ => ?_
      · have h8 : c' (fun ζ => raise (a n) (G (b, y + ρ * ζ))) =
            (({i | B i b ∈ ball y ρ} : Finset (Fin N)).card : ℤ) := by
          rw [← h6]
          exact_mod_cast (hc'.eq_integral _ hD hDZ).trans (hcτ.eq_integral _ hD hDZ).symm
        rw [h8] at h7
        have h9 (t : ℝ) : ‖exp (2 * Real.pi * t * I)‖ ≤ 1 := by
          exact_mod_cast (norm_exp_ofReal_mul_I (2 * Real.pi * t)).le
        simp only [hD1 _ (h9 _)] at h7
        exact h7
      · have h8 := (LinearTube.norm_exp_mul_snd ν (b + a n, y + ρ * ζ)).trans_lt
          ((hy2 ζ hζ).trans hR)
        rw [hD1 ζ hζ, LinearTube.flatBox, hT.field_eq (_, _) h8, hT.direction_eq (_, _) h8]
        exact alphaPart_ne_zero_of_near (by simp) (by simp) (by simp) (by simp [norm_orbitSpinor])
          (imQ_mul_orbitSpinor 1) (by simp) (by simp)
    · exact (convex_Icc s t).linear_preimage reLm
    · exact fun i b hb =>
        (((hB i).contDiffOn hΩ).contDiffAt (hΩ.mem_nhds (hst hb))).restrict_scalars ℝ
    · exact fun i b hb => (add_le_add_left (hBR i b hb) ε').trans hε3
    · exact fun i j => (hsep i j).imp (fun h b hb => h b (hst hb)) fun h b hb => hε2.trans (h b hb)
    · intro b hb x hx hZ
      rw [(hGR _ _ hx).self_of_nhds] at hZ
      exact h2 b x hb hx hZ

end SeibergWitten.VortexPosition
