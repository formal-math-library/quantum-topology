/-
Distances in flat coordinates near an elliptic orbit.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatBox

/-!
# Distances in flat tubes

Let `κ` be an embedding of a closed three-manifold in a Euclidean space. Near points of a flat tube
have near coordinates, also for long tubes.

## Main results

* `EmbeddedContact.exists_eventually_norm_sub_le`: near a point of any coordinates.
* `SeibergWitten.VortexLine.LinearTube.injective_boxDeriv_flatBox`: flat coordinates are immersed.
* `SeibergWitten.VortexLine.LinearTube.exists_flatBox_eq`: in a flat tube.
-/

open Complex EmbeddedContact Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {N : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin N)}

/-- Immersed coordinates composed with an immersion. -/
theorem EmbeddedContact.exists_eventually_norm_le_of_immersion {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}
    (h : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ p)
    (hi : Function.Injective (boxDeriv Φ p))
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ)
    (hκ' : ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y)) :
    ∃ C, 0 < C ∧ ∀ᶠ c in 𝓝 (p, p), ‖c.1 - c.2‖ ≤
      C * dist ((Φ c.1).1, κ (Φ c.1).2) ((Φ c.2).1, κ (Φ c.2).2) := by
  let F (c : ℂ × ℂ) : ℝ × EuclideanSpace ℝ (Fin N) := ((Φ c).1, κ (Φ c).2)
  have h0 : ContDiffAt ℝ ∞ (fun c => κ (Φ c).2) p :=
    contMDiffAt_iff_contDiffAt.1 ((hκ (Φ p).2).comp p h.snd)
  have h1 : ContDiffAt ℝ ∞ (fun c => (Φ c).1) p := contMDiffAt_iff_contDiffAt.1 h.fst
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ (Φ p).2
  have h2 : HasFDerivAt F (((ContinuousLinearMap.id ℝ ℝ).prodMap L).comp (boxDeriv Φ p)) p := by
    refine ((h1.differentiableAt (by simp)).hasFDerivAt.prodMk
      (h0.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    have h3 := mfderiv_comp p ((hκ (Φ p).2).mdifferentiableAt (by simp))
      (h.snd.mdifferentiableAt (by simp))
    refine ContinuousLinearMap.ext fun x => Prod.ext rfl ?_
    exact congrArg (fun L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin N) => L x)
      (mfderiv_eq_fderiv.symm.trans h3)
  set A := ((ContinuousLinearMap.id ℝ ℝ).prodMap L).comp (boxDeriv Φ p)
  have h3 : Function.Injective A :=
    (Function.injective_id.prodMap (hκ' (Φ p).2)).comp hi
  obtain ⟨K, hK, hK'⟩ := LinearMap.exists_antilipschitzWith A.toLinearMap
    (LinearMap.ker_eq_bot.2 h3)
  have hK0 : (0 : ℝ) < K := hK
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [((h1.prodMk h0).hasStrictFDerivAt' h2 (by simp)).isLittleO.def
    (c := 1 / (2 * K)) (by positivity)] with c hc
  have h4 := hK'.le_mul_dist c.1 c.2
  change dist c.1 c.2 ≤ K * dist (A c.1) (A c.2) at h4
  rw [dist_eq_norm, dist_eq_norm, ← map_sub] at h4
  have h5 : ‖A (c.1 - c.2)‖ ≤ ‖F c.1 - F c.2‖ + 1 / (2 * K) * ‖c.1 - c.2‖ := by
    have := norm_sub_norm_le (A (c.1 - c.2)) (F c.1 - F c.2)
    rw [norm_sub_rev (A _)] at this
    exact (sub_le_iff_le_add'.1 this).trans (add_le_add_right hc _)
  have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 hK0.le)
  have h7 : (K : ℝ) * (1 / (2 * K) * ‖c.1 - c.2‖) = ‖c.1 - c.2‖ / 2 := by
    field_simp
  rw [mul_add, h7] at h6
  rw [dist_eq_norm]
  linarith

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
include hκ

/-- **Near points have near coordinates.** -/
theorem EmbeddedContact.exists_eventually_norm_sub_le {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}
    (h : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ p)
    (hi : Function.Injective (boxDeriv Φ p)) {V : Set (ℂ × ℂ)} (hV : V ∈ 𝓝 p) :
    ∃ M, 0 < M ∧ ∀ᶠ c in 𝓝 p, ∀ q : ℝ × Y,
      let s := dist ((Φ c).1, κ (Φ c).2) (q.1, κ q.2)
      s ≤ 1 / M → ∃ c' ∈ V, Φ c' = q ∧ ‖c' - c‖ ≤ M * s := by
  obtain ⟨C, hC, h1⟩ := exists_eventually_norm_le_of_immersion h hi hκ.1 hκ.2.2
  rw [nhds_prod_eq, eventually_prod_self_iff'] at h1
  obtain ⟨U, hU, h1⟩ := h1
  let ι : ℝ × Y → ℝ × EuclideanSpace ℝ (Fin N) := Prod.map id κ
  have h2 : Topology.IsEmbedding ι := Topology.IsEmbedding.id.prodMap
    (hκ.1.continuous.isClosedEmbedding hκ.2.1).isEmbedding
  have h3 : Φ '' (U ∩ V) ∈ 𝓝 (Φ p) := by
    rw [← (exists_leftInverse_and_map_nhds h hi).2]
    exact image_mem_map (inter_mem hU hV)
  rw [h2.nhds_eq_comap, mem_comap] at h3
  obtain ⟨W, hW, h3⟩ := h3
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨C + 2 / ε, by positivity, ?_⟩
  filter_upwards [hU, (h2.continuous.continuousAt.comp h.continuousAt).eventually
    (ball_mem_nhds (ι (Φ p)) (half_pos hε))] with c hc hc' q s hs
  have h4 : 1 / (C + 2 / ε) ≤ ε / 2 := by
    rw [one_div_le (by positivity) (by positivity), one_div_div]
    linarith
  obtain ⟨c', hc1, rfl⟩ : q ∈ Φ '' (U ∩ V) := by
    refine h3 (hεW ?_)
    have h5 : dist (ι (Φ c)) (ι (Φ p)) < ε / 2 := hc'
    have h6 : dist (ι q) (ι (Φ c)) ≤ ε / 2 := (dist_comm _ _).trans_le (hs.trans h4)
    exact (dist_triangle _ (ι (Φ c)) _).trans_lt (by linarith)
  refine ⟨c', hc1.2, rfl, ?_⟩
  have h5 := h1 c' hc1.1 c hc
  rw [dist_comm] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right (by simp; positivity) dist_nonneg)

namespace SeibergWitten.VortexLine.LinearTube

omit [CompactSpace Y] hκ in
/-- Flat coordinates are immersed. -/
theorem injective_boxDeriv_flatBox {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (T : LinearTube e) (ν : ℝ)
    {p : ℂ × ℂ} (hp : ‖p.2‖ < T.radius) : Function.Injective (boxDeriv (T.flatBox ν) p) := by
  let t : ℝ × ℂ := (p.1.im, exp (ν * p.1.im * I) * p.2)
  have ht : ‖t.2‖ < T.radius := (norm_exp_mul_snd ν p).trans_lt hp
  have h1 := mfderiv_comp p ((contMDiffAt ht).mdifferentiableAt (by simp))
    (hasFDerivAt_tubePoint ν p).differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, (hasFDerivAt_tubePoint ν p).fderiv] at h1
  obtain ⟨L, hL⟩ := isInvertible_mfderiv (he := he) ht
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h2 : x.1.re = 0 := (congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L x)
    (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).fderiv).symm.trans (congrArg Prod.fst hx)
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T t
      (x.1.im, exp (ν * p.1.im * I) * (x.2 + x.1.im * (I * ν * p.2))) = 0 :=
    (congrArg (fun L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L x) h1).symm.trans
      (congrArg Prod.snd hx)
  rw [← hL] at h3
  have h4 : (x.1.im, exp (ν * p.1.im * I) * (x.2 + x.1.im * (I * ν * p.2))) = 0 :=
    L.map_eq_zero_iff.1 h3
  have h5 : x.1.im = 0 := congrArg Prod.fst h4
  have h6 : x.2 = 0 := by
    simpa [h5] using congrArg Prod.snd h4
  exact Prod.ext (Complex.ext h2 h5) h6

/-- **Distances in flat tubes**: near points of a tube have near coordinates. -/
theorem exists_flatBox_eq {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (T : LinearTube e) (ν : ℝ)
    {d : ℝ} (hd : d < T.radius) : ∃ M, 0 < M ∧ ∀ (b x : ℂ) (q : ℝ × Y), ‖x‖ ≤ d →
      let p := T.flatBox ν (b, x)
      let s := dist (p.1, κ p.2) (q.1, κ q.2)
      s ≤ 1 / M → ∃ b' x' : ℂ, T.flatBox ν (b', x') = q ∧ ‖b' - b‖ ≤ M * s ∧ ‖x' - x‖ ≤ M * s := by
  have h0 (p : ℂ × ℂ) (hp : ‖p.2‖ < T.radius) : {c : ℂ × ℂ | ‖c.2‖ < T.radius} ∈ 𝓝 p :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp
  have h1 : ∃ M, 0 < M ∧ ∀ c ∈ ((fun t : ℝ => (t : ℂ) * I) '' Icc 0 T.period) ×ˢ closedBall 0 d,
      ∀ q : ℝ × Y, let s := dist ((T.flatBox ν c).1, κ (T.flatBox ν c).2) (q.1, κ q.2)
      s ≤ 1 / M → ∃ c' ∈ {c : ℂ × ℂ | ‖c.2‖ < T.radius}, T.flatBox ν c' = q ∧
        ‖c' - c‖ ≤ M * s := by
    refine IsCompact.induction_on ((isCompact_Icc.image (by fun_prop)).prod
      (isCompact_closedBall (0 : ℂ) d)) ⟨1, one_pos, by simp⟩ ?_ ?_ fun p hp => ?_
    · rintro S S' h ⟨M, hM, h1⟩
      exact ⟨M, hM, fun c hc => h1 c (h hc)⟩
    · have h2 {M M' : ℝ} (hM : 0 < M) (hM' : M ≤ M') {c : ℂ × ℂ} {q : ℝ × Y} {s : ℝ} (hs : 0 ≤ s)
          (h : s ≤ 1 / M → ∃ c' ∈ {c : ℂ × ℂ | ‖c.2‖ < T.radius}, T.flatBox ν c' = q ∧
            ‖c' - c‖ ≤ M * s) (hs' : s ≤ 1 / M') : ∃ c' ∈ {c : ℂ × ℂ | ‖c.2‖ < T.radius},
              T.flatBox ν c' = q ∧ ‖c' - c‖ ≤ M' * s := by
        obtain ⟨c', h2, h3, h4⟩ := h (hs'.trans (one_div_le_one_div_of_le hM hM'))
        exact ⟨c', h2, h3, h4.trans (mul_le_mul_of_nonneg_right hM' hs)⟩
      rintro S S' ⟨M, hM, h1⟩ ⟨M', hM', h1'⟩
      refine ⟨M + M', by positivity, fun c hc q => ?_⟩
      rcases hc with hc | hc
      · exact h2 hM (by linarith) dist_nonneg (h1 c hc q)
      · exact h2 hM' (by linarith) dist_nonneg (h1' c hc q)
    · have hp' : ‖p.2‖ < T.radius := (mem_closedBall_zero_iff.1 hp.2).trans_lt hd
      obtain ⟨M, hM, h1⟩ := exists_eventually_norm_sub_le hκ
        ((T.contMDiffOn_flatBox ν).contMDiffAt (h0 p hp')) (injective_boxDeriv_flatBox he T ν hp')
        (h0 p hp')
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h1, M, hM, fun c hc => hc⟩
  obtain ⟨M, hM, h1⟩ := h1
  refine ⟨M, hM, fun b x q hx => ?_⟩
  let k : ℤ := ⌊b.im / T.period⌋
  let b₀ : ℂ := (b.im - k * T.period : ℝ) * I
  let E : ℂ := exp (k * (ν * T.period : ℝ) * I)
  have hE (x : ℂ) : ‖E * x‖ = ‖x‖ := by
    simp only [E]
    rw [norm_mul, ← ofReal_intCast, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
  have hb : b = b₀ + k * T.period * I + b.re := by
    refine Complex.ext (by simp [b₀]) (by simp [b₀])
  have h2 (b' x' : ℂ) (t : ℝ) (hx' : ‖x'‖ < T.radius) :
      T.flatBox ν (b' + k * T.period * I + t, x') =
        ((T.flatBox ν (b', E * x')).1 + t, (T.flatBox ν (b', E * x')).2) := by
    rw [← T.flatBox_add_zsmul ν k b' hx']
    exact Prod.ext (by simp [flatBox]) (by simp [flatBox])
  intro p s hs
  have h3 := h2 b₀ x b.re (hx.trans_lt hd)
  rw [← hb] at h3
  have h4 : dist ((T.flatBox ν (b₀, E * x)).1, κ (T.flatBox ν (b₀, E * x)).2)
      (q.1 - b.re, κ q.2) = s := by
    simp only [s, p, h3]
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    congr 2
    ring
  have h5 : b.im - k * T.period ∈ Icc 0 T.period :=
    ⟨Int.sub_floor_div_mul_nonneg _ T.period_pos, (Int.sub_floor_div_mul_lt _ T.period_pos).le⟩
  obtain ⟨c, hc, h6, h7⟩ := h1 (b₀, E * x) ⟨mem_image_of_mem _ h5,
    mem_closedBall_zero_iff.2 ((hE x).trans_le hx)⟩ (q.1 - b.re, q.2) (h4.trans_le hs)
  have hE' : E * (E⁻¹ * c.2) = c.2 := mul_inv_cancel_left₀ (exp_ne_zero _) _
  refine ⟨c.1 + k * T.period * I + b.re, E⁻¹ * c.2, ?_, ?_, ?_⟩
  · rw [h2 _ _ _ ((hE _).symm.trans_lt (by rwa [hE'])), hE', h6]
    simp
  · have h8 : c.1 + k * T.period * I + b.re - b = c.1 - b₀ := by
      linear_combination -hb
    rw [h8, ← h4]
    exact (norm_fst_le (c - (b₀, E * x))).trans h7
  · rw [← hE, mul_sub, hE', ← h4]
    exact (norm_snd_le (c - (b₀, E * x))).trans h7

end SeibergWitten.VortexLine.LinearTube
