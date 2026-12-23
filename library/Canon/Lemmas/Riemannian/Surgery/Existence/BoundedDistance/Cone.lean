/-
A nearly conical scale in a tube of necks.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.AlmostConcave
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckSpheres
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.Window

/-!
# The scale at which a tube of necks is a cone

A tube of necks with curvature at least `-k` is seen from a point of its spine near the thin end.
Its width is at least proportional to the distance from that point, as far out as two of its points
are known to be apart, and at one of boundedly many dyadic scales, at which `k` is negligible, the
squared distance from the point is nearly quadratic along segments.

* `Riemannian.le_width_of_ray`: the width is at least linear.
* `Riemannian.Surgery.exists_spine_scale`: the scale.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Metric
open LocalModels (IsSeg)

noncomputable section

set_option maxSynthPendingDepth 4

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open ConicalScale

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
  {O : Set M} (hO : IsOpen O) {k : ℝ}
  (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : E,
    LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
  {γ : ℝ → M} {u : ℝ → ℝ} {a b : ℝ}

include hd hO hK in
/-- **The width grows at least linearly.** If the point `z` of a tube in `O` is at distance `T` from
`γ c` and `D` from `γ (c + T)`, then `38 u (c + s) ≥ s e^{-λ T} D / T` for `s ∈ [c, T]`, with
`λ = 2 k T + √(2 k)`. -/
theorem le_width_of_ray (hk : 0 < k) (h : IsSpine γ u a b)
    (hin : ∀ z, InTube γ u a b z → z ∈ O) {c e : ℝ} (hc : 4 * a ≤ c)
    (he : ∀ l ∈ Icc a b, 18 * u l ≤ e) {z : M} (hz : InTube γ u a b z)
    (hT : c ≤ dist (γ c) z) (hb : c + dist (γ c) z + 4 * e ≤ b) {s : ℝ}
    (hs : s ∈ Icc c (dist (γ c) z)) :
    s / dist (γ c) z *
        Real.exp (-((2 * k * dist (γ c) z + √(2 * k)) * dist (γ c) z)) *
          dist (γ (c + dist (γ c) z)) z ≤
      38 * u (c + s) := by
  have ha := h.pos
  have hseg := exists_isSeg g hd
  have he0 : 0 < e := by linarith [he _ hz.1, h.width_pos _ hz.1]
  set T := dist (γ c) z with hTdef
  have hT0 : 0 < T := by linarith
  obtain ⟨h1, h2, -⟩ :=
    h.dist_spine_near (c := c) ⟨by linarith, by linarith⟩ hz hT (by linarith)
  have hl : dist (γ 0) z ≤ c + T + e := by linarith [(abs_le.1 h2).2, he _ hz.1]
  obtain ⟨η, hη⟩ := hseg (γ c) z
  have hray := h.inTube_ray hseg (by linarith) hz hT he (by linarith) hη
  have hself : ∀ m ∈ Icc 0 T, InTube γ u c (c + T + e) (γ (c + m)) := fun m hm =>
    (h.inTube_self ⟨by linarith [hm.1], by linarith [hm.2]⟩).mono (by linarith [hm.1])
      (by linarith [hm.2])
  have hmI : ∀ m ∈ Icc 0 T, m / T ∈ Icc (0 : ℝ) 1 := fun m hm =>
    ⟨div_nonneg hm.1 hT0.le, (div_le_one hT0).2 hm.2⟩
  have hO1 : ∀ m ∈ Icc 0 T, ∀ α, IsSeg α z (γ (c + m)) → MapsTo α (Icc 0 1) O :=
    fun m hm α hα v hv => hin _ ((h.inTube_segment hseg (r := c) ⟨⟨h1, hl⟩, hz.2⟩ (hself m hm)
      (by linarith) he (by linarith) (by linarith) hα v hv).mono (by linarith) (by linarith))
  have hsT : s ∈ Icc 0 T := ⟨by linarith [hs.1], hs.2⟩
  have hO2 : ∀ m ∈ Icc 0 T, ∀ α, IsSeg α (γ (c + s)) (η (m / T)) → MapsTo α (Icc 0 1) O :=
    fun m hm α hα v hv => hin _ ((h.inTube_segment hseg (r := c / 2) (s := c + T + 2 * e)
      ((hself s hsT).mono (by linarith) (by linarith)) (hray _ (hmI m hm)) (by linarith) he
      (by linarith) (by linarith) hα v hv).mono (by linarith) (by linarith))
  have key := mul_dist_rays_le g hd hO hK hk (σ := fun m => γ (c + m))
    (τ := fun m => η (m / T)) hT0 (by simp [hη.1])
    (fun p hp q hq => by
      rw [h.isometric _ ⟨by linarith [hp.1], by linarith [hp.2]⟩ _
        ⟨by linarith [hq.1], by linarith [hq.2]⟩, add_sub_add_left_eq_sub])
    (fun p hp q hq => by
      rw [hη.2.2 _ (hmI p hp) _ (hmI q hq), ← hTdef, ← sub_div, abs_div, abs_of_pos hT0,
        div_mul_cancel₀ _ hT0.ne'])
    (fun m hm α hα => hO1 m hm α (by simpa [hT0.ne', hη.2.1] using hα)) hsT hO2
  simp only [div_self hT0.ne', hη.2.1] at key
  have hτ : dist (γ c) (η (s / T)) = s := by
    rw [hη.dist_left (hmI s hsT), ← hTdef, div_mul_cancel₀ _ hT0.ne']
  obtain ⟨-, -, h3⟩ := h.dist_spine_near (c := c) ⟨by linarith, by linarith⟩
    ((hray _ (hmI s hsT)).mono (by linarith) (by linarith)) (by rw [hτ]; exact hs.1)
    (by rw [hτ]; linarith [hs.2])
  rw [hτ, dist_comm] at h3
  exact key.trans h3

end

namespace Surgery

open Coord (Space)

universe u

/-- A point `z` with `d(x, z) + d(z, w) = d(x, w)` is on a segment from `x` to `w`. -/
theorem exists_isSeg_through {X : Type*} [MetricSpace X] (hseg : ∀ x y : X, ∃ η, IsSeg η x y)
    {x z w : X} (hz : dist x z + dist z w = dist x w) :
    ∃ β, IsSeg β x w ∧ ∃ p ∈ Icc (0 : ℝ) 1, β p = z := by
  obtain ⟨σ, hσ0, hσz, hσL, hσ⟩ := exists_isometric_through hseg hz
  have hm : ∀ p ∈ Icc (0 : ℝ) 1, p * dist x w ∈ Icc 0 (dist x w) := fun p hp =>
    ⟨mul_nonneg hp.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hp.2⟩
  refine ⟨fun p => σ (p * dist x w), ⟨by simp [hσ0], by simp [hσL], fun p hp p' hp' => ?_⟩, ?_⟩
  · rw [hσ _ (hm p hp) _ (hm p' hp'), ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
  · rcases (dist_nonneg (x := x) (y := w)).eq_or_lt with h | h
    · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
      simp only [zero_mul, hσ0]
      rw [← dist_le_zero]
      linarith [dist_nonneg (x := z) (y := w)]
    · refine ⟨dist x z / dist x w, ⟨div_nonneg dist_nonneg h.le, (div_le_one h).2 ?_⟩, ?_⟩
      · linarith [dist_nonneg (x := z) (y := w)]
      · change σ (dist x z / dist x w * dist x w) = z
        rw [div_mul_cancel₀ _ h.ne', hσz]

/-- **A nearly conical scale.**  For `η > 0` there are a number `m` of dyadic scales below `t` and a
bound `θ` on `k t²` so that a tube of necks with curvature at least `-k` has a scale `s` at which
the squared distance from `γ c` is quadratic up to `η s²` along segments within the width of
`γ (c + 3 s / 4)`. -/
theorem exists_spine_scale {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (θ : ℝ), 0 < θ ∧ ∀ {M : Type u} [MetricSpace M] [ProperSpace M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)},
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
        ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y)) →
      ∀ {O : Set M}, IsOpen O → ∀ {k : ℝ}, 0 ≤ k →
      (∀ e ∈ atlas (Space 3) M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : Space 3,
        LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature (chartMetric g.inner e) y u v) →
      ∀ {γ : ℝ → M} {u : ℝ → ℝ} {a b c t : ℝ}, IsSpine γ u a b →
        (∀ z, InTube γ u a b z → z ∈ O) →
        (∀ l ∈ Icc a b, ∃ (ε Qn : ℝ) (φ : Space 3 → M) (v : Space 3), IsNeck g ε Qn φ ∧ ε ≤ 1 ∧
          50 < ε⁻¹ ∧ ‖v‖ = 1 ∧ φ v = γ l ∧ |u l * √Qn - 1| ≤ 1 / 100) →
        8 * a ≤ c → 4 * c ≤ t / 2 ^ m → 8 * t ≤ b → 16 * k * t ^ 2 * 4 ^ m ≤ θ →
        ∃ s ∈ Icc (t / 2 ^ m) t,
          ∀ x ∈ Metric.ball (γ (c + 3 * s / 4)) (u (c + 3 * s / 4)),
          ∀ w ∈ Metric.ball (γ (c + 3 * s / 4)) (u (c + 3 * s / 4)),
          ∀ z ∈ Metric.ball (γ (c + 3 * s / 4)) (u (c + 3 * s / 4)),
            dist x z + dist z w = dist x w →
            |dist x w * dist (γ c) z ^ 2 - dist z w * dist (γ c) x ^ 2 -
                dist x z * dist (γ c) w ^ 2 + dist x z * dist z w * dist x w| ≤
              η * s ^ 2 * dist x w := by
  obtain ⟨η', hη', hscale⟩ := exists_scale_quadratic.{u} hη
  obtain ⟨N, hN⟩ := exists_card_le_of_separated.{u} (δ := 400 * η') (by positivity) 40
  obtain ⟨m, θ, hθ, hs⟩ := hscale N
  refine ⟨m, θ, hθ, fun {M} _ _ _ _ {g} hd {O} hO {k} hk hK {γ u a b c t} h hin hneck hc hρ htb
    hkt => ?_⟩
  have ha := h.pos
  have hpow : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have ht : 0 < t := by
    by_contra hle
    linarith [div_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (by linarith : (0 : ℝ) ≤ 2 ^ m)]
  have hρt : t / 2 ^ m ≤ t := div_le_self ht.le hpow
  have hseg := exists_isSeg g hd
  set h' := h.mono htb
  have hw8 : ∀ l ∈ Icc a (8 * t), 18 * u l ≤ t := fun l hl => by
    linarith [h'.width_le l hl, hl.2]
  set S := {z | InTube γ u (4 * a) (8 * t) z ∧ dist (γ c) z ≤ t} with hSdef
  have hcI : c ∈ Icc 0 b := ⟨by linarith, by linarith⟩
  have hl : ∀ z ∈ insert (γ c) S, InTube γ u (4 * a) (2 * t) z := by
    rintro z (rfl | ⟨hz, hzt⟩)
    · exact (h.inTube_self ⟨by linarith, hcI.2⟩).mono (by linarith) (by linarith)
    · refine ⟨⟨hz.1.1, ?_⟩, hz.2⟩
      linarith [dist_triangle (γ 0) (γ c) z, h.dist_start hcI]
  have hconc : IsAlmostConcave (γ c) S t (t / 2 ^ m) θ := by
    refine isAlmostConcave_of_sectional_ge g hd hO hK hk (fun q hq x hx w hw _ _ _ z hz α hα => ?_) ?_
    · obtain ⟨α₁, hα₁⟩ := hseg x z
      obtain ⟨α₂, hα₂⟩ := hseg z w
      have hzt : InTube γ u (2 * a) (3 * t) z := by
        obtain ⟨v, hv, p, hp, rfl⟩ := exists_isSeg_through hseg hz
        exact (h'.inTube_segment hseg (hl x hx) (hl w (mem_insert_of_mem _ hw)) (by linarith) hw8
          (by linarith) (by linarith) hv p hp).mono (by linarith) (by linarith)
      exact fun v hv => hin _ ((h'.inTube_segment hseg (r := 2 * a)
        ((hl q hq).mono (by linarith) (by linarith)) hzt le_rfl hw8 (by linarith) (by linarith)
        hα v hv).mono (by linarith) (by linarith))
    · rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num1
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc 16 * k * t ^ 4 * 4 ^ m = 16 * k * t ^ 2 * 4 ^ m * t ^ 2 := by ring
        _ ≤ θ * t ^ 2 := mul_le_mul_of_nonneg_right hkt (sq_nonneg t)
  obtain ⟨s, hsI, hlaw⟩ := hs (y := γ c) (S := S) ht (fun z hz hzd => by
      obtain ⟨α, hα⟩ := hseg (γ c) z
      set d := dist (γ c) z with hddef
      have hd0 : 0 < d := by linarith [hzd.1]
      have hray := h'.inTube_ray hseg (by linarith) (hz.1.mono (by linarith) le_rfl)
        (by linarith [hzd.1]) hw8 (by linarith [hzd.2]) hα
      have hI : ∀ s' ∈ Icc (t / 2 ^ m) d, s' / d ∈ Icc (0 : ℝ) 1 := fun s' hs' =>
        ⟨div_nonneg (by linarith [hs'.1]) hd0.le, (div_le_one hd0).2 hs'.2⟩
      refine ⟨fun s' => α (s' / d), by simp [hd0.ne', hα.2.1], fun s' hs' => ?_⟩
      have hdist : dist (γ c) (α (s' / d)) = s' := by
        rw [hα.dist_left (hI s' hs'), ← hddef, div_mul_cancel₀ _ hd0.ne']
      refine ⟨⟨(hray _ (hI s' hs')).mono (by linarith) (by linarith [hzd.2]), ?_⟩, hdist,
        fun s'' hs'' => ?_⟩
      · rw [hdist]; linarith [hs'.2, hzd.2]
      · rw [hα.2.2 _ (hI s' hs') _ (hI s'' hs''), ← hddef, ← sub_div, abs_div, abs_of_pos hd0,
          div_mul_cancel₀ _ hd0.ne'])
    hconc fun s hsI A hA hsep => by
      have hcs : c + s ∈ Icc a b := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
      obtain ⟨ε, Qn, φ, v, hφ, hε, hε50, hv, hφv, hun⟩ := hneck _ hcs
      obtain ⟨h1, h2⟩ := abs_le.1 hun
      have hQ := Real.sqrt_pos.2 hφ.scale_pos
      refine hN hd hφ hε (by linarith) hv A (fun p hp => ?_) fun p hp p' hp' hne => ?_
      · obtain ⟨⟨hpS, -⟩, hps⟩ := hA p hp
        obtain ⟨-, -, h3⟩ := h.dist_spine_near (c := c) ⟨by linarith, hcI.2⟩
          (hpS.mono (by linarith) htb) (by rw [hps]; linarith [hsI.1])
          (by rw [hps]; linarith [hsI.2])
        rw [hps, dist_comm] at h3
        rw [hφv]
        calc √Qn * dist (γ (c + s)) p ≤ √Qn * (38 * u (c + s)) :=
              mul_le_mul_of_nonneg_left h3 hQ.le
          _ ≤ 40 := by linarith
      · have h4 : η' * s ≤ dist p p' := hsep p hp p' hp' hne
        have h5 : 400 ≤ √Qn * s := by
          have := mul_le_mul_of_nonneg_right (h.width_le _ hcs) hQ.le
          linarith [mul_le_mul_of_nonneg_right (show c ≤ s by linarith [hsI.1]) hQ.le]
        calc 400 * η' ≤ √Qn * s * η' := mul_le_mul_of_nonneg_right h5 hη'.le
          _ = √Qn * (η' * s) := by ring
          _ ≤ √Qn * dist p p' := mul_le_mul_of_nonneg_left h4 hQ.le
  refine ⟨s, hsI, fun x hx w hw z hz hsum => ?_⟩
  set p := c + 3 * s / 4 with hpdef
  have hpI : p ∈ Icc a b := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
  have hup := h.width_le p hpI
  have hu0 := h.width_pos p hpI
  have hcp : dist (γ c) (γ p) = 3 * s / 4 := by
    rw [h.isometric c hcI p ⟨ha.le.trans hpI.1, hpI.2⟩, abs_of_nonpos (by linarith [hsI.1])]
    ring
  have hmem : ∀ q ∈ Metric.ball (γ p) (u p), q ∈ S ∧ dist (γ c) q ∈ Icc (s / 2) s := fun q hq => by
    rw [Metric.mem_ball, dist_comm] at hq
    have h1 := abs_le.1 (abs_dist_sub_le q (γ p) (γ c))
    rw [dist_comm (γ p) (γ c), hcp, dist_comm q (γ p), dist_comm q (γ c)] at h1
    have h2 := abs_le.1 (abs_dist_sub_le q (γ p) (γ 0))
    rw [dist_comm (γ p) (γ 0), h.dist_start ⟨ha.le.trans hpI.1, hpI.2⟩, dist_comm q (γ p),
      dist_comm q (γ 0)] at h2
    have hcs : c ≤ s := by linarith [hsI.1]
    refine ⟨⟨?_, by linarith [hsI.2]⟩, by linarith [hsI.1], by linarith⟩
    exact ⟨⟨by linarith [hsI.1], by linarith [hsI.2]⟩,
      (h.inTube_of_dist_le hpI (by linarith) ⟨by linarith [hsI.1], by linarith [hsI.2]⟩).2⟩
  obtain ⟨hxS, hxd⟩ := hmem x hx
  obtain ⟨hwS, hwd⟩ := hmem w hw
  obtain ⟨hzS, hzd⟩ := hmem z hz
  exact hlaw x hxS z hzS w hwS hxd hzd hwd hsum

end Surgery

end Riemannian
