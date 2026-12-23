/-
The necks along a minimal segment to a point of large curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.Tracking
import Canon.Lemmas.Riemannian.Surgery.Existence.TwoCaps
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.Necks.Limit

/-!
# The window of necks

Let `γ` be a minimal segment from a point `y` with `R = K Q` to a point with `R ≤ Q`, with
`R ≤ K Q` along it and canonical neighbourhoods where `R ≥ Q`.  Where `R` is large and the
parameter is not tiny its points are centres of necks: a point of a cap whose curvature is that of
neither end lies within `8` of the middle sphere of the neck, on the scale of the neck, as the
segment has to come back through it.  Neither end is in these necks, so they form a tube with
spine `γ` and width `R^(-1/2)`.

* `Riemannian.Surgery.IsNeck.scal_near_segment`: curvature along a segment through a neck.
* `Riemannian.Surgery.exists_neckCentre_of_segment`: the neck centres.
* `Riemannian.Surgery.exists_isSpine`: the tube.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Metric

noncomputable section

set_option maxSynthPendingDepth 4

namespace Riemannian.Surgery

open Coord (Space)

universe u

variable {M : Type u} [MetricSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))

/-- A connected set that meets the interior of a closed set and its complement meets the
frontier. -/
theorem exists_mem_frontier_of_isPreconnected {X : Type*} [TopologicalSpace X] {S K : Set X}
    (hS : IsPreconnected S) (hK : IsClosed K) {p q : X} (hp : p ∈ S) (hq : q ∈ S)
    (hpK : p ∉ K) (hqK : q ∈ interior K) : ∃ z ∈ S, z ∈ frontier K := by
  by_contra hne
  push Not at hne
  have hcover : S ⊆ interior K ∪ Kᶜ := fun z hz => by
    by_cases hzK : z ∈ K
    · exact Or.inl (by_contra fun h => hne z hz ⟨subset_closure hzK, h⟩)
    · exact Or.inr hzK
  obtain ⟨z, -, hz⟩ := hS _ _ isOpen_interior hK.isOpen_compl hcover ⟨q, hq, hqK⟩ ⟨p, hp, hpK⟩
  exact hz.2 (interior_subset hz.1)

include hd in
/-- **Curvature along a segment through a neck.** Within `W/√Q` of the centre of a neck of scale
`Q`, `W < 1/ε`, the curvature along a segment is that of the neck. -/
theorem IsNeck.scal_near_segment {ε Q η W : ℝ} {φ : Space 3 → M} (h : IsNeck g ε Q φ)
    (hε : ε ≤ 1) (hscal : ∀ z ∈ shell 3 ε⁻¹, |Global.scal g (φ z) - Q| ≤ η * Q)
    {γ : ℝ → M} {L : ℝ} (hγ : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s - t|)
    {t : ℝ} (ht : t ∈ Icc 0 L) {a : Space 3} (ha : ‖a‖ = 1) (hta : φ a = γ t) (hW : W < ε⁻¹)
    {t' : ℝ} (ht' : t' ∈ Icc 0 L) (htt' : |t - t'| * √Q ≤ W) :
    |Global.scal g (γ t') - Q| ≤ η * Q := by
  obtain ⟨b, hb, hbz, -⟩ := h.exists_eq_of_dist_lt hd hε (norm_pos_iff.1 (ha ▸ one_pos))
    (z := γ t') (by
      rw [ha, Real.log_one, abs_zero, zero_add, hta, hγ t ht t' ht', mul_comm]
      linarith)
  rw [← hbz]
  exact hscal b hb

include hd in
/-- **The points of a segment of large curvature are centres of necks**, at parameters that are
not tiny or where the curvature is far from that at the start. -/
theorem exists_neckCentre_of_segment [PreconnectedSpace M] {ε C Q K : ℝ} (hε : 0 < ε)
    (hε16 : ε ≤ 1 / 20) (hC : 1 ≤ C) (hQ : 0 < Q) {γ : ℝ → M} {L : ℝ}
    (hγ : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s - t|)
    (hy : Global.scal g (γ 0) = K * Q) (hK : 0 < K) (hx : Global.scal g (γ L) ≤ Q)
    (hcn : ∀ t ∈ Icc 0 L, Q ≤ Global.scal g (γ t) → IsCanonicalAt g ε C (γ t))
    {t : ℝ} (ht : t ∈ Icc 0 L) (hR : 4 * C ^ 2 * Q ≤ Global.scal g (γ t))
    (hy' : C ^ 2 * Global.scal g (γ t) < K * Q ∨ C * √C / √(K * Q) ≤ t) :
    IsNeckCentre g (2 * ε) (γ t) := by
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hQR : Q ≤ Global.scal g (γ t) := by nlinarith
  have hε' : (2 * ε)⁻¹ + 9 ≤ ε⁻¹ := by
    have h20 : 20 ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      linarith
    rw [mul_inv]
    linarith
  rcases (hcn t ht hQR).1 with ⟨Qn, φ, hφ, hy⟩ | ⟨C₀, Qk, φ, hφ, htK, htop, hin, -, hKb⟩ | hpos
  · exact ⟨Qn, φ, hφ.mono (by linarith), hy⟩
  · have hQk := hφ.scale_pos
    have hC0 : 0 < C := by linarith
    obtain ⟨h1, h2, -⟩ := hKb (γ t) (interior_subset htK)
    have hxK : γ L ∉ C₀ := fun h => by
      have h3 := (hKb _ h).1
      nlinarith
    have hyK : γ 0 ∉ C₀ := fun h => by
      obtain ⟨h3, h4, -⟩ := hKb _ h
      rw [hy] at h3 h4
      rcases hy' with hy' | hy'
      · nlinarith
      · have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, ht.1.trans ht.2⟩
        obtain ⟨-, -, h5⟩ := hKb _ h
        rw [ball_eq_metricBall hd, Metric.mem_ball, hγ 0 h0 t ht, zero_sub, abs_neg,
          abs_of_nonneg ht.1] at h5
        have h6 : C / √Qk ≤ C * √C / √(K * Q) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.2 hQk) (Real.sqrt_pos.2 (mul_pos hK hQ)), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC0.le
          rw [← Real.sqrt_mul hC0.le]
          exact Real.sqrt_le_sqrt h4
        linarith
    obtain ⟨hcpt, -, hfr⟩ := isCap_topology hφ htop hin
    have hcont : ContinuousOn γ (Icc 0 L) :=
      (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu v hv => by
        rw [hγ u hu v hv, Real.dist_eq, NNReal.coe_one, one_mul]).continuousOn
    obtain ⟨_, ⟨s₁, hs₁, rfl⟩, hz₁⟩ := exists_mem_frontier_of_isPreconnected
      (isPreconnected_Icc.image γ (hcont.mono (Icc_subset_Icc le_rfl ht.2))) hcpt.isClosed
      (mem_image_of_mem γ (left_mem_Icc.2 ht.1)) (mem_image_of_mem γ (right_mem_Icc.2 ht.1))
      hyK htK
    obtain ⟨_, ⟨s₂, hs₂, rfl⟩, hz₂⟩ := exists_mem_frontier_of_isPreconnected
      (isPreconnected_Icc.image γ (hcont.mono (Icc_subset_Icc ht.1 le_rfl))) hcpt.isClosed
      (mem_image_of_mem γ (right_mem_Icc.2 ht.2)) (mem_image_of_mem γ (left_mem_Icc.2 ht.2))
      hxK htK
    obtain ⟨v₁, hv₁, hv₁'⟩ := hfr hz₁
    obtain ⟨v₂, hv₂, hv₂'⟩ := hfr hz₂
    rw [mem_sphere_zero_iff_norm] at hv₁ hv₂
    have hv0 : v₁ ≠ 0 := norm_pos_iff.1 (hv₁ ▸ one_pos)
    have hε8 : 9 < ε⁻¹ := by linarith [inv_pos.2 (show 0 < 2 * ε by linarith)]
    have hsI₁ : s₁ ∈ Icc 0 L := Icc_subset_Icc le_rfl ht.2 hs₁
    have h8 := hφ.dist_le_of_norm_eq hd (by linarith) hv0 (hv₂.trans hv₁.symm)
      (by rw [hv₁, Real.log_one, abs_zero]; linarith)
    rw [hv₁', hv₂', hγ s₁ hsI₁ s₂ (Icc_subset_Icc ht.1 le_rfl hs₂)] at h8
    have h9 : √Qk * |s₁ - t| ≤ 8 := by
      rw [← le_div_iff₀' (Real.sqrt_pos.2 hQk), abs_of_nonpos (by linarith [hs₁.2])]
      linarith [(abs_le.1 h8).1, hs₂.1, hs₁.2]
    obtain ⟨b, hb, hbt, hbl⟩ := hφ.exists_eq_of_dist_lt hd (by linarith) hv0 (z := γ t) (by
      rw [hv₁, Real.log_one, abs_zero, zero_add, hv₁', hγ s₁ hsI₁ t ht]
      linarith)
    rw [hv₁, Real.log_one, sub_zero, hv₁', hγ s₁ hsI₁ t ht] at hbl
    have hb0 : 0 < ‖b‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hb)
    refine ⟨Qk, fun x => φ (‖b‖ • x), hφ.dilate hb0 (by linarith) (by linarith), ‖b‖⁻¹ • b,
      ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0.ne']
    · simp only [smul_inv_smul₀ hb0.ne', hbt]
  · exfalso
    have := (hpos (γ L) (PreconnectedSpace.connectedComponent_eq_univ (γ t) ▸ mem_univ _)).2.1
    nlinarith

/-- The width of a tube of necks: `R^(-1/2)` along the segment. -/
def neckWidth (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
    (fun x : M => TangentSpace (𝓡 3) x)) (γ : ℝ → M) (t : ℝ) : ℝ :=
  1 / √(Global.scal g (γ t))

/-- The width in a neck of scale `Q`, where the curvature is within `Q / 100` of `Q`. -/
theorem neckWidth_mul_sqrt_near {γ : ℝ → M} {Q : ℝ} (hQ : 0 < Q) {t : ℝ}
    (h : |Global.scal g (γ t) - Q| ≤ 1 / 100 * Q) :
    |neckWidth g γ t * √Q - 1| ≤ 1 / 100 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hR : 0 < Global.scal g (γ t) := by linarith
  have e : neckWidth g γ t * √Q = √(Q / Global.scal g (γ t)) := by
    rw [Real.sqrt_div' Q hR.le, neckWidth]
    ring
  rw [e]
  have h3 : Q / Global.scal g (γ t) ≤ (101 / 100) ^ 2 := by
    rw [div_le_iff₀ hR]
    nlinarith
  have h4 : (99 / 100) ^ 2 ≤ Q / Global.scal g (γ t) := by
    rw [le_div_iff₀ hR]
    nlinarith
  have h5 := Real.sqrt_le_sqrt h3
  have h6 := Real.sqrt_le_sqrt h4
  rw [Real.sqrt_sq (by norm_num)] at h5 h6
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The window of necks.**  For `ε` small, beyond a parameter `c/√(K Q)` and before the curvature
falls to `Θ Q` the segment is the spine of a tube of necks of width `R^(-1/2)`, with curvature
at least `Θ Q` along it; the first parameter `T` with `R ≤ 4 Θ Q` is deep inside. -/
theorem exists_isSpine :
    ∃ ε₀ > 0, ∀ ε C Θ : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → 4 * C ^ 2 ≤ Θ →
      ∃ c ≥ 1, ∃ K₀, ∀ {M : Type u} [MetricSpace M] [PreconnectedSpace M] [ChartedSpace (Space 3) M]
        [IsManifold (𝓡 3) ∞ M]
        {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)},
        (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
          ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y)) →
        ∀ {Q K : ℝ} {γ : ℝ → M} {L : ℝ}, 0 < Q → K₀ ≤ K → 0 ≤ L →
          (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s - t|) →
          Global.scal g (γ 0) = K * Q → Global.scal g (γ L) ≤ Q →
          (∀ t ∈ Icc 0 L, Q ≤ Global.scal g (γ t) → IsCanonicalAt g ε C (γ t)) →
          ∃ T b, T ∈ Icc 0 L ∧ b ∈ Icc 0 L ∧ 500 / √(4 * Θ * Q) ≤ T ∧
            Global.scal g (γ T) = 4 * Θ * Q ∧ T + 500 / √(4 * Θ * Q) ≤ b ∧
            ConicalScale.IsSpine γ (neckWidth g γ) (c / √(K * Q)) b ∧
            ∀ t ∈ Icc 0 b, Θ * Q ≤ Global.scal g (γ t) ∧
              (c / √(K * Q) ≤ t → ∃ (Qn : ℝ) (φ : Space 3 → M) (a : Space 3),
                IsNeck g (2 * ε) Qn φ ∧ ‖a‖ = 1 ∧ φ a = γ t ∧
                (∀ z ∈ shell 3 (2 * ε)⁻¹, |Global.scal g (φ z) - Qn| ≤ 1 / 100 * Qn) ∧
                2000 < √Qn * t ∧ 2000 < √Qn * (L - t)) := by
  obtain ⟨ε₁, hε₁, hsc⟩ := exists_scal_near_neck.{u} (η := 1 / 100) (by norm_num)
  refine ⟨min (ε₁ / 2) (1 / 20000), lt_min (by positivity) (by norm_num),
    fun ε C Θ hε hεε hC hΘ => ?_⟩
  have hε2 : 2 * ε ≤ ε₁ := by linarith [hεε.trans (min_le_left _ _)]
  have hε5 : ε ≤ 1 / 20000 := hεε.trans (min_le_right _ _)
  have hW : (10000 : ℝ) ≤ (2 * ε)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by linarith)]
    linarith
  have hC0 : 0 < C := by linarith
  have hC21 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hsC : 0 ≤ C * √C := mul_nonneg hC0.le (Real.sqrt_nonneg C)
  set c := C * √C + 3000 with hc
  refine ⟨c, by linarith, 8 * Θ * C ^ 2,
    fun {M} _ _ _ _ {g} hd {Q K γ L} hQ hK hL hγ hy hx hcn => ?_⟩
  have hK1 : 8 * Θ * C ^ 2 ≤ K := hK
  have hΘ0 : 4 ≤ Θ := by linarith
  have hΘC : Θ ≤ Θ * C ^ 2 := le_mul_of_one_le_right (by linarith) hC21
  have hK0 : 0 < K := by linarith
  have hKQ : 0 < √(K * Q) := Real.sqrt_pos.2 (mul_pos hK0 hQ)
  have hcont : ContinuousOn (fun t => Global.scal g (γ t)) (Icc 0 L) :=
    (Global.contMDiff_scal g).continuous.comp_continuousOn
      ((LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu v hv => by
        rw [hγ u hu v hv, Real.dist_eq, NNReal.coe_one, one_mul]).continuousOn)
  -- first times at which the curvature falls to a given level
  have hfirst : ∀ lev, Q < lev → lev < K * Q → ∃ t ∈ Icc 0 L, Global.scal g (γ t) = lev ∧
      ∀ s ∈ Icc 0 t, lev ≤ Global.scal g (γ s) := by
    intro lev h1 h2
    set S := {s ∈ Icc 0 L | Global.scal g (γ s) ≤ lev}
    have hSne : L ∈ S := ⟨⟨hL, le_rfl⟩, by linarith⟩
    have hSc : IsClosed S := isClosed_Icc.isClosed_le hcont continuousOn_const
    have hSb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    obtain ⟨ht, hle'⟩ := hSc.csInf_mem ⟨L, hSne⟩ hSb
    have hbefore : ∀ s ∈ Ico 0 (sInf S), lev < Global.scal g (γ s) := fun s hs => by
      by_contra hc
      exact absurd (csInf_le hSb (show s ∈ S from
        ⟨⟨hs.1, hs.2.le.trans ht.2⟩, not_lt.1 hc⟩)) (not_le.2 hs.2)
    have heq : Global.scal g (γ (sInf S)) = lev := by
      refine le_antisymm hle' ?_
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0, hy]; exact h2.le
      have : (𝓝[Ico 0 (sInf S)] (sInf S)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ico h0.ne]; exact right_mem_Icc.2 h0.le)
      refine ge_of_tendsto ((hcont _ ht).mono (show Ico 0 (sInf S) ⊆ Icc 0 L from
        fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩)).tendsto ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (hbefore s hs).le
    exact ⟨sInf S, ht, heq, fun s hs => hs.2.eq_or_lt.elim (fun e => e ▸ heq.ge)
      fun e => (hbefore s ⟨hs.1, e⟩).le⟩
  have hΘK : 8 * Θ * Q ≤ K * Q := mul_le_mul_of_nonneg_right (by linarith) hQ.le
  obtain ⟨b, hb, hRb, hbge⟩ := hfirst (Θ * Q) (by nlinarith) (by nlinarith)
  obtain ⟨T, hT, hRT, hTge⟩ := hfirst (4 * Θ * Q) (by nlinarith) (by nlinarith)
  -- the necks and their ends
  have hneck : ∀ t ∈ Icc 0 L, Θ * Q ≤ Global.scal g (γ t) →
      (C ^ 2 * Global.scal g (γ t) < K * Q ∨ C * √C / √(K * Q) ≤ t) →
      ∃ (Qn : ℝ) (φ : Space 3 → M) (a : Space 3), IsNeck g (2 * ε) Qn φ ∧ ‖a‖ = 1 ∧
        φ a = γ t ∧ (∀ z ∈ shell 3 (2 * ε)⁻¹, |Global.scal g (φ z) - Qn| ≤ 1 / 100 * Qn) ∧
        |Global.scal g (γ t) - Qn| ≤ 1 / 100 * Qn ∧
        2000 < √Qn * (L - t) ∧
        (∀ t' ∈ Icc 0 L, |t - t'| * √Qn ≤ 5000 →
          |Global.scal g (γ t') - Qn| ≤ 1 / 100 * Qn) := by
    intro t ht hR hy'
    obtain ⟨Qn, φ, hφ, a, ha, hat⟩ := exists_neckCentre_of_segment hd hε (by linarith) hC hQ hγ hy
      hK0 hx hcn ht ((mul_le_mul_of_nonneg_right hΘ hQ.le).trans hR) hy'
    have hs := hsc g hφ hε2
    have hnear : ∀ t' ∈ Icc 0 L, |t - t'| * √Qn ≤ 5000 →
        |Global.scal g (γ t') - Qn| ≤ 1 / 100 * Qn := fun t' ht' h5 =>
      hφ.scal_near_segment hd (by linarith) hs hγ ht ha hat (W := 5000) (by linarith) ht' h5
    have htt : |Global.scal g (γ t) - Qn| ≤ 1 / 100 * Qn := hnear t ht (by simp)
    refine ⟨Qn, φ, a, hφ, ha, hat, hs, htt, ?_, hnear⟩
    by_contra hc
    have hL' := hnear L ⟨hL, le_rfl⟩ (by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2), mul_comm]
      linarith [not_lt.1 hc])
    have := (abs_le.1 hL').1
    have := (abs_le.1 htt).2
    have := mul_le_mul_of_nonneg_right hΘ0 hQ.le
    linarith
  -- the level `4 Θ Q` is deep inside
  obtain ⟨QT, φT, aT, hφT, -, -, -, hTn, -, hTnear⟩ := hneck T hT (by nlinarith)
    (Or.inl (by rw [hRT]; nlinarith [mul_le_mul_of_nonneg_right hK1 hQ.le]))
  have hQT : √QT ≤ 2 * √(4 * Θ * Q) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [hRT] at hTn
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.1 hTn).1, mul_pos (by linarith : 0 < Θ) hQ])
  have hΘQ : 0 < √(4 * Θ * Q) := Real.sqrt_pos.2 (by positivity)
  have hfar : ∀ t' ∈ Icc 0 L, 2 * Global.scal g (γ t') ≤ 4 * Θ * Q ∨
      2 * (4 * Θ * Q) ≤ Global.scal g (γ t') → 500 / √(4 * Θ * Q) ≤ |T - t'| := by
    intro t' ht' hor
    by_contra hc
    have h5 : |T - t'| * √QT ≤ 5000 := by
      refine (mul_le_mul (not_le.1 hc).le hQT (Real.sqrt_nonneg _) (by positivity)).trans ?_
      rw [show 500 / √(4 * Θ * Q) * (2 * √(4 * Θ * Q)) = 1000 by field_simp; ring]
      norm_num
    have h6 := abs_le.1 (hTnear t' ht' h5)
    rw [hRT] at hTn
    have h7 := abs_le.1 hTn
    rcases hor with h | h <;> linarith [mul_pos (by linarith : 0 < Θ) hQ]
  have hT500 : 500 / √(4 * Θ * Q) ≤ T := by
    have h0 := hfar 0 ⟨le_rfl, hL⟩ (Or.inr (by rw [hy]; linarith))
    rwa [sub_zero, abs_of_nonneg hT.1] at h0
  have hbT : T + 500 / √(4 * Θ * Q) ≤ b := by
    have h0 := hfar b hb (Or.inl (by rw [hRb]; linarith [mul_pos (by linarith : 0 < Θ) hQ]))
    have hTb : T ≤ b := by
      by_contra hc
      have := hTge b ⟨hb.1, (not_le.1 hc).le⟩
      rw [hRb] at this
      linarith [mul_pos (by linarith : 0 < Θ) hQ]
    rw [abs_of_nonpos (sub_nonpos.2 hTb)] at h0
    linarith
  -- beyond `c/√(KQ)` the necks do not reach the start
  have hdeep : ∀ t ∈ Icc (c / √(K * Q)) b, ∃ (Qn : ℝ) (φ : Space 3 → M) (a : Space 3),
      IsNeck g (2 * ε) Qn φ ∧ ‖a‖ = 1 ∧ φ a = γ t ∧
      (∀ z ∈ shell 3 (2 * ε)⁻¹, |Global.scal g (φ z) - Qn| ≤ 1 / 100 * Qn) ∧
      2000 < √Qn * t ∧ 2000 < √Qn * (L - t) ∧
      |Global.scal g (γ t) - Qn| ≤ 1 / 100 * Qn ∧
      ∀ t' ∈ Icc 0 L, |t - t'| * √Qn ≤ 5000 →
        |Global.scal g (γ t') - Qn| ≤ 1 / 100 * Qn := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
    have htL : t ∈ Icc 0 L := ⟨ht0, ht.2.trans hb.2⟩
    obtain ⟨Qn, φ, a, hφ, ha, hat, hs, htt, hend, hnear⟩ := hneck t htL (hbge t ⟨ht0, ht.2⟩)
      (Or.inr (le_trans (div_le_div_of_nonneg_right (by linarith) hKQ.le) ht.1))
    refine ⟨Qn, φ, a, hφ, ha, hat, hs, ?_, hend, htt, hnear⟩
    by_contra hc'
    have h0 := hnear 0 ⟨le_rfl, hL⟩ (by
      rw [sub_zero, abs_of_nonneg ht0, mul_comm]
      linarith [not_lt.1 hc'])
    rw [hy] at h0
    have hQn := hφ.scale_pos
    have h1 : √(K * Q) ≤ 101 / 100 * √Qn := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 101 / 100 by norm_num), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [(abs_le.1 h0).2])
    have h2 : c ≤ t * √(K * Q) := (div_le_iff₀ hKQ).1 ht.1
    linarith [mul_le_mul_of_nonneg_left h1 ht0, not_lt.1 hc']
  refine ⟨T, b, hT, hb, hT500, hRT, hbT, ?_, fun t ht => ⟨hbge t ht, fun hct => ?_⟩⟩
  · have ha0 : 0 < c / √(K * Q) := div_pos (by linarith) hKQ
    have hpos : ∀ t ∈ Icc (c / √(K * Q)) b, 0 < Global.scal g (γ t) := fun t ht =>
      (mul_pos (by linarith : 0 < Θ) hQ).trans_le (hbge t ⟨ha0.le.trans ht.1, ht.2⟩)
    refine ⟨ha0, fun s hs t ht => hγ s ⟨hs.1, hs.2.trans hb.2⟩ t ⟨ht.1, ht.2.trans hb.2⟩, ?_,
      fun t ht => div_pos one_pos (Real.sqrt_pos.2 (hpos t ht)), fun t ht => ?_,
      fun t ht t' ht' htt' => ?_, fun t ht z hz => ?_⟩
    · refine continuousOn_const.div ((hcont.mono fun t ht =>
        ⟨ha0.le.trans ht.1, ht.2.trans hb.2⟩).sqrt) fun t ht => ?_
      exact (Real.sqrt_pos.2 (hpos t ht)).ne'
    · obtain ⟨Qn, φ, a, hφ, -, -, -, hfar', -, htt, -⟩ := hdeep t ht
      have h1 := abs_le.1 (neckWidth_mul_sqrt_near hφ.scale_pos htt)
      have hs := Real.sqrt_pos.2 hφ.scale_pos
      have h2 := mul_le_mul_of_nonneg_left hfar'.le
        (div_pos one_pos (Real.sqrt_pos.2 (hpos t ht))).le
      change neckWidth g γ t * 2000 ≤ neckWidth g γ t * (√Qn * t) at h2
      rw [← mul_assoc] at h2
      have h3 := mul_le_mul_of_nonneg_right (show neckWidth g γ t * √Qn ≤ 101 / 100 by linarith)
        (ha0.le.trans ht.1)
      have h4 : neckWidth g γ t * 2000 ≤ 101 / 100 * t := h2.trans h3
      linarith [ha0.le.trans ht.1]
    · obtain ⟨Qn, φ, a, hφ, -, -, -, -, -, htt, hnear⟩ := hdeep t ht
      have h1 := abs_le.1 (neckWidth_mul_sqrt_near hφ.scale_pos htt)
      have hs := Real.sqrt_pos.2 hφ.scale_pos
      have h5 : |t - t'| * √Qn ≤ 5000 := by
        have := mul_le_mul_of_nonneg_right htt' hs.le
        linarith
      have h2 := abs_le.1 (neckWidth_mul_sqrt_near hφ.scale_pos
        (hnear t' ⟨ha0.le.trans ht'.1, ht'.2.trans hb.2⟩ h5))
      refine abs_le.2 ⟨le_of_mul_le_mul_right ?_ hs, le_of_mul_le_mul_right ?_ hs⟩ <;> linarith
    · obtain ⟨Qn, φ, a, hφ, ha, hat, -, hl, hr, htt, -⟩ := hdeep t ht
      have h1 := abs_le.1 (neckWidth_mul_sqrt_near hφ.scale_pos htt)
      have hs := Real.sqrt_pos.2 hφ.scale_pos
      have h2 := hφ.dist_segment_le hd (by linarith) (σ := γ) (l := 0) (r := L) (s₀ := t)
        (D := 52) ha hγ hat.symm (by linarith) (by norm_num)
        (by rw [sub_nonneg, div_le_iff₀ hs]; linarith)
        (by rw [← le_sub_iff_add_le', div_le_iff₀ hs]; linarith) (z := z) (by
          have := mul_le_mul_of_nonneg_right hz hs.le
          linarith)
      rw [zero_add] at h2
      refine h2.trans (le_of_mul_le_mul_right ?_ hs)
      rw [div_mul_cancel₀ _ hs.ne']
      linarith
  · obtain ⟨Qn, φ, a, h1, h2, h3, h4, h5, h6, -⟩ := hdeep t ⟨hct, ht.2⟩
    exact ⟨Qn, φ, a, h1, h2, h3, h4, h5, h6⟩

end Riemannian.Surgery
