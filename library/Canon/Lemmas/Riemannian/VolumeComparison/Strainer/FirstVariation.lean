/-
Almost non-negative curvature of small balls in a Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.VolumeComparison.Contraction
import Canon.Lemmas.Riemannian.VolumeComparison.Strainer.Basic

/-!
# First variation of two distances

Where the sectional curvature is at least `-k`, balls of radius `R` are almost non-negatively
curved as seen by distances, with the error `9 k R ^ 2`.  Two facts are read from it: the
comparison along segments is that of `Riemannian.sq_dist_seg_ge`, and the angle of two segments at
their common end is at least the comparison angle, so the first variations of the distances to two
points seen at an angle near `π` nearly cancel.

## Main results

* `Riemannian.two_mul_inner_le_of_isSeg`: the angle and the comparison angle.
* `Riemannian.isAlmostNonnegCurvedOn_closedBall`: the ball as an almost non-negatively curved set.
-/

open Set Filter Bundle
open scoped Topology ContDiff Manifold ENNReal

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.LocalModels (IsSeg IsAlmostNonnegCurvedOn)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  {O : Set M} {k : ℝ}
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
  (hO : IsOpen O) (hk : 0 ≤ k)
  (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : E,
    LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)

include hd hO hk hK

/-- The squared distance from the beginning of a segment along a geodesic through its end, to
first order, with the inner product of the two velocities as derivative. -/
theorem exists_eventually_sq_dist_le {c₀ : ℝ → M} {a q : M}
    (hc₀ : c₀ 0 = a ∧ c₀ 1 = q)
    (hc₀g : ∀ t ∈ Icc (0 : ℝ) 1, IsGeodesicAt g c₀ t)
    (hc₀O : ∀ t ∈ Icc (0 : ℝ) 1, c₀ t ∈ O) {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (hlen : chartMetric g.inner e (e q) (deriv (e ∘ c₀) 1) (deriv (e ∘ c₀) 1) = dist a q ^ 2)
    {c : ℝ → M} {t : ℝ} (hct : c t = q) (hc : IsGeodesicAt g c t) (hqe : q ∈ e.source) :
    ∃ K : ℝ, ∀ᶠ h in 𝓝 (0 : ℝ), dist a (c (t + h)) ^ 2 ≤ dist a q ^ 2 +
      2 * h * chartMetric g.inner e (e q) (deriv (e ∘ c) t) (deriv (e ∘ c₀) 1) + h ^ 2 * K := by
  obtain ⟨-, -, -, -, J, hJ, hm, hg⟩ := hc.exists_chart he (hct.symm ▸ hqe)
  have ev := eventually_sq_dist_le g hd hO hk hK hc₀O hc₀g he hJ hm hg
    (hc₀.2.trans hct.symm) (by rwa [hct, hc₀.1]) one_pos
  rw [hct, hc₀.1] at ev
  refine ⟨(1 + k * dist a q ^ 2) *
    chartMetric g.inner e (e q) (deriv (e ∘ c) t) (deriv (e ∘ c) t) + 1, ?_⟩
  filter_upwards [((continuous_const_add t).tendsto' 0 t (by simp)).eventually ev] with h hh
  simpa only [add_sub_cancel_left] using hh

/-- **Angle and comparison angle**: the velocities of segments from `a` and from `b` at their
common end `q` have inner product at most half of `|aq|² + (1 + k R²) |bq|² - |ab|²`. -/
theorem two_mul_inner_le_of_isSeg [ProperSpace M] {σ c₀ cb : ℝ → M} {a b q : M}
    (hσ : IsSeg σ b q) (hcb : EqOn cb σ (Icc 0 1)) (hcbg : IsGeodesicAt g cb 1)
    (hc₀ : c₀ 0 = a ∧ c₀ 1 = q) (hc₀g : ∀ t ∈ Icc (0 : ℝ) 1, IsGeodesicAt g c₀ t)
    (hc₀O : ∀ t ∈ Icc (0 : ℝ) 1, c₀ t ∈ O) {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (hqe : q ∈ e.source)
    (hlen : chartMetric g.inner e (e q) (deriv (e ∘ c₀) 1) (deriv (e ∘ c₀) 1) = dist a q ^ 2)
    {R : ℝ} (hR : ∀ s ∈ Icc (0 : ℝ) 1, dist a (σ s) ≤ R) (hball : Metric.closedBall a R ⊆ O) :
    2 * chartMetric g.inner e (e q) (deriv (e ∘ cb) 1) (deriv (e ∘ c₀) 1) ≤
      dist a q ^ 2 + (1 + k * R ^ 2) * dist b q ^ 2 - dist a b ^ 2 := by
  have h1 : cb 1 = q := (hcb (right_mem_Icc.2 zero_le_one)).trans hσ.2.1
  obtain ⟨K, hev⟩ :=
    exists_eventually_sq_dist_le g hd hO hk hK hc₀ hc₀g hc₀O he hlen h1 hcbg hqe
  set G := chartMetric g.inner e (e q) (deriv (e ∘ cb) 1) (deriv (e ∘ c₀) 1)
  set C := dist a q ^ 2 + (1 + k * R ^ 2) * dist b q ^ 2 - dist a b ^ 2
  by_contra hlt
  have hgap : 0 < 2 * G - C := sub_pos.2 (not_le.1 hlt)
  set W := |K| + (1 + k * R ^ 2) * dist b q ^ 2 + 1
  have hW : 0 < W := by positivity
  obtain ⟨h, ⟨hh, hneg⟩, hsmall⟩ := ((hev.filter_mono
    (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))).and self_mem_nhdsWithin |>.and
    (Ioo_mem_nhdsLT (show max (-1) (-((2 * G - C) / W)) < (0 : ℝ) from
      max_lt (by norm_num) (neg_lt_zero.2 (div_pos hgap hW))))).exists
  have hneg' : h < 0 := hneg
  have hh1 : -1 < h := (le_max_left _ _).trans_lt hsmall.1
  have hh2 : -h * W < 2 * G - C := by
    rw [← lt_div_iff₀ hW]; linarith [(le_max_right _ _).trans_lt hsmall.1]
  have hmem : 1 + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hge := sq_dist_seg_ge g hd hO hk hK hσ hR hball hmem
  rw [hcb hmem] at hh
  have h2 : h ^ 2 * K ≤ h ^ 2 * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) (sq_nonneg h)
  have h3 := mul_lt_mul_of_pos_left hh2 (neg_pos.2 hneg')
  simp only [C, W] at h3 hgap
  linarith [sq_nonneg h,
    mul_nonneg (sq_nonneg h) (by positivity : 0 ≤ (1 + k * R ^ 2) * dist b q ^ 2)]

/-- **Balls are almost non-negatively curved**: on the ball of radius `R` about `p` the error is
`9 k R ^ 2`, if the ball of radius `4 R` lies where the sectional curvature is at least `-k`. -/
theorem isAlmostNonnegCurvedOn_closedBall [ProperSpace M] {p : M} {R : ℝ}
    (hball : Metric.closedBall p (4 * R) ⊆ O) :
    IsAlmostNonnegCurvedOn (Metric.closedBall p R) (9 * k * R ^ 2) := by
  have hnear : ∀ {γ : ℝ → M} {x y w : M}, IsSeg γ x y → x ∈ Metric.closedBall p R →
      y ∈ Metric.closedBall p R → w ∈ Metric.closedBall p R →
      (∀ s ∈ Icc (0 : ℝ) 1, dist w (γ s) ≤ 3 * R) ∧ Metric.closedBall w (3 * R) ⊆ O := by
    intro γ x y w hγ hx hy hw
    rw [Metric.mem_closedBall] at hx hy hw
    refine ⟨fun s hs => ?_,
      (Metric.closedBall_subset_closedBall' (by linarith)).trans hball⟩
    have h1 := dist_triangle4 w p x (γ s)
    have h2 := dist_triangle4 w p y (γ s)
    rw [hγ.dist_left hs, dist_comm p x] at h1
    rw [dist_comm y (γ s), hγ.dist_right hs, dist_comm p y] at h2
    have h3 := dist_triangle_right x y p
    linarith
  have hinO : ∀ {γ : ℝ → M} {x y : M}, IsSeg γ x y → x ∈ Metric.closedBall p R →
      y ∈ Metric.closedBall p R → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ O := fun hγ hx hy s hs =>
    (hnear hγ hx hy hx).2 (by rw [Metric.mem_closedBall, dist_comm]; exact (hnear hγ hx hy hx).1 s hs)
  refine ⟨exists_isSeg g hd, by positivity, fun hγ ha hb hp t ht => ?_, ?_⟩
  · obtain ⟨hR, hsub⟩ := hnear hγ ha hb hp
    refine le_of_eq_of_le ?_ (sq_dist_seg_ge g hd hO hk hK hγ hR hsub ht)
    ring
  intro γ a b q c hγ ha hb hq hc hda hdb δ hδ hang ε hε
  rcases (dist_nonneg (x := q) (y := c)).eq_or_lt with h0 | hL
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    have : γ h = q := by
      rw [← dist_eq_zero, dist_comm, hγ.dist_left (Ioc_subset_Icc_self hh), ← h0, mul_zero]
    rw [this, ← h0, mul_zero, mul_zero, add_zero]
  obtain ⟨σa, hσa⟩ := exists_isSeg g hd a q
  obtain ⟨σb, hσb⟩ := exists_isSeg g hd b q
  obtain ⟨ca, hca, hga⟩ := exists_geodesic_of_isSeg g hd hσa
  obtain ⟨cb, hcb, hgb⟩ := exists_geodesic_of_isSeg g hd hσb
  obtain ⟨cγ, hcγ, hgγ⟩ := exists_geodesic_of_isSeg g hd hγ
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have h0' := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have hca' : ca 0 = a ∧ ca 1 = q := ⟨(hca h0').trans hσa.1, (hca h1).trans hσa.2.1⟩
  have hcb' : cb 0 = b ∧ cb 1 = q := ⟨(hcb h0').trans hσb.1, (hcb h1).trans hσb.2.1⟩
  have hcγ' : cγ 0 = q := (hcγ h0').trans hγ.1
  obtain ⟨e, he, hqe⟩ : ∃ e ∈ atlas E M, q ∈ e.source :=
    ⟨chartAt E q, chart_mem_atlas E q, mem_chart_source E q⟩
  have hla := (hga 1 h1).2 e he (hca'.2.symm ▸ hqe)
  have hlb := (hgb 1 h1).2 e he (hcb'.2.symm ▸ hqe)
  have hlw := (hgγ 0 h0').2 e he (hcγ'.symm ▸ hqe)
  rw [hca'.2] at hla
  rw [hcb'.2] at hlb
  rw [hcγ'] at hlw
  have hOa : ∀ t ∈ Icc (0 : ℝ) 1, ca t ∈ O := fun t ht => hca ht ▸ hinO hσa ha hq t ht
  have hOb : ∀ t ∈ Icc (0 : ℝ) 1, cb t ∈ O := fun t ht => hcb ht ▸ hinO hσb hb hq t ht
  obtain ⟨Ka, hKa⟩ := exists_eventually_sq_dist_le g hd hO hk hK hca'
    (fun t ht => (hga t ht).1) hOa he hla hcγ' (hgγ 0 h0').1 hqe
  obtain ⟨Kb, hKb⟩ := exists_eventually_sq_dist_le g hd hO hk hK hcb'
    (fun t ht => (hgb t ht).1) hOb he hlb hcγ' (hgγ 0 h0').1 hqe
  obtain ⟨hR, hsub⟩ := hnear hσb hb hq ha
  have hAB := two_mul_inner_le_of_isSeg g hd hO hk hK hσb hcb (hgb 1 h1).1 hca'
    (fun t ht => (hga t ht).1) hOa he hqe hla hR hsub
  -- the sum of the two unit velocities is short
  have hG := isMetricOn_chartMetric g he
  have hy : e q ∈ e.target := e.map_source hqe
  set G := chartMetric g.inner e (e q)
  set A := deriv (e ∘ ca) 1
  set B := deriv (e ∘ cb) 1
  set w := deriv (e ∘ cγ) 0
  set v := dist b q • A + dist a q • B
  have hnn : ∀ u : E, 0 ≤ G u u := fun u => by
    rcases eq_or_ne u 0 with rfl | h
    · simp
    · exact (hG.pos _ hy u h).le
  have hvv : G v v ≤ (δ * (dist a q * dist b q)) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hang (mul_nonneg hda.le hdb.le)
    have h3 := mul_le_mul_of_nonneg_left hAB (mul_nonneg hda.le hdb.le)
    have hexp : G v v = dist b q ^ 2 * G A A + 2 * (dist a q * dist b q) * G B A +
        dist a q ^ 2 * G B B := by
      simp only [v, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, G, hG.symm (e q) A B]
      ring
    rw [hexp, hla, hlb]
    linarith
  have hcs : G w v ^ 2 ≤ G w w * G v v := by
    rcases eq_or_ne w 0 with h | h
    · simp [h]
    · have h2 := hnn (G w w • v - G w v • w)
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, G, hG.symm (e q) v w] at h2
      exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left (hG.pos _ hy w h)).1
        (by simp only [G]; linarith))
  have hS : dist b q * G w A + dist a q * G w B ≤ δ * (dist a q * dist b q) * dist q c := by
    have h2 : G w v ^ 2 ≤ (δ * (dist a q * dist b q) * dist q c) ^ 2 := by
      refine hcs.trans ?_
      rw [hlw, mul_pow _ (dist q c), mul_comm (dist q c ^ 2)]
      exact mul_le_mul_of_nonneg_right hvv (sq_nonneg _)
    have h3 := (abs_le_of_sq_le_sq' h2 (by positivity)).2
    simpa [v, mul_comm] using h3
  set C := Ka / (2 * dist a q) + Kb / (2 * dist b q)
  have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), h * C ≤ ε * dist q c ∧ h ≤ 1 :=
    (((continuous_mul_const C).tendsto' 0 0 (zero_mul _)).eventually_le_const
      (mul_pos hε hL)).and (eventually_le_nhds zero_lt_one)
  filter_upwards [nhdsWithin_le_nhds hKa, nhdsWithin_le_nhds hKb, nhdsWithin_le_nhds hsmall,
    self_mem_nhdsWithin] with h ea eb hh (hpos : 0 < h)
  rw [zero_add, hcγ ⟨hpos.le, hh.2⟩] at ea eb
  have amgm : ∀ x d : ℝ, 0 < d → x ≤ (x ^ 2 - d ^ 2) / (2 * d) + d := fun x d hd => by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - d)]
  have ea' : dist a (γ h) ≤ (2 * h * G w A + h ^ 2 * Ka) / (2 * dist a q) + dist a q := by
    refine (amgm _ _ hda).trans ?_
    gcongr
    linarith
  have eb' : dist b (γ h) ≤ (2 * h * G w B + h ^ 2 * Kb) / (2 * dist b q) + dist b q := by
    refine (amgm _ _ hdb).trans ?_
    gcongr
    linarith
  have hfirst : G w A / dist a q + G w B / dist b q ≤ δ * dist q c := by
    rw [div_add_div _ _ hda.ne' hdb.ne', div_le_iff₀ (by positivity)]
    linarith
  calc dist a (γ h) + dist b (γ h) ≤ dist a q + dist b q +
        (h * (G w A / dist a q + G w B / dist b q) + h * (h * C)) := by
        refine (add_le_add ea' eb').trans_eq ?_
        simp only [C]
        field_simp
        ring
    _ ≤ dist a q + dist b q + (h * (δ * dist q c) + h * (ε * dist q c)) := by
        linarith [mul_le_mul_of_nonneg_left hh.1 hpos.le,
          mul_le_mul_of_nonneg_left hfirst hpos.le]
    _ = dist a q + dist b q + (δ + ε) * (h * dist q c) := by ring

end Riemannian
