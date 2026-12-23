/-
Minimal segments in a thin tube about a minimal segment.
-/
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SupportFunctions

/-!
# Minimal segments in a tube of necks

Let `γ` be a minimal segment and `u` a width along it, small against the distance from `γ 0` and
nearly constant at its own scale, such that a point within `20 u` of `γ t` is within `17 u` of the
point of `γ` at the same distance from `γ 0`, as in a tube of necks.  Then the points that are
within `18 u` of the point of `γ` at the same distance form a tube which contains the segments
between its points.

* `ConicalScale.IsSpine`, `InTube`.
* `ConicalScale.IsSpine.inTube_segment`: segments stay in the tube.
* `ConicalScale.IsSpine.inTube_ray`: so do those from a point of `γ`, and their lengths are the
  parameters along `γ`, up to the width.
-/

open Set Filter Metric
open scoped Topology
open LocalModels (IsSeg)

namespace ConicalScale

variable {X : Type*} [MetricSpace X] {γ : ℝ → X} {u : ℝ → ℝ} {a b : ℝ}

/-- The minimal segment `γ` is the spine of a tube of width `u` at the parameters in `[a, b]`. -/
structure IsSpine (γ : ℝ → X) (u : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The parameters are positive. -/
  pos : 0 < a
  /-- The curve is minimal. -/
  isometric : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, dist (γ s) (γ t) = |s - t|
  /-- The width is continuous. -/
  continuousOn : ContinuousOn u (Icc a b)
  /-- The width is positive. -/
  width_pos : ∀ t ∈ Icc a b, 0 < u t
  /-- The width is small against the distance from the start. -/
  width_le : ∀ t ∈ Icc a b, u t ≤ t / 1000
  /-- The width is nearly constant at its own scale. -/
  width_near : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, |t - t'| ≤ 40 * u t → |u t' - u t| ≤ u t / 20
  /-- Near `γ` the distance from `γ 0` is the parameter along `γ`. -/
  spine : ∀ t ∈ Icc a b, ∀ z, dist (γ t) z ≤ 20 * u t →
    dist z (γ (dist (γ 0) z)) ≤ 17 * u t

/-- The point `z` is within `18 u` of the point of `γ` at the same distance from `γ 0`, which is in
`[r, s]`. -/
def InTube (γ : ℝ → X) (u : ℝ → ℝ) (r s : ℝ) (z : X) : Prop :=
  dist (γ 0) z ∈ Icc r s ∧ dist z (γ (dist (γ 0) z)) ≤ 18 * u (dist (γ 0) z)

theorem InTube.mono {r s r' s' : ℝ} {z : X} (h : InTube γ u r s z) (hr : r' ≤ r) (hs : s ≤ s') :
    InTube γ u r' s' z :=
  ⟨Icc_subset_Icc hr hs h.1, h.2⟩

namespace IsSpine

variable (h : IsSpine γ u a b)

include h

theorem dist_start {t : ℝ} (ht : t ∈ Icc 0 b) : dist (γ 0) (γ t) = t := by
  rw [h.isometric 0 ⟨le_rfl, ht.1.trans ht.2⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]

/-- A spine restricted to fewer parameters is a spine. -/
theorem mono {b' : ℝ} (hb : b' ≤ b) : IsSpine γ u a b' :=
  ⟨h.pos, fun s hs t ht => h.isometric s (Icc_subset_Icc le_rfl hb hs) t
    (Icc_subset_Icc le_rfl hb ht), h.continuousOn.mono (Icc_subset_Icc le_rfl hb),
    fun t ht => h.width_pos t (Icc_subset_Icc le_rfl hb ht),
    fun t ht => h.width_le t (Icc_subset_Icc le_rfl hb ht),
    fun t ht t' ht' => h.width_near t (Icc_subset_Icc le_rfl hb ht) t'
      (Icc_subset_Icc le_rfl hb ht'),
    fun t ht => h.spine t (Icc_subset_Icc le_rfl hb ht)⟩

/-- The points of `γ` are in the tube. -/
theorem inTube_self {t : ℝ} (ht : t ∈ Icc a b) : InTube γ u t t (γ t) := by
  rw [InTube, h.dist_start ⟨h.pos.le.trans ht.1, ht.2⟩, dist_self]
  exact ⟨⟨le_rfl, le_rfl⟩, mul_nonneg (by norm_num) (h.width_pos t ht).le⟩

/-- A point within `20 u` of `γ t` is in the tube, if its distance from `γ 0` is in `[a, b]`. -/
theorem inTube_of_dist_le {t : ℝ} (ht : t ∈ Icc a b) {z : X} (hz : dist (γ t) z ≤ 20 * u t)
    (hl : dist (γ 0) z ∈ Icc a b) : InTube γ u a b z := by
  refine ⟨hl, (h.spine t ht z hz).trans ?_⟩
  have h1 : |t - dist (γ 0) z| ≤ 40 * u t := by
    have h0 := h.dist_start ⟨h.pos.le.trans ht.1, ht.2⟩
    have := h.width_pos t ht
    calc |t - dist (γ 0) z| = |dist (γ t) (γ 0) - dist z (γ 0)| := by
          rw [dist_comm (γ t), h0, dist_comm (γ 0) z]
      _ ≤ dist (γ t) z := abs_dist_sub_le _ _ _
      _ ≤ 40 * u t := by linarith
  linarith [(abs_le.1 (h.width_near t ht _ hl h1)).1, h.width_pos t ht]

/-- A path that starts in the tube and keeps its distance from `γ 0` in `[a, b]` stays in it. -/
theorem inTube_path {σ : ℝ → X} {p q : ℝ} (hσ : ContinuousOn σ (Icc p q))
    (hl : ∀ v ∈ Icc p q, dist (γ 0) (σ v) ∈ Icc a b) (hp : InTube γ u a b (σ p)) :
    ∀ v ∈ Icc p q, InTube γ u a b (σ v) := by
  set s := {v ∈ Icc p q | InTube γ u a b (σ v)} with hs
  have hd : ContinuousOn (fun v => dist (γ 0) (σ v)) (Icc p q) :=
    continuous_dist.comp_continuousOn (continuousOn_const.prodMk hσ)
  have hγ : ContinuousOn γ (Icc a b) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun t ht t' ht' => ?_).continuousOn
    rw [h.isometric t ⟨h.pos.le.trans ht.1, ht.2⟩ t' ⟨h.pos.le.trans ht'.1, ht'.2⟩, Real.dist_eq,
      NNReal.coe_one, one_mul]
  have hγd : ContinuousOn (fun v => dist (σ v) (γ (dist (γ 0) (σ v)))) (Icc p q) :=
    continuous_dist.comp_continuousOn (hσ.prodMk (hγ.comp hd fun v hv => hl v hv))
  have hu : ContinuousOn (fun v => 18 * u (dist (γ 0) (σ v))) (Icc p q) :=
    continuousOn_const.mul (h.continuousOn.comp hd fun v hv => hl v hv)
  have hclosed : IsClosed (s ∩ Icc p q) := by
    have : s ∩ Icc p q =
        {v ∈ Icc p q | dist (σ v) (γ (dist (γ 0) (σ v))) ≤ 18 * u (dist (γ 0) (σ v))} := by
      ext v
      simp only [hs, InTube, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hv => ⟨hv.2, hv.1.2.2⟩, fun hv => ⟨⟨hv.1, hl v hv.1, hv.2⟩, hv.1⟩⟩
    rw [this]
    exact isClosed_Icc.isClosed_le hγd hu
  intro v hv
  refine (hclosed.Icc_subset_of_forall_mem_nhdsWithin ⟨left_mem_Icc.2 (hv.1.trans hv.2), hp⟩
    (fun w ⟨hw, hw'⟩ => ?_) hv).2
  have hwI : w ∈ Icc p q := ⟨hw'.1, hw'.2.le⟩
  obtain ⟨hl0, hd0⟩ := hw.2
  have hu0 := h.width_pos _ hl0
  have hlt : dist (γ (dist (γ 0) (σ w))) (σ w) < 20 * u (dist (γ 0) (σ w)) := by
    rw [dist_comm]; linarith
  have hsub : 𝓝[>] w ≤ 𝓝[Icc p q] w :=
    nhdsWithin_le_iff.2 (Icc_mem_nhdsGT_of_mem hw')
  have hev : ∀ᶠ v in 𝓝[>] w, dist (γ (dist (γ 0) (σ w))) (σ v) <
      20 * u (dist (γ 0) (σ w)) :=
    ((continuous_dist.comp_continuousOn (continuousOn_const.prodMk hσ)) w hwI).eventually
      (Iio_mem_nhds hlt) |>.filter_mono hsub
  filter_upwards [hev, Icc_mem_nhdsGT_of_mem hw'] with v hv hvI
  exact ⟨hvI, h.inTube_of_dist_le hl0 hv.le (hl v hvI)⟩

/-- A segment from `γ 0` to a point of the tube runs in it as far as the parameter `a`. -/
theorem inTube_from_start {z : X} (hz : InTube γ u a b z) {η : ℝ → X} (hη : IsSeg η (γ 0) z)
    {r : ℝ} (hr : r ∈ Icc a (dist (γ 0) z)) :
    InTube γ u r r (η (r / dist (γ 0) z)) := by
  set L := dist (γ 0) z
  have hL : 0 < L := h.pos.trans_le (hr.1.trans hr.2)
  have hm : ∀ v ∈ Icc (0 : ℝ) (L - a), (L - v) / L ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨div_nonneg (by linarith [hv.2, h.pos]) hL.le, (div_le_one hL).2 (by linarith [hv.1])⟩
  have hdist : ∀ v ∈ Icc (0 : ℝ) (L - a), dist (γ 0) (η ((L - v) / L)) = L - v := fun v hv => by
    rw [hη.dist_left (hm v hv), div_mul_cancel₀ _ hL.ne']
  have key := h.inTube_path (σ := fun v => η ((L - v) / L)) (p := 0) (q := L - a)
    (hη.continuousOn.comp (by fun_prop) hm)
    (fun v hv => by
      rw [hdist v hv]
      exact ⟨by linarith [hv.2], by linarith [hv.1, hz.1.2]⟩)
    (by simpa [hL.ne', hη.2.1] using hz) (L - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  simp only [sub_sub_cancel] at key
  have := hη.dist_left (t := r / L)
    ⟨div_nonneg (h.pos.le.trans hr.1) hL.le, (div_le_one hL).2 hr.2⟩
  rw [div_mul_cancel₀ _ hL.ne'] at this
  exact ⟨by rw [this]; exact ⟨le_rfl, le_rfl⟩, key.2⟩

/-- The distance between points of the tube is the difference of their parameters, up to the
width. -/
theorem dist_le (hseg : ∀ x y : X, ∃ η, IsSeg η x y) {p q : X} (hp : InTube γ u a b p)
    (hq : InTube γ u a b q) (hle : dist (γ 0) p ≤ dist (γ 0) q) :
    dist p q ≤ dist (γ 0) q - dist (γ 0) p + 36 * u (dist (γ 0) p) := by
  obtain ⟨η, hη⟩ := hseg (γ 0) q
  set r := dist (γ 0) p
  set L := dist (γ 0) q
  have hrI : r ∈ Icc a L := ⟨hp.1.1, hle⟩
  have hm := h.inTube_from_start hq hη hrI
  have hL : 0 < L := h.pos.trans_le (hrI.1.trans hle)
  have hrL : r / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg dist_nonneg hL.le, (div_le_one hL).2 hle⟩
  have h1 : dist (η (r / L)) q = L - r := by
    rw [hη.dist_right hrL, sub_mul, one_mul, div_mul_cancel₀ _ hL.ne']
  have h2 := hm.2
  rw [le_antisymm hm.1.2 hm.1.1] at h2
  have h3 := dist_triangle p (γ r) (η (r / L))
  have h4 := dist_triangle p (η (r / L)) q
  have h5 : dist p (γ r) ≤ 18 * u r := hp.2
  rw [dist_comm (γ r)] at h3
  linarith

/-- **Segments stay in the tube.** A segment between two points of the tube with parameters in
`[r, s]`, `2 a ≤ r`, stays in it, with parameters in `[r/2, s + e]`, where `18 u ≤ e`. -/
theorem inTube_segment (hseg : ∀ x y : X, ∃ η, IsSeg η x y) {r s e : ℝ} {p q : X}
    (hp : InTube γ u r s p) (hq : InTube γ u r s q) (hr : 2 * a ≤ r)
    (he : ∀ l ∈ Icc a b, 18 * u l ≤ e) (hsb : s ≤ b) (hs : s + e ≤ b)
    {η : ℝ → X} (hη : IsSeg η p q) : ∀ v ∈ Icc (0 : ℝ) 1, InTube γ u (r / 2) (s + e) (η v) := by
  have ha := h.pos
  have hp' : InTube γ u a b p := hp.mono (by linarith) hsb
  have hq' : InTube γ u a b q := hq.mono (by linarith) hsb
  set U := min (min (dist (γ 0) p) (dist (γ 0) q) / 10) (2 * e)
  have hd : dist p q ≤ |dist (γ 0) q - dist (γ 0) p| + U := by
    have hle : ∀ {x y : X}, InTube γ u a b x → InTube γ u a b y → dist (γ 0) x ≤ dist (γ 0) y →
        dist x y ≤ |dist (γ 0) y - dist (γ 0) x| +
          min (min (dist (γ 0) x) (dist (γ 0) y) / 10) (2 * e) := fun {x y} hx hy hxy => by
      have h1 := h.dist_le hseg hx hy hxy
      have h2 := h.width_le _ hx.1
      have h3 := he _ hx.1
      rw [min_eq_left hxy, abs_of_nonneg (sub_nonneg.2 hxy), ← min_add_add_left]
      exact le_min (by linarith [dist_nonneg (x := γ 0) (y := x)]) (by linarith)
    rcases le_total (dist (γ 0) p) (dist (γ 0) q) with hc | hc
    · exact hle hp' hq' hc
    · have h1 := hle hq' hp' hc
      rw [min_comm (dist (γ 0) q), dist_comm q p, abs_sub_comm] at h1
      exact h1
  have hU1 : U ≤ min (dist (γ 0) p) (dist (γ 0) q) / 10 := min_le_left _ _
  have hU2 : U ≤ 2 * e := min_le_right _ _
  have hl : ∀ v ∈ Icc (0 : ℝ) 1, dist (γ 0) (η v) ∈ Icc (r / 2) (s + e) := fun v hv => by
    have h1 := hη.dist_left hv
    have h2 := hη.dist_right hv
    have h3 := dist_triangle (γ 0) (η v) q
    have h4 := dist_triangle (γ 0) (η v) p
    have h5 := dist_triangle (γ 0) p (η v)
    have h6 := dist_triangle (γ 0) q (η v)
    rw [dist_comm (η v) p] at h4
    rw [dist_comm q (η v)] at h6
    have := hp.1.1
    have := hp.1.2
    have := hq.1.1
    have := hq.1.2
    constructor <;> rcases le_total (dist (γ 0) p) (dist (γ 0) q) with hle | hle
    all_goals
      first
        | rw [min_eq_left hle] at hU1; rw [abs_of_nonneg (sub_nonneg.2 hle)] at hd
        | rw [min_eq_right hle] at hU1; rw [abs_of_nonpos (sub_nonpos.2 hle)] at hd
      linarith
  intro v hv
  exact ⟨hl v hv, (h.inTube_path hη.continuousOn
    (fun w hw => Icc_subset_Icc (by linarith) hs (hl w hw))
    (by rw [hη.1]; exact hp') v hv).2⟩

/-- The distance from `γ c` to a point of the tube further out. -/
theorem abs_dist_spine_le {c : ℝ} (hc : c ∈ Icc 0 b) {z : X} (hz : InTube γ u a b z)
    (hcz : c ≤ dist (γ 0) z) :
    |dist (γ c) z - (dist (γ 0) z - c)| ≤ 18 * u (dist (γ 0) z) := by
  set l := dist (γ 0) z
  have h1 : dist (γ c) (γ l) = l - c := by
    rw [h.isometric c hc l ⟨dist_nonneg, hz.1.2⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hcz)]
  calc |dist (γ c) z - (l - c)| = |dist z (γ c) - dist (γ l) (γ c)| := by
        rw [dist_comm z, dist_comm (γ l), h1]
    _ ≤ dist z (γ l) := abs_dist_sub_le _ _ _
    _ ≤ 18 * u l := hz.2

/-- A point of the tube beyond twice the distance of `γ c` from `γ 0`: its parameter and its
distance from `γ c`. -/
theorem dist_spine_near {c : ℝ} (hc : c ∈ Icc a b) {z : X} (hz : InTube γ u a b z)
    (hρ : c ≤ dist (γ c) z) (hb : c + dist (γ c) z ≤ b) :
    c ≤ dist (γ 0) z ∧ |dist (γ 0) z - (c + dist (γ c) z)| ≤ 18 * u (dist (γ 0) z) ∧
      dist z (γ (c + dist (γ c) z)) ≤ 38 * u (c + dist (γ c) z) := by
  set l := dist (γ 0) z
  set ρ := dist (γ c) z
  have hc0 : c ∈ Icc 0 b := ⟨h.pos.le.trans hc.1, hc.2⟩
  have hul := h.width_le l hz.1
  have hl0 : c ≤ l := by
    by_contra hlt
    have h1 : ρ ≤ c - l + 18 * u l := by
      have h2 : dist (γ c) (γ l) = c - l := by
        rw [h.isometric c hc0 l ⟨dist_nonneg, hz.1.2⟩, abs_of_nonneg (by linarith)]
      have h3 := dist_triangle_right (γ c) z (γ l)
      linarith [hz.2]
    linarith [h.pos.trans_le hz.1.1]
  have habs : |l - (c + ρ)| ≤ 18 * u l := by
    have := h.abs_dist_spine_le hc0 hz hl0
    rw [abs_sub_comm] at this
    rwa [show l - (c + ρ) = l - c - ρ by ring]
  refine ⟨hl0, habs, ?_⟩
  have hu0 := h.width_pos l hz.1
  have hcρ : c + ρ ∈ Icc a b := ⟨by linarith [hc.1, dist_nonneg (x := γ c) (y := z)], hb⟩
  have h1 := h.width_near l hz.1 _ hcρ (habs.trans (by linarith))
  have h2 : dist z (γ (c + ρ)) ≤ 18 * u l + 18 * u l := by
    refine (dist_triangle z (γ l) _).trans (add_le_add hz.2 ?_)
    rw [h.isometric l ⟨dist_nonneg, hz.1.2⟩ _ ⟨h.pos.le.trans hcρ.1, hb⟩]
    exact habs
  linarith [(abs_le.1 h1).1]

/-- **Rays from a point of the spine.** A segment from `γ c` to a point `z` of the tube at distance
`ρ ≥ c` from it stays in the tube, with parameters in `[c/2, c + ρ + 2 e]`, where `18 u ≤ e`. -/
theorem inTube_ray (hseg : ∀ x y : X, ∃ η, IsSeg η x y) {c e : ℝ} (hc : 2 * a ≤ c) {z : X}
    (hz : InTube γ u a b z) (hρ : c ≤ dist (γ c) z) (he : ∀ l ∈ Icc a b, 18 * u l ≤ e)
    (hb : c + dist (γ c) z + 2 * e ≤ b) {η : ℝ → X} (hη : IsSeg η (γ c) z) :
    ∀ v ∈ Icc (0 : ℝ) 1, InTube γ u (c / 2) (c + dist (γ c) z + 2 * e) (η v) := by
  have ha := h.pos
  have he0 : 0 < e := by linarith [he _ hz.1, h.width_pos _ hz.1]
  have hd := dist_nonneg (x := γ c) (y := z)
  obtain ⟨h1, h2, -⟩ := h.dist_spine_near (c := c) ⟨by linarith, by linarith⟩ hz hρ (by linarith)
  have hl : dist (γ 0) z ≤ c + dist (γ c) z + e := by
    linarith [(abs_le.1 h2).2, he _ hz.1]
  have hself := h.inTube_self (t := c) ⟨by linarith, by linarith⟩
  intro v hv
  refine (h.inTube_segment hseg (hself.mono le_rfl (by linarith : c ≤ c + dist (γ c) z + e))
    ⟨⟨h1, hl⟩, hz.2⟩ hc he (by linarith) (by linarith) hη v hv).mono le_rfl (le_of_eq ?_)
  ring

end IsSpine

end ConicalScale
