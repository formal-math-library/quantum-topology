/-
The jumps of a function on the regions balance along a closed curve.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Crossing

/-!
# The jumps balance along a closed curve

Let a function be constant on the regions cut out by a closed curve `c` and a closed set `B` that
consists, near its points on `c`, of arcs of other curves crossing `c` transversally.  Its value
next to the left side of `c` changes at a crossing by the jump across the other curve times the
sign of the crossing, and comes back after one turn.  So the jumps weighted by the intersection
numbers add up to zero: a boundary has intersection number zero with a closed curve.

## Main results

* `FloerAnalysis.CurveBalance.eventually_leftValue_crossing`: the change at a crossing.
* `FloerAnalysis.CurveBalance.sum_mul_algebraicIntersection_eq_zero`: the balance.
-/

noncomputable section

open Set Filter Metric Topology Complex Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open BorderedFloer.IndexAdditivity
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerAnalysis.CurveBalance

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The value of a function next to the left side of a curve. -/
def leftValue (f : S → ℤ) (c : Circle → S) (θ : ℝ) : ℤ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε => f (sidePoint c θ ε)

/-- The value on the left has the period of the circle. -/
theorem leftValue_add_two_pi (f : S → ℤ) (c : Circle → S) (θ : ℝ) :
    leftValue f c (θ + 2 * π) = leftValue f c θ := by
  simp [leftValue, sidePoint, Circle.exp_add]

variable [RiemannSurface S] {A B : Set S} {f : S → ℤ} {c b : Circle → S} {θ φ : ℝ}

/-- In a chart along the curve the value on the left is read next to the direction of the curve. -/
theorem leftValue_eq_of_chart {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening 1 p Ψ)
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun t : ℝ => c (Circle.exp t)) θ)
    {u w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ≠ 0) (hu : u ∈ ball (0 : ℂ) 1)
    (hline : ∀ᶠ s : ℝ in 𝓝 0, Ψ.symm (u + s * w) = c (Circle.exp (θ + r * s))) {n : ℤ}
    (hleft : ∀ᶠ z in 𝓝 u, 0 < (conj w * (z - u)).im → f (Ψ.symm z) = n) :
    leftValue f c θ = n := by
  obtain ⟨ht, hs⟩ := eventually_sidePoint_side hΨ hc hr hw hu hline
  refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [(ht.eventually hleft).filter_mono nhdsWithin_le_nhds,
    hs.filter_mono (nhdsWithin_mono _ fun ε hε => (ne_of_gt (hε : (0 : ℝ) < ε))),
    self_mem_nhdsWithin] with ε hl hp (hε : (0 : ℝ) < ε)
  have := hl (pos_of_mul_pos_right hp.2 hε.le)
  rwa [Ψ.left_inv hp.1] at this

/-- Along a branch that meets no point of the other set the value on the left is locally
constant. -/
theorem eventually_leftValue_eq
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x) (hB : IsClosed B)
    (h : IsBranch A c θ) (hθB : c (Circle.exp θ) ∉ B) :
    ∀ᶠ t in 𝓝 θ, leftValue f c t = leftValue f c θ := by
  obtain ⟨r, Ψ, hr, hΨ, hsa, hax⟩ := exists_chart_of_branch hB h hθB
  set T : Set ℂ := ball 0 1 ∩ {z | 0 < z.im}
  have hT : IsPreconnected T :=
    ((convex_ball 0 1).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected
  have hoff : Ψ.symm '' T ⊆ (A ∪ B)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ hmem
    have hwt : w ∈ Ψ.target := hΨ.target_eq ▸ hw.1
    have h0 := hax _ (Ψ.map_target hwt) hmem
    rw [Ψ.right_inv hwt] at h0
    exact absurd h0 (ne_of_gt (hw.2 : 0 < w.im))
  have hpre : IsPreconnected (Ψ.symm '' T) :=
    hT.image _ (Ψ.continuousOn_symm.mono fun w hw => hΨ.target_eq ▸ hw.1)
  have hmid : I / 2 ∈ T := ⟨by rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num, by simp⟩
  have key : ∀ᶠ u : ℝ in 𝓝 0, leftValue f c (θ + r * u) = f (Ψ.symm (I / 2)) := by
    filter_upwards [((show Continuous fun u : ℝ => θ + r * u by fun_prop).tendsto' 0 θ
      (by simp)).eventually h.smooth, ball_mem_nhds (0 : ℝ) one_pos] with u hu hu1
    have hub : (u : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real]
      exact mem_ball_zero_iff.1 hu1
    refine leftValue_eq_of_chart hΨ hu hr one_ne_zero hub ?_ ?_
    · filter_upwards [(show Continuous fun t : ℝ => u + t by fun_prop).tendsto' 0 u (by simp)
        |>.eventually_mem (isOpen_ball.mem_nhds hu1)] with t ht
      have := hsa (u + t) (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 ht)
      rw [show (u : ℂ) + t * 1 = ((u + t : ℝ) : ℂ) by push_cast; ring, this]
      congr 2
      ring
    · filter_upwards [isOpen_ball.mem_nhds hub] with z hz hpos
      exact eq_of_isPreconnected hf hpre hoff ⟨z, ⟨hz, by simpa using hpos⟩, rfl⟩ ⟨_, hmid, rfl⟩
  have hinv : Tendsto (fun t : ℝ => (t - θ) / r) (𝓝 θ) (𝓝 0) :=
    (show Continuous fun t : ℝ => (t - θ) / r by fun_prop).tendsto' θ 0 (by simp)
  filter_upwards [hinv.eventually key] with t ht
  have h0 := key.self_of_nhds
  rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel] at ht
  rw [mul_zero, add_zero] at h0
  rw [ht, h0]

/-- At a crossing the sign of the chart along both curves is the sign of the crossing. -/
theorem crossingSign_eq_of_chart (ha : IsBranch A c θ) (hb : IsBranch B b φ)
    (hab : c (Circle.exp θ) = b (Circle.exp φ)) {r s : ℝ} (hs : s = 1 ∨ s = -1)
    {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening 1 (c (Circle.exp θ)) Ψ)
    (hsa : ∀ u : ℝ, |u| < 1 → Ψ.symm u = c (Circle.exp (θ + r * u)))
    (hsb : ∀ u : ℝ, |u| < 1 → Ψ.symm (u * I) = b (Circle.exp (φ + s * (r * u)))) :
    (crossingSign c b (Circle.exp θ) (Circle.exp φ) : ℝ) = s := by
  set p := c (Circle.exp θ)
  set F := chartAt ℂ p ∘ Ψ.symm
  set L := fderiv ℝ F 0
  have hFd : HasFDerivAt F L 0 :=
    ((hΨ.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt
  have hball : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 := by
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with u hu
    simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 hu
  have hd : ∀ w : ℂ, HasDerivAt (fun u : ℝ => F (u * w)) (L w) 0 := fun w =>
    hFd.comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w) (by simp)
  have hLa : L 1 = (r : ℂ) * velocity c (Circle.exp θ) := by
    have h2 := (ha.arc r).2
    refine (hd 1).unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [hball] with u hu
    simp [F, p, hsa u hu]
  have hLb : L I = ((s * r : ℝ) : ℂ) * velocity b (Circle.exp φ) := by
    have h2 := (hb.arc (s * r)).2
    rw [← hab] at h2
    refine (hd I).unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [hball] with u hu
    simp [F, p, hsb u hu, mul_assoc]
  have hdet : 0 < L.det := hΨ.det_pos 0 (mem_ball_self one_pos)
  have h := im_conj_map_mul L 1 I
  rw [hLa, hLb, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Complex.im_ofReal_mul] at h
  simp only [map_one, one_mul, Complex.I_im] at h
  unfold crossingSign
  rcases hs with rfl | rfl
  · rw [sign_pos (by nlinarith [mul_self_nonneg r])]
    simp
  · rw [sign_neg (by nlinarith [mul_self_nonneg r])]
    simp

/-- **At a crossing the value on the left changes** by the jump across the other curve times the
sign of the crossing. -/
theorem eventually_leftValue_crossing
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (ha : IsBranch A c θ) (hb : IsBranch B b φ) (hab : c (Circle.exp θ) = b (Circle.exp φ))
    (hcross : (conj (velocity c (Circle.exp θ)) * velocity b (Circle.exp φ)).im ≠ 0) {k : ℤ}
    (hk : ∀ᶠ t in 𝓝 φ, b (Circle.exp t) ∉ A → HasJump f b t k) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), leftValue f c (θ + e) - leftValue f c (θ - e) =
      -(k * crossingSign c b (Circle.exp θ) (Circle.exp φ)) := by
  obtain ⟨r, s, Ψ, hr, hs, hΨ, hsa, hsb, hax⟩ := exists_chart_of_crossing ha hb hab hcross
  have hcc : IsCrossingChart univ A B (c (Circle.exp θ)) (CornerChart.onUniv Ψ) :=
    CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  set Q : ZMod 4 → ℤ := fun j => f (quadrantPoint (CornerChart.onUniv Ψ) j)
  have hQ : ∀ {j : ZMod 4} {z : ℂ}, z ∈ HeegaardFloer.sector j → f (Ψ.symm z) = Q j :=
    fun hz => CornerChart.apply_eq_quadrantPoint hf hcc hz
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have hre : ∀ {q : ℝ → Prop} {z₀ : ℂ}, (∀ᶠ x in 𝓝 z₀.re, q x) → ∀ᶠ z in 𝓝 z₀, q z.re :=
    fun hq => (Complex.continuous_re.tendsto _).eventually hq
  have hline : ∀ u : ℝ, u ∈ ball (0 : ℝ) 1 → ∀ᶠ t : ℝ in 𝓝 0,
      Ψ.symm ((u : ℂ) + t * 1) = c (Circle.exp (θ + r * u + r * t)) := fun u hu1 => by
    filter_upwards [(show Continuous fun t : ℝ => u + t by fun_prop).tendsto' 0 u (by simp)
      |>.eventually_mem (isOpen_ball.mem_nhds hu1)] with t ht
    have := hsa (u + t) (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 ht)
    rw [show (u : ℂ) + t * 1 = ((u + t : ℝ) : ℂ) by push_cast; ring, this]
    congr 2
    ring
  -- on the two halves of the curve
  have hval : ∀ᶠ u : ℝ in 𝓝 0, (0 < u → leftValue f c (θ + r * u) = Q 0) ∧
      (u < 0 → leftValue f c (θ + r * u) = Q 1) := by
    filter_upwards [((show Continuous fun u : ℝ => θ + r * u by fun_prop).tendsto' 0 θ
      (by simp)).eventually ha.smooth, ball_mem_nhds (0 : ℝ) one_pos] with u hu hu1
    have hub : (u : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real]
      exact mem_ball_zero_iff.1 hu1
    refine ⟨fun hpos => ?_, fun hneg => ?_⟩ <;>
      refine leftValue_eq_of_chart hΨ hu hr one_ne_zero hub (hline u hu1) ?_
    · filter_upwards [hre (eventually_gt_nhds (by simpa using hpos : (0 : ℝ) < (u : ℂ).re)),
        isOpen_ball.mem_nhds hub] with z hz hzb hzi
      refine hQ ((Manifold3.mem_sector_iff 0 z).2 ⟨mem_ball_zero_iff.1 hzb, ?_, ?_⟩)
      · simpa using hz
      · simpa using hzi
    · filter_upwards [hre (eventually_lt_nhds (by simpa using hneg : (u : ℂ).re < 0)),
        isOpen_ball.mem_nhds hub] with z hz hzb hzi
      refine hQ ((Manifold3.mem_sector_iff 1 z).2 ⟨mem_ball_zero_iff.1 hzb, ?_, ?_⟩)
      · simpa [hv1] using hz
      · simpa [hv1] using hzi
  -- the jump read on the upper half of the imaginary axis
  have hjump : (Q 1 - Q 0 : ℤ) = k * crossingSign c b (Circle.exp θ) (Circle.exp φ) := by
    have hl : Tendsto (fun t : ℝ => φ + s * (r * t)) (𝓝 0) (𝓝 φ) :=
      (show Continuous fun t : ℝ => φ + s * (r * t) by fun_prop).tendsto' 0 φ (by simp)
    obtain ⟨t, ⟨hsm, hj, ht1⟩, ht0⟩ := ((((hl.eventually hb.smooth).and ((hl.eventually hk).and
      (ball_mem_nhds (0 : ℝ) one_pos))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have ht0' : (0 : ℝ) < t := ht0
    have htb : (t : ℂ) * I ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      exact mem_ball_zero_iff.1 ht1
    have htt : (t : ℂ) * I ∈ Ψ.target := hΨ.target_eq ▸ htb
    have habs : |t| < 1 := by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 ht1
    have hnot : b (Circle.exp (φ + s * (r * t))) ∉ A := fun hA => by
      rw [← hsb t habs] at hA
      have := ((hax _ (Ψ.map_target htt)).1).1 hA
      rw [Ψ.right_inv htt] at this
      simp [ht0'.ne'] at this
    have hw : (s : ℂ) * I ≠ 0 :=
      mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) I_ne_zero
    have hlb : ∀ᶠ x : ℝ in 𝓝 0, Ψ.symm ((t : ℂ) * I + x * ((s : ℂ) * I)) =
        b (Circle.exp (φ + s * (r * t) + r * x)) := by
      filter_upwards [(show Continuous fun x : ℝ => t + s * x by fun_prop).tendsto' 0 t (by simp)
        |>.eventually_mem (isOpen_ball.mem_nhds ht1)] with x hx
      rw [show (t : ℂ) * I + x * ((s : ℂ) * I) = ((t + s * x : ℝ) : ℂ) * I by push_cast; ring,
        hsb _ (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 hx)]
      congr 2
      linear_combination (r * x) * hs2
    obtain ⟨htd, hside⟩ := eventually_sidePoint_side hΨ hsm hr hw htb hlb
    have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
        exact neg_ne_zero.2 hε.ne'
    have him : ∀ᶠ z in 𝓝 ((t : ℂ) * I), 0 < z.im ∧ z ∈ ball (0 : ℂ) 1 :=
      ((Complex.continuous_im.tendsto' _ t (by simp)).eventually (eventually_gt_nhds ht0')).and
        (isOpen_ball.mem_nhds htb)
    obtain ⟨ε, h1, h2, h3, h4, h5, hε⟩ := ((hj hnot).and
      ((hside.filter_mono (nhdsWithin_mono _ fun ε hε => (ne_of_gt (hε : (0 : ℝ) < ε)))).and
      ((hneg.eventually hside).and
      (((htd.eventually him).filter_mono nhdsWithin_le_nhds).and
      ((hneg.eventually ((htd.eventually him).filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))))))).exists
    have hε' : (0 : ℝ) < ε := hε
    have hL := pos_of_mul_pos_right h2.2 hε'.le
    have hR : (conj ((s : ℂ) * I) * (Ψ (sidePoint b (φ + s * (r * t)) (-ε)) - t * I)).im < 0 := by
      nlinarith [h3.2]
    rw [← Ψ.left_inv h2.1, ← Ψ.left_inv h3.1] at h1
    simp only [mul_im, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_re, neg_re, neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, sub_re, sub_im] at hL hR
    have hq : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → 0 < z.im →
        (0 < z.re → f (Ψ.symm z) = Q 0) ∧ (z.re < 0 → f (Ψ.symm z) = Q 1) := fun z hzb hzi =>
      ⟨fun hzr => hQ ((Manifold3.mem_sector_iff 0 z).2
        ⟨mem_ball_zero_iff.1 hzb, by simpa using hzr, by simpa using hzi⟩),
      fun hzr => hQ ((Manifold3.mem_sector_iff 1 z).2
        ⟨mem_ball_zero_iff.1 hzb, by simpa [hv1] using hzr, by simpa [hv1] using hzi⟩)⟩
    have hsign := crossingSign_eq_of_chart ha hb hab hs hΨ hsa hsb
    rcases hs with rfl | rfl
    · rw [(hq _ h4.2 h4.1).2 (by linarith), (hq _ h5.2 h5.1).1 (by linarith)] at h1
      rw [show crossingSign c b (Circle.exp θ) (Circle.exp φ) = 1 by exact_mod_cast hsign]
      linarith
    · rw [(hq _ h4.2 h4.1).1 (by linarith), (hq _ h5.2 h5.1).2 (by linarith)] at h1
      rw [show crossingSign c b (Circle.exp θ) (Circle.exp φ) = -1 by exact_mod_cast hsign]
      linarith
  have hscale : ∀ t : ℝ, Tendsto (fun e : ℝ => t * e / r) (𝓝[>] 0) (𝓝 0) := fun t =>
    ((show Continuous fun e : ℝ => t * e / r by fun_prop).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [(hscale 1).eventually hval, (hscale (-1)).eventually hval,
    self_mem_nhdsWithin] with e hp hm (he : (0 : ℝ) < e)
  have h1 := hp.1 (div_pos (by linarith) hr)
  have h2 := hm.2 (div_neg_of_neg_of_pos (by linarith) hr)
  rw [mul_div_cancel₀ _ hr.ne', one_mul] at h1
  rw [mul_div_cancel₀ _ hr.ne', neg_one_mul, ← sub_eq_add_neg] at h2
  rw [h1, h2, ← hjump, neg_sub]

/-- An angle of a point of the circle in one turn. -/
theorem exists_angle (s : Circle) : ∃ v ∈ Ico (0 : ℝ) (2 * π), Circle.exp v = s := by
  refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg s), ?_, ?_⟩
  · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg s)
  · rw [← Circle.exp_arg s]
    refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg s), ?_⟩
    have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (Complex.arg (s : ℂ))
    rw [zsmul_eq_mul] at h
    simp only [Circle.exp_arg]
    push_cast
    linarith

/-- Two angles in one turn of one point are equal. -/
theorem angle_unique {v w : ℝ} (hv : v ∈ Ico (0 : ℝ) (2 * π)) (hw : w ∈ Ico (0 : ℝ) (2 * π))
    (h : Circle.exp v = Circle.exp w) : v = w := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : (m : ℝ) < 1 := by nlinarith [hv.2, hw.1, Real.pi_pos]
  have h2 : (-1 : ℝ) < m := by nlinarith [hw.2, hv.1, Real.pi_pos]
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : -1 < m := by exact_mod_cast h2
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- **The balance along a closed curve.**  The jumps across the curves that cross a closed curve,
weighted by their intersection numbers with it, add up to zero. -/
theorem sum_mul_algebraicIntersection_eq_zero {ι : Type*} [Fintype ι] {g : ι → Circle → S}
    {k : ι → ℤ} (hf : ∀ x ∉ range c ∪ B, ∀ y ∈ connectedComponentIn (range c ∪ B)ᶜ x, f y = f x)
    (hB : IsClosed B) (hc : ∀ θ, IsBranch (range c) c θ)
    (hmeet : ∀ s, c s ∈ B → ∃ i t, g i t = c s)
    (hinj : ∀ i j t t', g i t = g j t' → g i t ∈ range c → i = j ∧ t = t')
    (hfin : ∀ i, {p : Circle × Circle | c p.1 = g i p.2}.Finite)
    (hb : ∀ i φ, g i (Circle.exp φ) ∈ range c → IsBranch B (g i) φ ∧
      ∀ᶠ t in 𝓝 φ, g i (Circle.exp t) ∉ range c → HasJump f (g i) t (k i))
    (hcross : ∀ i s t, c s = g i t → crossingSign c (g i) s t ≠ 0) :
    ∑ i, k i * algebraicIntersection c (g i) = 0 := by
  classical
  choose ang hang hexp using exists_angle
  set C : Finset (Σ _ : ι, Circle × Circle) := Finset.univ.sigma fun i => (hfin i).toFinset
  have hC : ∀ {x : Σ _ : ι, Circle × Circle}, x ∈ C ↔ c x.2.1 = g x.1 x.2.2 := fun {x} => by
    simp [C]
  set T : Finset ℝ := insert 0 (C.image fun x => ang x.2.1)
  have hT : ∀ v ∈ T, v ∈ Ico (0 : ℝ) (2 * π) := by
    simp only [T, Finset.mem_insert, Finset.mem_image]
    rintro v (rfl | ⟨x, -, rfl⟩)
    exacts [⟨le_rfl, Real.two_pi_pos⟩, hang _]
  set w : (Σ _ : ι, Circle × Circle) → ℤ := fun x => k x.1 * crossingSign c (g x.1) x.2.1 x.2.2
  -- off the crossings
  have hfree : ∀ θ, (∀ x ∈ C, Circle.exp θ ≠ x.2.1) → c (Circle.exp θ) ∉ B := fun θ hθ hmem => by
    obtain ⟨i, t, ht⟩ := hmeet _ hmem
    exact hθ ⟨i, _, t⟩ (hC.2 ht.symm) rfl
  -- the change at every angle of `T`
  have hstep : ∀ v ∈ T, ∀ᶠ e in 𝓝[>] (0 : ℝ), leftValue f c (v + e) - leftValue f c (v - e) =
      -∑ x ∈ C.filter (fun x => ang x.2.1 = v), w x := by
    intro v hv
    by_cases hx : ∃ x ∈ C, Circle.exp v = x.2.1
    · obtain ⟨⟨i, s, t⟩, hxC, hvs⟩ := hx
      have he : c (Circle.exp v) = g i t := by
        rw [show Circle.exp v = s from hvs]
        exact hC.1 hxC
      have hF : C.filter (fun x => ang x.2.1 = v) = {⟨i, s, t⟩} := by
        ext ⟨j, s', t'⟩
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, ha⟩
          have hs' : s' = s := (hexp s').symm.trans ((congrArg Circle.exp ha).trans hvs)
          subst hs'
          obtain ⟨rfl, rfl⟩ := hinj i j t t' ((hC.1 hxC).symm.trans (hC.1 hj))
            ⟨s', hC.1 hxC⟩
          rfl
        · intro h
          rw [Sigma.mk.injEq] at h
          obtain ⟨rfl, h⟩ := h
          obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ eq_of_heq h
          exact ⟨hxC, angle_unique (hang _) (hT v hv) ((hexp _).trans hvs.symm)⟩
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
      obtain ⟨hbr, hjm⟩ := hb i φ ⟨_, he⟩
      have hne := hcross i _ _ he
      refine (eventually_leftValue_crossing hf (hc v) hbr he (fun h0 => hne ?_) hjm).mono
        fun e h => ?_
      · simp [crossingSign, h0]
      · rw [h, hF, Finset.sum_singleton, show Circle.exp v = s from hvs]
    · push Not at hx
      have hF : C.filter (fun x => ang x.2.1 = v) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun x hxC ha => hx x hxC (by rw [← ha, hexp])
      have h := eventually_leftValue_eq hf hB (hc v) (hfree v hx)
      have hp : Tendsto (fun e : ℝ => v + e) (𝓝[>] 0) (𝓝 v) :=
        ((show Continuous fun e : ℝ => v + e by fun_prop).tendsto' 0 v (by simp)).mono_left
          nhdsWithin_le_nhds
      have hm : Tendsto (fun e : ℝ => v - e) (𝓝[>] 0) (𝓝 v) :=
        ((show Continuous fun e : ℝ => v - e by fun_prop).tendsto' 0 v (by simp)).mono_left
          nhdsWithin_le_nhds
      filter_upwards [hp.eventually h, hm.eventually h] with e h1 h2
      rw [h1, h2, hF, sub_self, Finset.sum_empty, neg_zero]
  obtain ⟨δ, hδ, hsum⟩ :=
    ((eventually_isSeparated hT).and ((T.eventually_all).2 hstep)).exists
  have htot := sum_stepJumps hδ (Finset.mem_insert_self 0 _) (F := leftValue f c)
    fun a a' haa hfr => eq_of_isFree (fun θ hθ => eventually_leftValue_eq hf hB (hc θ)
      (hfree θ fun x hxC hx => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hx.trans (hexp x.2.1).symm)
        exact hθ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxC)) m
          ⟨hm.le, hm.ge⟩)) haa hfr
  rw [show (2 * π - δ) = -δ + 2 * π by ring, leftValue_add_two_pi, sub_self,
    Finset.sum_congr rfl hsum, Finset.sum_neg_distrib, neg_eq_zero,
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun x : Σ _ : ι, Circle × Circle => ang x.2.1) hx))] at htot
  rw [← htot, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraicIntersection, finsum_mem_eq_finite_toFinset_sum _ (hfin i), Finset.mul_sum]

end FloerAnalysis.CurveBalance

end
