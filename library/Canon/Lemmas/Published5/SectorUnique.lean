/-
Holomorphic maps of the disk into a sector are determined by conditions at the boundary.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Maps of the disk into a sector

Let `u` and `v` be holomorphic maps of the disk into the sector of the angle `2 π / 3` about the
positive reals.  If at every boundary point `u` and `v` have one modulus or lie on one line through
`0`, then the square of `(u - v) / (u + v)` is bounded and real at the boundary, so it is constant.

## Main results

* `Published5.eq_zero_of_im_eq_zero`: bounded functions that are real at the boundary.
* `Published5.norm_le_two_mul_re`: a map is in the sector when its boundary values are.
* `Published5.eqOn_of_sector`: the uniqueness.
-/

open Complex Metric Set Filter
open scoped Topology ComplexConjugate

namespace Published5

/-- The maximum principle in the disk with exceptional points: it suffices that the bounded function
`f` is continuous and at most one in modulus at the boundary points where the holomorphic function
`g`, which has no zero inside, does not vanish. -/
theorem norm_le_one_of_exceptional {f g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 1))
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0) (hf : DifferentiableOn ℂ f (ball 0 1)) {C : ℝ}
    (hC : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ C)
    (hc : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0 → ContinuousWithinAt f (closedBall 0 1) z ∧ ‖f z‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ ≤ 1 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hg.continuousOn_ball
  have key : ∀ n : ℕ, ‖f z‖ ^ n * ‖g z‖ ≤ M := fun n => by
    have hd : DiffContOnCl ℂ (fun w => f w ^ n * g w) (ball 0 1) := by
      refine ⟨(hf.pow n).mul hg.differentiableOn, ?_⟩
      rw [closure_ball _ one_ne_zero]
      intro w hw
      have hgw := hg.continuousOn_ball w hw
      by_cases h0 : g w = 0
      · refine (squeeze_zero_norm' (a := fun w => C ^ n * ‖g w‖)
          (eventually_mem_nhdsWithin.mono fun w hw => ?_) ?_).trans (by simp [h0])
        · rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC w hw) n)
            (norm_nonneg _)
        · simpa [ContinuousWithinAt, h0] using hgw.norm.const_mul (C ^ n)
      · refine ContinuousWithinAt.mul (ContinuousWithinAt.pow ?_ n) hgw
        rcases (mem_closedBall_zero_iff.1 hw).eq_or_lt with h1 | h1
        · exact (hc w (mem_sphere_zero_iff_norm.2 h1) h0).1
        · exact (hf.differentiableAt (isOpen_ball.mem_nhds
            (mem_ball_zero_iff.2 h1))).continuousAt.continuousWithinAt
    have h := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := M) (fun w hw => ?_)
      (subset_closure hz)
    · simpa using h
    · rw [frontier_ball _ one_ne_zero] at hw
      have hgM := hM w (sphere_subset_closedBall hw)
      rw [norm_mul, norm_pow]
      by_cases h0 : g w = 0
      · rw [h0, norm_zero, mul_zero]
        exact (norm_nonneg _).trans hgM
      · exact (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (hc w hw h0).2)).trans hgM
  by_contra h
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (not_le.1 h)).atTop_mul_const
    (norm_pos_iff.2 (hg0 z hz))).eventually_gt_atTop M).exists
  exact (key n).not_gt hn

/-- A bounded holomorphic function on the disk that is real at the boundary, off exceptional points,
and zero at a boundary point is zero. -/
theorem eq_zero_of_im_eq_zero {F g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 1))
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0) (hF : DifferentiableOn ℂ F (ball 0 1)) {C : ℝ}
    (hC : ∀ z ∈ closedBall (0 : ℂ) 1, ‖F z‖ ≤ C)
    (hc : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0 → ContinuousWithinAt F (closedBall 0 1) z ∧ (F z).im = 0)
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) (hgp : g p ≠ 0) (hFp : F p = 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : F z = 0 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
  set a : ℝ := (C + 1)⁻¹
  have ha : 0 < a := by positivity
  have haF : ∀ w ∈ closedBall (0 : ℂ) 1, ‖(a : ℂ) * F w‖ ≤ 1 := fun w hw => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left (hC w hw) ha.le).trans
      ((inv_mul_le_one₀ (by positivity)).2 (by linarith))
  have hn : ∀ (s : ℝ) (w : ℂ), ‖exp (s * I * (a * F w))‖ = Real.exp (-(s * (a * (F w).im))) :=
    fun s w => by
      rw [norm_exp]
      congr 1
      simp [mul_assoc]
  have key : ∀ s : ℝ, |s| ≤ 1 → ∀ w ∈ ball (0 : ℂ) 1, ‖exp (s * I * (a * F w))‖ ≤ 1 :=
    fun s hs w hw => by
      refine norm_le_one_of_exceptional hg hg0 (f := fun w => exp (s * I * (a * F w)))
        ((hF.const_mul _).const_mul _).cexp (C := Real.exp 1) (fun w hw => ?_)
        (fun w hw h0 => ?_) hw
      · refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
        rw [norm_mul, norm_mul, norm_I, mul_one, norm_real]
        exact mul_le_one₀ hs (norm_nonneg _) (haF w hw)
      · refine ⟨(((hc w hw h0).1.const_mul _).const_mul _).cexp, ?_⟩
        rw [hn, (hc w hw h0).2]
        simp
  have h1 : ∀ w ∈ ball (0 : ℂ) 1, ‖exp (I * (a * F w))‖ = 1 := fun w hw => by
    have e1 := key 1 (by simp) w hw
    have e2 := key (-1) (by simp) w hw
    rw [hn, Real.exp_le_one_iff] at e1 e2
    have := hn 1 w
    rw [ofReal_one, one_mul] at this
    rw [this, show (1 : ℝ) * (a * (F w).im) = 0 by linarith, neg_zero, Real.exp_zero]
  have h2 : EqOn (fun w => exp (I * (a * F w))) (fun _ => exp (I * (a * F z))) (ball 0 1) :=
    eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected isOpen_ball
      ((hF.const_mul _).const_mul _).cexp hz fun w hw => by
        change ‖exp (I * (a * F w))‖ ≤ ‖exp (I * (a * F z))‖
        rw [h1 w hw, h1 z hz]
  have h3 : exp (I * (a * F z)) = 1 := by
    have hp' : p ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall hp
    have hne := mem_closure_iff_nhdsWithin_neBot.1 hp'
    have e1 := ((((hc p hp hgp).1.mono ball_subset_closedBall).const_mul (a : ℂ)).const_mul I).cexp
    rw [← tendsto_nhds_unique (e1.tendsto.congr' (eventually_mem_nhdsWithin.mono h2))
      tendsto_const_nhds, hFp]
    simp
  obtain ⟨n, hn'⟩ := exp_eq_one_iff.1 h3
  have h4 : (a : ℂ) * F z = n * (2 * Real.pi) :=
    mul_left_cancel₀ I_ne_zero (hn'.trans (by ring))
  have h5 : n = 0 := by
    have h6 := haF z (ball_subset_closedBall hz)
    rw [h4, norm_mul, norm_intCast, norm_mul, norm_ofNat, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le] at h6
    by_contra h0
    have h7 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    nlinarith [Real.two_le_pi]
  rw [h5, Int.cast_zero, zero_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left (ofReal_ne_zero.2 ha.ne')

/-- A holomorphic map of the disk has non-negative real part when this is so at the boundary. -/
theorem re_nonneg_of_sphere {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1))
    (h : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ (f z).re) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    0 ≤ (f z).re := by
  have hd : DiffContOnCl ℂ (fun w => exp (-f w)) (ball 0 1) :=
    ⟨hf.differentiableOn.neg.cexp, hf.continuousOn.neg.cexp⟩
  have h1 := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := 1) (fun w hw => ?_)
    (by rwa [closure_ball _ one_ne_zero] : z ∈ closure (ball (0 : ℂ) 1))
  · rwa [norm_exp, neg_re, Real.exp_le_one_iff, neg_nonpos] at h1
  · rw [frontier_ball _ one_ne_zero] at hw
    rw [norm_exp, neg_re, Real.exp_le_one_iff, neg_nonpos]
    exact h w hw

/-- A holomorphic map of the disk has its values in the sector about the positive reals of the angle
`2 π / 3` when its boundary values are there. -/
theorem norm_le_two_mul_re {u : ℂ → ℂ} (hu : DiffContOnCl ℂ u (ball 0 1))
    (h : ∀ z ∈ sphere (0 : ℂ) 1, ‖u z‖ ≤ 2 * (u z).re) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖u z‖ ≤ 2 * (u z).re := by
  obtain ⟨c, hc, hcu⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * u z = ‖u z‖ := by
    by_cases h0 : u z = 0
    · exact ⟨1, norm_one, by simp [h0]⟩
    · refine ⟨conj (u z) / ‖u z‖, ?_, ?_⟩
      · rw [norm_div, norm_conj, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
      · rw [div_mul_eq_mul_div, conj_mul', sq, mul_div_assoc, div_self, mul_one]
        exact_mod_cast norm_ne_zero_iff.2 h0
  have hre : ∀ w, ((2 - c) * u w).re = 2 * (u w).re - (c * u w).re := fun w => by
    simp [sub_mul]
  have h1 := re_nonneg_of_sphere (f := fun w => (2 - c) * u w)
    ⟨hu.differentiableOn.const_mul _, hu.continuousOn.const_mul _⟩ (fun w hw => ?_) hz
  · rw [hre, hcu, ofReal_re] at h1
    linarith
  · have h2 := re_le_norm (c * u w)
    rw [norm_mul, hc, one_mul] at h2
    rw [hre]
    linarith [h w hw]

/-- **Uniqueness.**  Two holomorphic maps of the disk into the sector are equal when they agree at a
boundary point and, at every boundary point, have one modulus or lie on one line through `0`. -/
theorem eqOn_of_sector {u v : ℂ → ℂ} (hu : DiffContOnCl ℂ u (ball 0 1))
    (hv : DiffContOnCl ℂ v (ball 0 1)) (hv0 : ∀ z ∈ ball (0 : ℂ) 1, v z ≠ 0)
    (hu' : ∀ z ∈ sphere (0 : ℂ) 1, ‖u z‖ ≤ 2 * (u z).re)
    (hv' : ∀ z ∈ sphere (0 : ℂ) 1, ‖v z‖ ≤ 2 * (v z).re)
    (h : ∀ z ∈ sphere (0 : ℂ) 1, ‖u z‖ = ‖v z‖ ∨ (u z * conj (v z)).im = 0) {p : ℂ}
    (hp : p ∈ sphere (0 : ℂ) 1) (hvp : v p ≠ 0) (hup : u p = v p) :
    EqOn u v (closedBall 0 1) := by
  have hs : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ + ‖v z‖ ≤ 2 * ‖u z + v z‖ := fun z hz => by
    have h1 := norm_le_two_mul_re hu hu' hz
    have h2 := norm_le_two_mul_re hv hv' hz
    have h3 := re_le_norm (u z + v z)
    rw [add_re] at h3
    linarith
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, v z ≠ 0 → u z + v z ≠ 0 := fun z hz h0 h1 => by
    have := hs z hz
    rw [h1, norm_zero, mul_zero] at this
    linarith [norm_nonneg (u z), norm_pos_iff.2 h0]
  have hcu := hu.continuousOn_ball
  have hcv := hv.continuousOn_ball
  have key : ∀ z ∈ ball (0 : ℂ) 1, ((u z - v z) / (u z + v z)) ^ 2 = 0 := fun z hz => by
    refine eq_zero_of_im_eq_zero hv hv0 (F := fun z => ((u z - v z) / (u z + v z)) ^ 2) (C := 2 ^ 2)
      (((hu.differentiableOn.sub hv.differentiableOn).div (hu.differentiableOn.add
        hv.differentiableOn) fun z hz => hne z (ball_subset_closedBall hz) (hv0 z hz)).pow 2)
      (fun z hz => ?_) (fun z hz h0 => ⟨?_, ?_⟩) hp hvp (by simp [hup]) hz
    · rw [norm_pow, norm_div]
      refine pow_le_pow_left₀ (by positivity) (div_le_of_le_mul₀ (norm_nonneg _) two_pos.le ?_) 2
      exact (norm_sub_le _ _).trans (hs z hz)
    · have hz' := sphere_subset_closedBall hz
      exact (((hcu z hz').sub (hcv z hz')).div ((hcu z hz').add (hcv z hz')) (hne z hz' h0)).pow 2
    · have e1 : ((u z - v z) / (u z + v z)).re =
          (‖u z‖ ^ 2 - ‖v z‖ ^ 2) / normSq (u z + v z) := by
        rw [div_re, ← add_div, Complex.sq_norm, Complex.sq_norm, normSq_apply (u z),
          normSq_apply (v z)]
        simp only [sub_re, add_re, sub_im, add_im]
        ring
      have e2 : ((u z - v z) / (u z + v z)).im =
          2 * (u z * conj (v z)).im / normSq (u z + v z) := by
        rw [div_im, ← sub_div]
        simp only [sub_re, add_re, sub_im, add_im, mul_im, conj_re, conj_im]
        ring
      rw [sq, mul_im, e1, e2]
      rcases h z hz with h | h <;> simp [h]
  have h2 : EqOn u v (ball 0 1) := fun z hz => by
    have := (div_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 (key z hz))).resolve_right
      (hne z (ball_subset_closedBall hz) (hv0 z hz))
    exact sub_eq_zero.1 this
  exact h2.of_subset_closure hcu hcv ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])

end Published5
