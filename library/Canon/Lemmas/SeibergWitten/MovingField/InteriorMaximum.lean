/-
Maximum principles inside a ball of the space of pairs of complex numbers.
-/
import Canon.Lemmas.SeibergWitten.MovingField.FlatLaplacian
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Maximum principles inside a ball

A ball of `ℂ × ℂ` is a product of two discs. A function whose Laplacian is large where the function
is positive is small at the centre of the ball: up to an exponentially small part of its bound if
`Δ g ≥ l g`, and without any bound at all if `Δ g ≥ l g²`. We compare it at a maximum with barriers
that depend on the distances to the boundaries of the discs.

## Main results

* `SeibergWitten.MovingField.le_of_le_flatLaplacian`: the maximum principle inside a ball.
* `SeibergWitten.MovingField.le_of_sq_le_flatLaplacian`: a bound without boundary values.
* `SeibergWitten.MovingField.add_le_of_density`: a bound for densities with a formula of Bochner.
-/

open Complex Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.MovingField

variable {U : Set (ℂ × ℂ)} {f g : ℂ × ℂ → ℝ} {p : ℂ × ℂ} {s : ℝ}

/-- The factors of four-dimensional space. -/
private def factor : Fin 2 → ℂ × ℂ →L[ℝ] ℂ := ![.fst ℝ ℂ ℂ, .snd ℝ ℂ ℂ]

/-- The room beside a point in the discs of radius `s`. -/
private def room (s : ℝ) (p : ℂ × ℂ) (i : Fin 2) (q : ℂ × ℂ) : ℝ := s ^ 2 - ‖factor i (q - p)‖ ^ 2

private theorem contDiff_room (i : Fin 2) : ContDiff ℝ 2 (room s p i) :=
  contDiff_const.sub (((factor i).contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ)

private theorem fderiv_room (i : Fin 2) (q v : ℂ × ℂ) :
    fderiv ℝ (room s p i) q v = -2 * inner ℝ (factor i (q - p)) (factor i v) := by
  have h := ((factor i).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const p)).norm_sq.const_sub
    (s ^ 2)
  refine (congrArg (fun l => l v) h.fderiv).trans ?_
  simp
  ring

private theorem flatLaplacian_room (i : Fin 2) (q : ℂ × ℂ) : flatLaplacian (room s p i) q = -4 := by
  have h (v : ℂ × ℂ) : fderiv ℝ (fderiv ℝ (room s p i)) q v v = -2 * ‖factor i v‖ ^ 2 := by
    have h1 : HasFDerivAt (fun x => -2 * inner ℝ (factor i (x - p)) (factor i v)) _ q :=
      (((factor i).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const p)).inner ℝ
        (hasFDerivAt_const (factor i v) q)).const_mul (-2)
    rw [← fderiv_fderiv_apply (contDiff_room i).contDiffAt]
    simp only [fderiv_room, h1.fderiv]
    simp
  simp only [flatLaplacian, h]
  fin_cases i <;> simp [Fin.sum_univ_four, axis, factor] <;> norm_num

private theorem sum_fderiv_room_sq (i : Fin 2) (q : ℂ × ℂ) :
    ∑ j, fderiv ℝ (room s p i) q (axis j) ^ 2 = 4 * (s ^ 2 - room s p i q) := by
  simp only [fderiv_room]
  fin_cases i <;> simp [Fin.sum_univ_four, axis, factor, room, Complex.inner, Complex.sq_norm,
    Complex.normSq_apply] <;> ring

private theorem sum_fderiv_room_mul (q : ℂ × ℂ) :
    ∑ j, fderiv ℝ (room s p 0) q (axis j) * fderiv ℝ (room s p 1) q (axis j) = 0 := by
  simp only [fderiv_room]
  simp [Fin.sum_univ_four, axis, factor]

private theorem room_le (i : Fin 2) (q : ℂ × ℂ) : room s p i q ≤ s ^ 2 :=
  sub_le_self _ (sq_nonneg _)

private theorem room_self (i : Fin 2) : room s p i p = s ^ 2 := by simp [room]

private theorem mem_closedBall_iff_room (hs : 0 < s) {q : ℂ × ℂ} :
    q ∈ closedBall p s ↔ ∀ i, 0 ≤ room s p i q := by
  simp [room, factor, Fin.forall_fin_two, mem_closedBall, dist_eq_norm, Prod.norm_def,
    sq_le_sq₀ (norm_nonneg _) hs.le]

private theorem mem_ball_iff_room (hs : 0 < s) {q : ℂ × ℂ} :
    q ∈ ball p s ↔ ∀ i, 0 < room s p i q := by
  simp [room, factor, Fin.forall_fin_two, mem_ball, dist_eq_norm, Prod.norm_def,
    sq_lt_sq₀ (norm_nonneg _) hs.le]

/-- A function that is small on the boundary of a ball has a maximum inside. -/
private theorem exists_isLocalMax (hs : 0 < s) (hf : ContinuousOn f (closedBall p s)) {c : ℝ}
    (h : ∀ q ∈ closedBall p s, ∀ i, room s p i q ≤ 0 → f q ≤ c) (hp : c < f p) :
    ∃ q ∈ ball p s, f p ≤ f q ∧ IsLocalMax f q := by
  obtain ⟨q, hq, hq'⟩ := (isCompact_closedBall p s).exists_isMaxOn
    ⟨p, mem_closedBall_self hs.le⟩ hf
  have h1 := hq' (mem_closedBall_self hs.le)
  have h2 : q ∈ ball p s := (mem_ball_iff_room hs).2 fun i => by
    by_contra! h3
    exact (hp.trans_le h1).not_ge (h q hq i h3)
  exact ⟨q, h2, h1, hq'.isLocalMax (Filter.mem_of_superset (isOpen_ball.mem_nhds h2)
    ball_subset_closedBall)⟩

/-- **The maximum principle inside a ball**. -/
theorem le_of_le_flatLaplacian (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {s l N B : ℝ} (hs : 0 < s)
    (hp : closedBall p s ⊆ U) (hl : 0 < l) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hgB : ∀ q ∈ closedBall p s, g q ≤ B)
    (h : ∀ q ∈ closedBall p s, 0 < g q → l * g q - N ≤ flatLaplacian g q) :
    g p ≤ N / l + 2 * B * Real.exp (-(√l * s / 4)) := by
  have hNl : 0 ≤ N / l := by positivity
  obtain h2 | h2 := lt_or_ge (√l * s) 2
  · have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(√l * s / 4))) hB
    nlinarith [hgB p (mem_closedBall_self hs.le)]
  by_contra! hgp
  -- the barrier
  let μ := √l / (4 * s)
  let e (x : ℝ) := Real.exp (-μ * x)
  have hμs : μ * s = √l / 4 := by
    simp only [μ]
    field_simp
  have hμ0 : 0 ≤ μ := by positivity
  have hμ : 4 * μ + 4 * μ ^ 2 * s ^ 2 ≤ l := by
    have h3 : μ ^ 2 * s ^ 2 = l / 16 := by
      rw [← mul_pow, hμs, div_pow, Real.sq_sqrt hl.le]
      norm_num
    have h4 : 4 * μ ≤ l / 2 := by
      refine le_of_mul_le_mul_right (a := s) ?_ hs
      nlinarith [Real.mul_self_sqrt hl.le, Real.sqrt_nonneg l]
    linarith
  have he : ContDiff ℝ 2 e := by fun_prop
  have h3 (x : ℝ) : HasDerivAt e (-μ * e x) x := by
    simpa [e, mul_comm] using ((hasDerivAt_id x).const_mul (-μ)).exp
  have h4 (i) : ContDiff ℝ 2 fun q => e (room s p i q) := he.comp (contDiff_room i)
  have h5 (i) {q} (hq : q ∈ ball p s) :
      flatLaplacian (fun q => e (room s p i q)) q ≤ l * e (room s p i q) := by
    rw [flatLaplacian_comp he.contDiffAt (contDiff_room i).contDiffAt, flatLaplacian_room,
      sum_fderiv_room_sq, funext fun x => (h3 x).deriv, ((h3 _).const_mul (-μ)).deriv]
    have h6 : 0 ≤ e (room s p i q) := Real.exp_nonneg _
    nlinarith [mul_nonneg h6 (mul_nonneg (sq_nonneg μ) ((mem_ball_iff_room hs).1 hq i).le),
      mul_nonneg h6 (sub_nonneg.2 hμ)]
  have h6 : ContDiff ℝ 2 fun q => e (room s p 0 q) + e (room s p 1 q) := (h4 0).add (h4 1)
  have hf : ContDiffOn ℝ 2 (fun q => g q + -B * (e (room s p 0 q) + e (room s p 1 q))) U :=
    hg.add (contDiffOn_const.mul h6.contDiffOn)
  have h7 : N / l < g p + -B * (e (room s p 0 p) + e (room s p 1 p)) := by
    have h8 : -μ * s ^ 2 = -(√l * s / 4) := by linear_combination -s * hμs
    simp only [room_self, e, h8]
    linarith
  obtain ⟨q, hq, hpq, hq'⟩ := exists_isLocalMax hs (hf.continuousOn.mono hp) (fun q hq i hi => by
    have h8 (j) : 0 ≤ e (room s p j q) := Real.exp_nonneg _
    have h9 : 1 ≤ e (room s p i q) := Real.one_le_exp (by nlinarith)
    have h10 : 1 ≤ e (room s p 0 q) + e (room s p 1 q) := by
      fin_cases i
      exacts [h9.trans (le_add_of_nonneg_right (h8 1)), h9.trans (le_add_of_nonneg_left (h8 0))]
    nlinarith [hgB q hq]) h7
  have hqU := hU.mem_nhds (hp (ball_subset_closedBall hq))
  have h8 := flatLaplacian_nonpos_of_isLocalMax (hf.contDiffAt hqU) hq'
  rw [flatLaplacian_add (hg.contDiffAt hqU) (contDiff_const.mul h6).contDiffAt,
    flatLaplacian_const_mul h6.contDiffAt,
    flatLaplacian_add (h4 0).contDiffAt (h4 1).contDiffAt] at h8
  have h9 := h7.trans_le hpq
  have h10 : 0 ≤ B * (e (room s p 0 q) + e (room s p 1 q)) := by positivity
  nlinarith [h q (ball_subset_closedBall hq) (by linarith), (div_lt_iff₀ hl).1 h9, h5 0 hq, h5 1 hq]

/-- **A bound without boundary values** (Keller and Osserman). -/
theorem le_of_sq_le_flatLaplacian (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {s l : ℝ} (hs : 0 < s)
    (hp : closedBall p s ⊆ U) (hl : 0 < l)
    (h : ∀ q ∈ closedBall p s, 0 < g q → l * g q ^ 2 ≤ flatLaplacian g q) :
    g p ≤ 64 / (l * s ^ 2) := by
  by_contra! hgp
  obtain ⟨M, hM⟩ := (isCompact_closedBall p s).exists_bound_of_continuousOn
    (hg.continuousOn.mono hp)
  -- a smaller ball
  obtain ⟨δ, hδM, hδs, hδ⟩ : ∃ δ : ℝ, l * M * δ ^ 2 < 32 * s ^ 2 ∧ δ < s ^ 2 ∧ 0 < δ := by
    have h1 : ContinuousAt (fun δ : ℝ => l * M * δ ^ 2) 0 := by fun_prop
    have h2 := (h1.eventually_lt continuousAt_const (show l * M * 0 ^ 2 < 32 * s ^ 2 by
      simp [hs])).and (eventually_lt_nhds (pow_pos hs 2))
    obtain ⟨δ, h3, h4⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
    exact ⟨δ, h3.1, h3.2, h4⟩
  have hs' : 0 < √(s ^ 2 - δ) := Real.sqrt_pos.2 (sub_pos.2 hδs)
  have hr (i q) : room s p i q = room √(s ^ 2 - δ) p i q + δ := by
    simp only [room, Real.sq_sqrt (sub_nonneg.2 hδs.le)]
    ring
  have hss : closedBall p √(s ^ 2 - δ) ⊆ closedBall p s :=
    closedBall_subset_closedBall (Real.sqrt_le_iff.2 ⟨hs.le, by linarith⟩)
  have hr' (i) {q} (hq : q ∈ closedBall p √(s ^ 2 - δ)) : 0 < room s p i q := by
    rw [hr]
    exact add_pos_of_nonneg_of_pos ((mem_closedBall_iff_room hs').1 hq i) hδ
  -- the barrier
  let C := 32 * s ^ 2 / l
  let e (x : ℝ) := C * x ^ (-2 : ℤ)
  have hC : l * C = 32 * s ^ 2 := mul_div_cancel₀ _ hl.ne'
  have hC0 : 0 < C := by positivity
  have h3 : deriv e = fun x => C * (-2 * x ^ (-3 : ℤ)) := funext fun x =>
    (deriv_const_mul_field C).trans (by rw [deriv_zpow]; norm_num)
  have h4 : deriv (fun x : ℝ => C * (-2 * x ^ (-3 : ℤ))) = fun x => C * (6 * x ^ (-4 : ℤ)) :=
    funext fun x => (deriv_const_mul_field C).trans (congrArg (C * ·) (by
      rw [deriv_const_mul_field, deriv_zpow]
      norm_num [← mul_assoc]))
  have he {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 e x :=
    contDiffAt_const.mul (((contDiffAt_id.pow 2).inv (pow_ne_zero 2 hx.ne')).congr_of_eventuallyEq
      (.of_forall fun x => zpow_neg x 2))
  have h5 (i) {q} (hq : q ∈ closedBall p √(s ^ 2 - δ)) :
      ContDiffAt ℝ 2 (fun q => e (room s p i q)) q :=
    (he (hr' i hq)).comp q (contDiff_room i).contDiffAt
  have h6 (i) {q} (hq : q ∈ closedBall p √(s ^ 2 - δ)) :
      flatLaplacian (fun q => e (room s p i q)) q ≤ l * e (room s p i q) ^ 2 := by
    rw [flatLaplacian_comp (he (hr' i hq)) (contDiff_room i).contDiffAt, flatLaplacian_room,
      sum_fderiv_room_sq, h3, h4]
    have h7 := hr' i hq
    have h8 : room s p i q ^ (-3 : ℤ) = room s p i q ^ (-4 : ℤ) * room s p i q := by
      rw [← zpow_add_one₀ h7.ne']
      norm_num
    have h9 : (room s p i q ^ (-2 : ℤ)) ^ 2 = room s p i q ^ (-4 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]
      norm_num
    have h10 : 0 < C * room s p i q ^ (-4 : ℤ) := mul_pos hC0 (zpow_pos h7 _)
    simp only [e, mul_pow, h8, h9]
    nlinarith
  have h7 (q) (hq : q ∈ closedBall p √(s ^ 2 - δ)) :=
    (h5 0 hq).add (h5 1 hq)
  have h8 (q) (hq : q ∈ closedBall p √(s ^ 2 - δ)) :
      ContDiffAt ℝ 2 (fun q => g q + -1 * (e (room s p 0 q) + e (room s p 1 q))) q :=
    (hg.contDiffAt (hU.mem_nhds (hp (hss hq)))).add (contDiffAt_const.mul (h7 q hq))
  have h9 : 0 < g p + -1 * (e (room s p 0 p) + e (room s p 1 p)) := by
    have h10 : e (s ^ 2) = 32 / (l * s ^ 2) := by
      simp only [e, C]
      field_simp
    rw [room_self, room_self, h10]
    have h11 : 64 / (l * s ^ 2) = 32 / (l * s ^ 2) + 32 / (l * s ^ 2) := by ring
    linarith
  obtain ⟨q, hq, hpq, hq'⟩ := exists_isLocalMax hs'
    (fun q hq => (h8 q hq).continuousAt.continuousWithinAt) (fun q hq i hi => by
      have h10 (j) : 0 < e (room s p j q) := mul_pos hC0 (zpow_pos (hr' j hq) _)
      have h11 : M ≤ e (room s p i q) := by
        have h12 := hr' i hq
        have h13 : room s p i q ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ h12.le (by linarith [hr i q]) 2
        have h14 : 0 ≤ M := (norm_nonneg _).trans (hM q (hss hq))
        change M ≤ C * room s p i q ^ (-2 : ℤ)
        rw [zpow_neg, ← div_eq_mul_inv]
        refine (le_div_iff₀ (zpow_pos h12 2)).2 (le_of_mul_le_mul_left ?_ hl)
        rw [hC, zpow_ofNat]
        nlinarith [mul_le_mul_of_nonneg_left h13 (mul_nonneg hl.le h14)]
      have h12 : e (room s p i q) ≤ e (room s p 0 q) + e (room s p 1 q) := by
        fin_cases i
        exacts [le_add_of_nonneg_right (h10 1).le, le_add_of_nonneg_left (h10 0).le]
      linarith [(le_abs_self _).trans (hM q (hss hq))]) h9
  have hqs := ball_subset_closedBall hq
  have h10 := flatLaplacian_nonpos_of_isLocalMax (h8 q hqs) hq'
  rw [flatLaplacian_add (hg.contDiffAt (hU.mem_nhds (hp (hss hqs))))
    (contDiffAt_const.mul (h7 q hqs)), flatLaplacian_const_mul (h7 q hqs),
    flatLaplacian_add (h5 0 hqs) (h5 1 hqs)] at h10
  have h11 := h9.trans_le hpq
  have h12 (i) : 0 < e (room s p i q) := mul_pos hC0 (zpow_pos (hr' i hqs) _)
  have h13 := h q (hss hqs) (by linarith [h12 0, h12 1])
  have h14 : g q ^ 2 ≤ e (room s p 0 q) ^ 2 + e (room s p 1 q) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hl
    linarith [h6 0 hqs, h6 1 hqs]
  nlinarith [h12 0, h12 1, mul_pos (h12 0) (h12 1)]

/-- **A bound for a density** `u` that satisfies a formula of Bochner. -/
theorem add_le_of_density (hU : IsOpen U) {u H : ℂ × ℂ → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hf : ContDiffOn ℝ 2 f U) {s a b c k l : ℝ} (hs : 0 < s) (hp : closedBall p s ⊆ U) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k) (hl : 0 < l)
    (h0 : ∀ q ∈ closedBall p s, 0 ≤ u q ∧ 0 ≤ H q ∧ f q ≤ 0)
    (h1 : ∀ q ∈ closedBall p s, ∑ i, fderiv ℝ u q (axis i) ^ 2 ≤ 8 * u q * H q)
    (h2 : ∀ q ∈ closedBall p s, 2 * H q - a * u q - b ≤ flatLaplacian u q)
    (h3 : ∀ q ∈ closedBall p s, k * f q + (a + 144 / s ^ 2 + k + l) * u q - c ≤ flatLaplacian f q) :
    u p + f p ≤ (b + c) / l := by
  by_contra! hp0
  -- the cut-off
  let r (i : Fin 2) (q : ℂ × ℂ) := room s p i q ^ 2
  have hr (i) : ContDiff ℝ 2 (r i) := (contDiff_room i).pow 2
  have hr' (i q v) : fderiv ℝ (r i) q v = 2 * room s p i q * fderiv ℝ (room s p i) q v := by
    have h4 := ((contDiff_room (p := p) (s := s) i).differentiable two_ne_zero q).hasFDerivAt.pow 2
    refine (congrArg (fun l => l v) h4.fderiv).trans ?_
    simp
  have hr'' (i q) : flatLaplacian (r i) q = 8 * s ^ 2 - 16 * room s p i q := by
    have h4 := flatLaplacian_mul (contDiff_room (p := p) (s := s) i).contDiffAt
      (contDiff_room (p := p) (s := s) i).contDiffAt (p := q)
    simp only [← sq, flatLaplacian_room, sum_fderiv_room_sq] at h4
    rw [h4]
    ring
  let χ (q : ℂ × ℂ) := r 0 q * r 1 q
  have hχ : ContDiff ℝ 2 χ := (hr 0).mul (hr 1)
  have hχ' (q) (hq : q ∈ closedBall p s) :
      0 ≤ χ q ∧ χ q ≤ s ^ 8 ∧ -(16 * s ^ 6) ≤ flatLaplacian χ q ∧
        ∑ i, fderiv ℝ χ q (axis i) ^ 2 ≤ 32 * s ^ 6 * χ q := by
    have h4 := (mem_closedBall_iff_room hs).1 hq
    have h5 (i) : 0 ≤ r i q ∧ r i q ≤ s ^ 4 :=
      ⟨sq_nonneg _, (pow_le_pow_left₀ (h4 i) (room_le i q) 2).trans_eq (by ring)⟩
    have h6 := sum_fderiv_room_sq (s := s) (p := p) 0 q
    have h7 := sum_fderiv_room_sq (s := s) (p := p) 1 q
    have h8 := sum_fderiv_room_mul (s := s) (p := p) q
    have h9 (v) : fderiv ℝ χ q v = 2 * room s p 0 q * room s p 1 q *
        (room s p 1 q * fderiv ℝ (room s p 0) q v + room s p 0 q * fderiv ℝ (room s p 1) q v) := by
      have h10 := ((hr 0).differentiable two_ne_zero q).hasFDerivAt.mul
        ((hr 1).differentiable two_ne_zero q).hasFDerivAt
      refine (congrArg (fun l => l v) h10.fderiv).trans ?_
      simp only [add_apply, smul_apply, smul_eq_mul, hr', r]
      ring
    refine ⟨mul_nonneg (h5 0).1 (h5 1).1, ?_, ?_, ?_⟩
    · exact (mul_le_mul (h5 0).2 (h5 1).2 (h5 1).1 (by positivity)).trans_eq (by ring)
    · rw [flatLaplacian_mul (hr 0).contDiffAt (hr 1).contDiffAt, hr'', hr'']
      simp only [hr', Fin.sum_univ_four] at h8 ⊢
      have h10 (i j) : r i q * (8 * s ^ 2 - 16 * room s p j q) ≥ -(8 * s ^ 6) := by
        nlinarith [mul_nonneg (h5 i).1 (sub_nonneg.2 (room_le (s := s) (p := p) j q)),
          mul_le_mul_of_nonneg_right (h5 i).2 (sq_nonneg s)]
      linear_combination h10 0 1 + h10 1 0 - 8 * room s p 0 q * room s p 1 q * h8
    · simp only [h9, Fin.sum_univ_four] at h6 h7 h8 ⊢
      have h10 (i j) : r i q * (s ^ 2 - room s p j q) ≤ s ^ 6 :=
        (mul_le_mul (h5 i).2 (sub_le_self _ (h4 j)) (sub_nonneg.2 (room_le j q))
          (by positivity)).trans_eq (by ring)
      have h11 := mul_le_mul_of_nonneg_left (add_le_add (h10 1 0) (h10 0 1))
        (mul_nonneg (h5 0).1 (h5 1).1)
      simp only [χ, r] at h11 ⊢
      linear_combination 16 * h11 + 4 * room s p 0 q ^ 2 * room s p 1 q ^ 4 * h6 +
        4 * room s p 0 q ^ 4 * room s p 1 q ^ 2 * h7 + 8 * room s p 0 q ^ 3 * room s p 1 q ^ 3 * h8
  have hφ : ContDiffOn ℝ 2 (fun q => χ q * u q + s ^ 8 * f q) U :=
    (hχ.contDiffOn.mul hu).add (contDiffOn_const.mul hf)
  have hbc : 0 ≤ (b + c) / l := by positivity
  have h4 : χ p * u p + s ^ 8 * f p = s ^ 8 * (u p + f p) := by
    simp only [χ, r, room_self]
    ring
  have hp1 : 0 < χ p * u p + s ^ 8 * f p := h4 ▸ mul_pos (by positivity) (hbc.trans_lt hp0)
  obtain ⟨q, hq, hpq, hq'⟩ := exists_isLocalMax hs (hφ.continuousOn.mono hp) (fun q hq i hi => by
    have h6 : room s p i q = 0 := le_antisymm hi ((mem_closedBall_iff_room hs).1 hq i)
    have h7 : χ q = 0 := by fin_cases i <;> simp_all [χ, r]
    rw [h7, zero_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h0 q hq).2.2) hp1
  have hqs := ball_subset_closedBall hq
  have hqU := hU.mem_nhds (hp hqs)
  have h5 := flatLaplacian_nonpos_of_isLocalMax (hφ.contDiffAt hqU) hq'
  rw [flatLaplacian_add (hχ.contDiffAt.mul (hu.contDiffAt hqU))
    (contDiffAt_const.mul (hf.contDiffAt hqU)), flatLaplacian_const_mul (hf.contDiffAt hqU),
    flatLaplacian_mul hχ.contDiffAt (hu.contDiffAt hqU)] at h5
  obtain ⟨h6, h7, h8, h9⟩ := hχ' q hqs
  obtain ⟨hu0, hH, hf0⟩ := h0 q hqs
  have h10 : -(2 * χ q * H q + 128 * u q * s ^ 6) ≤
      2 * ∑ i, fderiv ℝ χ q (axis i) * fderiv ℝ u q (axis i) := by
    have h11 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => fderiv ℝ χ q (axis i))
      fun i => fderiv ℝ u q (axis i)
    have h12 : 0 ≤ χ q * H q := mul_nonneg h6 hH
    have h13 : 0 ≤ u q * s ^ 6 := by positivity
    refine (abs_le.1 (abs_le_of_sq_le_sq (b := 2 * χ q * H q + 128 * u q * s ^ 6) ?_ ?_)).1
    · have h14 := h11.trans (mul_le_mul h9 (h1 q hqs) (by positivity) (by positivity))
      nlinarith [sq_nonneg (2 * χ q * H q - 128 * u q * s ^ 6)]
    · linarith
  have hs8 : 0 < s ^ 8 := by positivity
  have h11 := mul_le_mul_of_nonneg_left (h2 q hqs) h6
  have h12 := mul_le_mul_of_nonneg_right h8 hu0
  have h13 := mul_le_mul_of_nonneg_right h7 (add_nonneg (mul_nonneg ha hu0) hb)
  have h14 := mul_le_mul_of_nonneg_left (h3 q hqs) hs8.le
  have h15 : s ^ 8 * (144 / s ^ 2) = 144 * s ^ 6 := by field_simp
  have h16 := mul_le_mul_of_nonneg_right h7 hu0
  have h17 : 0 < u q + f q := pos_of_mul_pos_right (by linarith) hs8.le
  have h18 : k * (u q + f q) + l * u q - (b + c) ≤ 0 := by
    refine nonpos_of_mul_nonpos_right ?_ hs8
    linear_combination h5 + h10 + h11 + h12 + h13 + h14 - u q * h15
  have h19 : u p + f p ≤ u q := by
    refine le_of_mul_le_mul_left ?_ hs8
    linarith [mul_nonpos_of_nonneg_of_nonpos hs8.le hf0]
  have h20 := (div_lt_iff₀ hl).1 (hp0.trans_le h19)
  linarith [mul_nonneg hk h17.le]

end SeibergWitten.MovingField
