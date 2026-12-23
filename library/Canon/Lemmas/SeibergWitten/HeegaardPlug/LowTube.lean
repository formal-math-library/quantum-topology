/-
The tube about the short orbit of a plug, far down.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.HalfStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EmptyTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitOrders
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# The tube about the short orbit, far down

If the limit of the zeros of a sequence of solutions tends to crossings far down, then far down it
has no points near the short orbit, except those of the orbit: in suitable coordinates the others
form a curve over a half strip, which has no points over the edges, and which the polynomials of the
limit keep from growing fast.

## Main results

* `SeibergWitten.HeegaardPlug.exists_norm_pow_le`: the small roots of a family of polynomials.
* `SeibergWitten.HeegaardPlug.PlugField.exists_mem_source_pageMap_eq`: the points of the open pages.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.exists_forall_short_eq_zero`: far down the tube is
  empty.
-/

open Asymptotics Complex Filter FloerAnalysis Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- If the coefficients of the polynomials `f X` are differentiable at zero and `f 0` is not zero,
their small roots are not small compared with a root of `X`. -/
theorem exists_norm_pow_le {f : ℂ → Polynomial ℂ} {k : ℕ}
    (hf : ∀ j, DifferentiableAt ℂ (fun X => (f X).coeff j) 0)
    (hk : ∀ᶠ X in 𝓝 0, (f X).natDegree ≤ k) (h0 : f 0 ≠ 0) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ x : ℂ × ℂ in 𝓝 0, (f x.1).eval x.2 = 0 →
      ‖x.2‖ ^ m ≤ C * ‖x.1‖ := by
  obtain ⟨q, hq, hq0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (f 0) h0 0
  set m := (f 0).rootMultiplicity 0
  have hfst : Tendsto (fun x : ℂ × ℂ => x.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have hsnd : Tendsto (fun x : ℂ × ℂ => x.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
  have h1 : (fun x : ℂ × ℂ => (f x.1).eval x.2 - (f 0).eval x.2) =O[𝓝 0] fun x => x.1 := by
    have h2 : (fun x : ℂ × ℂ => ∑ j ∈ Finset.range (k + 1),
        ((f x.1).coeff j - (f 0).coeff j) * x.2 ^ j) =O[𝓝 0] fun x => x.1 := by
      refine IsBigO.fun_sum fun j _ => ?_
      have h3 := (hf j).isBigO_sub.comp_tendsto hfst
      have h4 : (fun x : ℂ × ℂ => x.2 ^ j) =O[𝓝 0] fun _ => (1 : ℂ) :=
        ((hsnd.pow j).isBigO_one ℂ)
      simpa using h3.mul h4
    refine h2.congr' ?_ .rfl
    filter_upwards [hfst.eventually hk] with x hx
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hx),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hk.self_of_nhds),
      ← Finset.sum_sub_distrib]
    simp [sub_mul]
  have h2 : (fun y : ℂ => y ^ m) =O[𝓝 0] fun y => (f 0).eval y := by
    have h3 : q.eval 0 ≠ 0 := fun h4 => hq0 (Polynomial.dvd_iff_isRoot.2 h4)
    have h4 : (fun y : ℂ => (q.eval y)⁻¹) =O[𝓝 0] fun _ => (1 : ℂ) :=
      (q.continuous.continuousAt.inv₀ h3).isBigO_one ℂ
    refine (h4.mul (isBigO_refl (fun y => (f 0).eval y) _)).congr' ?_
      (.of_forall fun y => one_mul _)
    filter_upwards [q.continuous.continuousAt.eventually_ne h3] with y hy
    rw [hq, Polynomial.eval_mul]
    field_simp
    simp
  obtain ⟨C, hC, h3⟩ := (h2.comp_tendsto hsnd).exists_pos
  obtain ⟨C', hC', h4⟩ := h1.exists_pos
  refine ⟨m, C * C', by positivity, ?_⟩
  filter_upwards [h3.bound, h4.bound] with x h5 h6 h7
  rw [h7, zero_sub, norm_neg] at h6
  rw [mul_assoc]
  simpa using h5.trans (mul_le_mul_of_nonneg_left h6 hC.le)

/-- The norm of the exponential of a complex time. -/
theorem norm_exp_mul_div (T : ℝ) (z : ℂ) :
    ‖exp (2 * π * z / T)‖ = Real.exp (2 * π * z.re / T) := by
  have h : (2 * π * z / T : ℂ) = (2 * π / T : ℝ) * z := by
    push_cast
    ring
  rw [norm_exp, h, re_ofReal_mul, div_mul_eq_mul_div]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

namespace PlugField

variable {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)

/-- The coordinates near the short orbit are periodic, up to a rotation. -/
theorem tubeMap_add_int {w : ℂ} (hw : ‖w‖ < F.short.radius) (Z : ℂ) (n : ℤ) :
    F.tubeMap (I * (Z + n * I), w) =
      F.tubeMap (I * Z, exp (n * F.short.rotation 0 * I) * w) := by
  have h1 := norm_exp_rotation n (F.short.rotation 0) w
  push_cast at h1
  rw [tubeMap_eq, tubeMap_eq]
  refine Prod.ext (by simp) ((F.short.eq_iff _ _ ?_ ?_).2 ⟨?_, -n, ?_⟩)
  · exact (norm_exp_rotation _ _ _).trans_lt hw
  · exact (norm_exp_rotation _ _ _).trans_lt (h1.trans_lt hw)
  · change exp _ * w = exp _ * (exp _ * w)
    rw [← mul_assoc, ← exp_add]
    congr 2
    simp
    ring
  · simp [F.short_period]

/-- The points of the open pages at the times between `1` and `2`. -/
theorem exists_mem_source_pageMap_eq (hT : 6 < T) {σ : ℂ} (hσ : σ.im ∈ Ioo 1 2) {y : ℝ × M}
    (h : exp (2 * π * y.1 / T) * F.winding y.2 = exp (2 * π * σ / T)) :
    ∃ p, (p, σ.im) ∈ F.page.source ∧ F.pageMap (2 + I * σ, p) = y := by
  have h1 : F.winding y.2 = exp (2 * π / T * ((σ.re - y.1 : ℝ) + σ.im * I)) := by
    rw [← mul_right_inj' (exp_ne_zero (2 * π * y.1 / T)), h, ← exp_add]
    congr 1
    nth_rw 1 [← re_add_im σ]
    push_cast
    ring
  have h2 := F.mem_page y.2 _ (by simpa using hσ) h1
  obtain ⟨⟨p, t⟩, hp, hy⟩ : ∃ q ∈ F.page.source, F.page q = y.2 :=
    ⟨_, F.page.map_target h2, F.page.right_inv h2⟩
  have h3 := F.winding_page _ hp
  rw [hy, h1] at h3
  have h4 : t ∈ Ioo (3 / 4 : ℝ) (9 / 4) := (F.page_source ▸ hp).2.1
  obtain rfl : σ.im = t := eq_of_exp_eq (by linarith)
    (abs_lt.2 ⟨by linarith [h4.2, hσ.1], by linarith [h4.1, hσ.2]⟩) h3
  have h5 : σ.re - y.1 = F.height p := by
    have h6 := congrArg norm h3
    rw [norm_exp_time, norm_exp_time, Real.exp_eq_exp] at h6
    exact mul_left_cancel₀ (by positivity) h6
  refine ⟨p, hp, Prod.ext ?_ ?_⟩
  · simp [pageMap, discMap, ← h5]
  · simpa [pageMap, discMap] using hy

end PlugField

variable {B E : ℂ → ℂ → ℕ∞} {k : ℕ} {δ : ℝ} {η : ℂ → ℂ} {k₀ : ℂ} {f : ℂ → Polynomial ℂ}

/-- On the pages far down, the points near the short orbit do not lie high. -/
theorem HasPolynomials.exists_re_le {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} (hf : HasPolynomials F B E k δ η k₀ f) (hT : 0 < T) :
    ∃ C r : ℝ, r ≤ 0 ∧ ∀ Z w σ : ℂ, ‖w‖ < F.short.radius / 2 → E (I * Z) w ≠ 0 →
      exp (2 * π * Z / T) * w / k₀ = exp (2 * π * σ / T) → σ.re ≤ r → Z.re ≤ C * (1 - σ.re) := by
  obtain ⟨m, C, hC, h1⟩ := exists_norm_pow_le (f := f) (k := k)
    (fun j => (hf.analyticOnNhd_coeff j 0 (mem_ball_self one_pos)).differentiableAt)
    (eventually_of_mem (ball_mem_nhds 0 one_pos) fun X hX => (hf.monic X hX).2.le)
    (hf.monic 0 (mem_ball_self one_pos)).1.ne_zero
  obtain ⟨r, hr, h2⟩ := eventually_nhds_iff_ball.1 h1
  have hmem (X Y : ℂ) (hX : ‖X‖ < r) (hY : ‖Y‖ < r) : (X, Y) ∈ ball (0 : ℂ × ℂ) r := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt hX hY
  set z : ℝ := max 0 (-Real.log r / (2 * π)) with hz
  refine ⟨z + (|Real.log C| + m / T), min 0 (T * (Real.log r - 1) / (2 * π)), min_le_left _ _,
    fun Z w σ hw hE h3 hσ => ?_⟩
  have hσ0 : σ.re ≤ 0 := hσ.trans (min_le_left _ _)
  have h4 : 0 ≤ (|Real.log C| + m / T) := by positivity
  have h5 : 0 ≤ z := le_max_left _ _
  rcases le_or_gt Z.re z with hZ | hZ
  · nlinarith
  have hZ0 : 0 < Z.re := h5.trans_lt hZ
  have hX : ‖exp (-(2 * π * Z))‖ = Real.exp (-(2 * π * Z.re)) := by
    rw [norm_exp, neg_re, ← ofReal_ofNat, ← ofReal_mul, re_ofReal_mul]
  have hXr : Real.exp (-(2 * π * Z.re)) < r := by
    rw [← Real.lt_log_iff_exp_lt hr]
    have h6 := (le_max_right 0 (-Real.log r / (2 * π))).trans_lt hZ
    rw [div_lt_iff₀ Real.two_pi_pos] at h6
    linarith
  have hYr : Real.exp (2 * π * σ.re / T) < r := by
    rw [← Real.lt_log_iff_exp_lt hr, div_lt_iff₀ hT]
    have h6 := hσ.trans (min_le_right _ _)
    rw [le_div_iff₀ Real.two_pi_pos] at h6
    linarith
  have h6 : (f (exp (-(2 * π * Z)))).eval (exp (2 * π * σ / T)) = 0 := by
    rw [hf.short_eq Z w hZ0 hw] at hE
    have h7 := apply_eq_zero_of_analyticOrderAt_ne_zero hE
    rwa [h3] at h7
  have h7 := h2 _ (hmem _ _ (hX ▸ hXr) (norm_exp_mul_div T σ ▸ hYr)) h6
  rw [hX, norm_exp_mul_div, ← Real.exp_nat_mul] at h7
  have h8 := Real.log_le_log (Real.exp_pos _) h7
  rw [Real.log_exp, Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h8
  have h9 : 0 ≤ m / T := by positivity
  have h10 : m * (2 * π * σ.re / T) = 2 * π * (m / T * σ.re) := by ring
  have h11 : Z.re ≤ |Real.log C| - m / T * σ.re := by
    refine le_of_mul_le_mul_left ?_ Real.two_pi_pos
    nlinarith [le_abs_self (Real.log C), abs_nonneg (Real.log C), Real.pi_gt_three]
  nlinarith [abs_nonneg (Real.log C), mul_nonneg h5 (neg_nonneg.2 hσ0),
    mul_nonneg (abs_nonneg (Real.log C)) (neg_nonneg.2 hσ0)]

/-- The points of a limit near the short orbit are the zeros of a holomorphic function. -/
theorem PathSequence.TendstoAt.exists_eq_zero_iff {P : PathSequence o} {Φ : ℂ × ℂ → ℝ × M}
    {q : ℂ × ℂ} (h : P.TendstoAt Φ E q) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f q ∧ ∀ᶠ x in 𝓝 q, E x.1 x.2 = 0 ↔ f x ≠ 0 := by
  obtain ⟨W, f, hW, hqW, hf, hE⟩ := h.exists_tendstoZeros_plane
  refine ⟨f, hf.analyticOnNhd q hqW, ?_⟩
  filter_upwards [hW.mem_nhds hqW] with x hx
  exact (hE x hx).congr_left.trans (hf.analyticOnNhd x hx).along_snd.analyticOrderAt_eq_zero

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {D : ℝ}
  {P : PathSequence o}

section Tube

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  (hE : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.IsSteadyAt D (F.tubeMap q).2 ∧
    P.IsBoxAt F.tubeMap q ∧ P.TendstoAt F.tubeMap E q)
include hE

/-- Near the short orbit the limit is periodic, up to a rotation. -/
theorem PlugField.short_eq_zero_iff_add_int {w : ℂ} (hw : ‖w‖ < F.short.radius) (Z : ℂ) (n : ℤ) :
    E (I * (Z + n * I)) w = 0 ↔ E (I * Z) (exp (n * F.short.rotation 0 * I) * w) = 0 := by
  have h1 := PlugField.norm_exp_rotation n (F.short.rotation 0) w
  push_cast at h1
  obtain ⟨h2, h3, h4⟩ := hE (I * (Z + n * I), w) hw
  obtain ⟨h5, h6, h7⟩ := hE (I * Z, exp (n * F.short.rotation 0 * I) * w) (h1.trans_lt hw)
  have h8 := h4.eq_zero_iff h2 h3.map_nhds
  rw [F.tubeMap_add_int hw] at h8
  exact h8.trans (h7.eq_zero_iff h5 h6.map_nhds).symm

/-- Far down a limit contains no points near the short orbit, except those of the orbit, if it
contains none on one page. -/
theorem HasPolynomials.exists_forall_short_eq_zero (hf : HasPolynomials F B E k δ η k₀ f)
    (hT : 0 < T) {t₁ : ℝ} (h0 : ∀ᶠ r : ℝ in atBot, ∀ Z w : ℂ, ‖w‖ < F.short.radius →
      exp (2 * π * Z / T) * w / k₀ = exp (2 * π * (r + t₁ * I) / T) → E (I * Z) w = 0) :
    ∃ S₁ : ℝ, ∀ Z w : ℂ, Z.re < -S₁ → w ≠ 0 → ‖w‖ ≤ F.short.radius / 2 → E (I * Z) w = 0 := by
  have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hR := F.short.radius_pos
  set R := F.short.radius
  set ρ : ℝ := 3 / 4 * R with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨r₁, hr₁⟩ := eventually_atBot.1 h0
  obtain ⟨C, r₂, hr₂0, hC⟩ := hf.exists_re_le hT
  set s₀ : ℝ := min r₁ r₂
  set u : ℂ := T / (2 * π) * log (ρ / k₀) with hu
  have hu' : exp (2 * π * u / T) = ρ / k₀ := by
    rw [hu, show 2 * π * (T / (2 * π) * log (ρ / k₀)) / T = log (ρ / k₀) by field_simp]
    exact exp_log (div_ne_zero (ofReal_ne_zero.2 hρ0.ne') hf.ne_zero)
  set e : ℂ := s₀ + (t₁ + T / 2) * I - u with he
  set W : ℂ → ℂ := fun V => ρ * exp (2 * π * (-V) / T) with hW
  have hWn (V : ℂ) : ‖W V‖ = ρ * Real.exp (2 * π * (-V.re) / T) := by
    rw [hW, norm_mul, norm_exp_mul_div, norm_real, Real.norm_of_nonneg hρ0.le, neg_re]
  have htime (s V : ℂ) : exp (2 * π * (s + V + e) / T) * W V / k₀ =
      exp (2 * π * (s + s₀ + (t₁ + T / 2) * I) / T) := by
    calc exp (2 * π * (s + V + e) / T) * W V / k₀
        = exp (2 * π * (s + V + e) / T) * exp (2 * π * (-V) / T) * (ρ / k₀) := by
          rw [hW]
          ring
      _ = exp (2 * π * (s + s₀ + (t₁ + T / 2) * I) / T) := by
          rw [← hu', ← exp_add, ← exp_add]
          congr 1
          rw [he]
          ring
  set Γ : Set (ℂ × ℂ) := {x | ‖W x.2‖ < R ∧ E (I * (x.1 + x.2 + e)) (W x.2) ≠ 0} with hΓ
  set C' : ℝ := T + (|C| * (1 + |s₀|) + 1 + |e.re|) with hC'
  have hC'0 : 0 < C' := by positivity
  have hWlt (V : ℂ) (hV : 0 ≤ V.re) : ‖W V‖ < R := by
    have h1 : Real.exp (2 * π * (-V.re) / T) ≤ 1 := Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hT.le)
    rw [hWn]
    nlinarith
  have hWc : AnalyticOnNhd ℂ W univ := fun V _ => by
    rw [hW]
    fun_prop
  have hΓ0 (x : ℂ × ℂ) (hx : 0 ≤ x.2.re) : ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ y in 𝓝 x, y ∈ Γ ↔ g y = 0 := by
    obtain ⟨g, hg, h⟩ := (hE (I * (x.1 + x.2 + e), W x.2) (hWlt _ hx)).2.2.exists_eq_zero_iff
    have h1 : AnalyticAt ℂ (fun y : ℂ × ℂ => (I * (y.1 + y.2 + e), W y.2)) x :=
      (analyticAt_const.mul ((analyticAt_fst.add analyticAt_snd).add analyticAt_const)).prod
        ((hWc x.2 trivial).fun_comp_of_eq analyticAt_snd rfl)
    refine ⟨_, hg.comp_of_eq h1 rfl, ?_⟩
    filter_upwards [h1.continuousAt.eventually h, ((hWc x.2 trivial).continuousAt.norm.comp
      continuousAt_snd).eventually_lt continuousAt_const (hWlt _ hx)] with y h2 h3
    exact ⟨fun h4 => not_not.1 fun h5 => h4.2 (h2.2 h5), fun h4 => ⟨h3, fun h5 => h2.1 h5 h4⟩⟩
  have hI (x : ℂ × ℂ) (hx : x ∈ Γ) (n : ℤ) : (x.1, x.2 + n * I) ∈ Γ := by
    have h1 : ‖W (x.2 + n * I)‖ < R := by
      have h2 := hx.1
      rw [hWn] at h2 ⊢
      simpa using h2
    refine ⟨h1, fun h2 => hx.2 ?_⟩
    have h3 : I * (x.1 + (x.2 + n * I) + e) = I * (x.1 + x.2 + e + n * I) := by ring
    rw [h3, F.short_eq_zero_iff_add_int hE h1] at h2
    have h4 : exp (n * F.short.rotation 0 * I) * W (x.2 + n * I) = W x.2 := by
      obtain ⟨j, hj⟩ := F.short_rotation
      rw [hW, hj, mul_left_comm, ← exp_add]
      congr 1
      refine exp_eq_exp_iff_exists_int.2 ⟨n * j, ?_⟩
      push_cast
      field_simp
      ring
    rwa [h4] at h2
  have hedge (x : ℂ × ℂ) (hx : x ∈ Γ) (hx0 : x.1.re ≤ 0) (hxb : |x.1.im| = T / 2) :
      x.2.re < 0 := by
    refine (hx.2 (hr₁ (x.1.re + s₀) ?_ _ _ hx.1 ((htime x.1 x.2).trans
      (exp_eq_exp_iff_exists_int.2 ?_)))).elim
    · linarith [min_le_left r₁ r₂]
    · have h1 := re_add_im x.1
      rcases (abs_eq (half_pos hT).le).1 hxb with h2 | h2
      · refine ⟨1, ?_⟩
        rw [← h1, h2]
        push_cast
        simp
        field_simp
        ring
      · refine ⟨0, ?_⟩
        rw [← h1, h2]
        push_cast
        simp
        field_simp
        ring
  have hle (x : ℂ × ℂ) (hx : x ∈ Γ) (hx0 : x.1.re ≤ 0) : x.2.re ≤ C' * (1 - x.1.re) := by
    rcases lt_or_ge ‖W x.2‖ (R / 2) with h1 | h1
    · have h2 := hC _ _ _ h1 hx.2 (htime x.1 x.2) (by
        simpa using (add_le_of_nonpos_left hx0).trans (min_le_right r₁ r₂))
      have h3 : x.1.re + x.2.re + e.re ≤ C * (1 - (x.1.re + s₀)) := by simpa using h2
      have h4 : s₀ ≤ 0 := (min_le_right _ _).trans hr₂0
      have h5 : C * (1 - (x.1.re + s₀)) ≤ |C| * ((1 + |s₀|) * (1 - x.1.re)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans
          (mul_le_mul_of_nonneg_left (by nlinarith [neg_le_abs s₀, abs_nonneg s₀]) (abs_nonneg C))
      nlinarith [neg_le_abs e.re, abs_nonneg e.re, mul_nonneg hT.le (neg_nonneg.2 hx0),
        mul_nonneg (abs_nonneg e.re) (neg_nonneg.2 hx0)]
    · rw [hWn] at h1
      have h2 : Real.exp (2 * π * x.2.re / T) ≤ 3 / 2 := by
        have h3 : Real.exp (2 * π * (-x.2.re) / T) * Real.exp (2 * π * x.2.re / T) = 1 := by
          rw [← Real.exp_add, ← Real.exp_zero]
          congr 1
          ring
        have h4 : 2 / 3 ≤ Real.exp (2 * π * (-x.2.re) / T) := by
          by_contra! h4
          nlinarith
        nlinarith [Real.exp_pos (2 * π * x.2.re / T)]
      have h3 := (Real.add_one_le_exp (2 * π * x.2.re / T)).trans h2
      have h4 : 2 * π * x.2.re / T ≤ 1 / 2 := by linarith
      rw [div_le_iff₀ hT] at h4
      have h5 : x.2.re ≤ T := by
        by_contra! h5
        nlinarith [Real.pi_gt_three]
      have h6 : T ≤ C' := le_add_of_nonneg_right (by positivity)
      nlinarith
  have key (x : ℂ × ℂ) (hx : x ∈ Γ) (hx0 : x.1.re ≤ 0) (hxb : |x.1.im| ≤ T / 2) :
      x.2.re ≤ 2 * C' * Real.exp (x.1.re / (T / 2)) :=
    re_le_mul_exp (half_pos hT) hC'0 hΓ0 hI hedge (fun x hx hx0 _ => hle x hx hx0) hx hx0 hxb
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ t ≤ t₀, t ≤ 0 ∧ 2 * C' * Real.exp (t / (T / 2)) < T / 24 := by
    have h1 := (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (half_pos hT))).const_mul
      (2 * C')
    rw [mul_zero] at h1
    exact eventually_atBot.1 ((eventually_le_atBot 0).and (h1.eventually_lt_const (by positivity)))
  refine ⟨-(t₀ + e.re), fun Z w hZ hw0 hw => ?_⟩
  by_contra hE
  obtain ⟨V, hV, hVi⟩ : ∃ V, W V = w ∧ |(Z - V - e).im| ≤ T / 2 := by
    set V : ℂ := -(T / (2 * π) * log (w / ρ)) with hV
    set n : ℤ := round ((Z - V - e).im / T) with hn
    refine ⟨V + n * T * I, ?_, ?_⟩
    · have h1 : exp (log (w / ρ)) = w / ρ := exp_log (div_ne_zero hw0 (ofReal_ne_zero.2 hρ0.ne'))
      have h2 : exp (2 * π * -(V + n * T * I) / T) = exp (log (w / ρ)) := by
        refine exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
        rw [hV]
        push_cast
        field_simp
        ring
      change ρ * exp (2 * π * -(V + n * T * I) / T) = w
      rw [h2, h1, mul_div_cancel₀ _ (ofReal_ne_zero.2 hρ0.ne')]
    · have h1 : (Z - (V + n * T * I) - e).im = T * ((Z - V - e).im / T - n) := by
        rw [mul_sub, mul_div_cancel₀ _ hT.ne']
        simp
        ring
      rw [h1, abs_mul, abs_of_pos hT]
      nlinarith [abs_sub_round ((Z - V - e).im / T)]
  have h1 : T / 24 ≤ V.re := by
    rw [← hV, hWn] at hw
    have h2 := Real.add_one_le_exp (2 * π * (-V.re) / T)
    have h3 : 2 * π * (-V.re) / T ≤ -1 / 3 := by nlinarith
    rw [div_le_iff₀ hT] at h3
    nlinarith [Real.pi_gt_three, Real.pi_le_four]
  have h2 := ht₀ (Z - V - e).re (by
    simp only [sub_re]
    linarith)
  have h3 : Z - V - e + V + e = Z := by ring
  have h4 : (Z - V - e, V) ∈ Γ := by
    refine ⟨hV ▸ hw.trans_lt (half_lt_self hR), ?_⟩
    change E (I * (Z - V - e + V + e)) (W V) ≠ 0
    rwa [h3, hV]
  exact (h1.trans (key _ h4 h2.1 hVi)).not_gt h2.2

end Tube

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {N : ℂ → S → ℕ∞}

variable [RiemannSurface S]

/-- Far down there are no points on the page in the middle of the plug. -/
theorem IsPlugSequence.eventually_page_short_eq_zero (h : IsPlugSequence F A D P)
    (hD : IsPlugDiagram a b c T) (hL : HasLimit P (F 0) N B E)
    (hf : HasPolynomials (F 0) B E k δ η k₀ f) (hN : TendsToCrossings a b N atBot) :
    ∀ᶠ r : ℝ in atBot, ∀ Z w : ℂ, ‖w‖ < (F 0).short.radius →
      exp (2 * π * Z / T) * w / k₀ = exp (2 * π * (r + (3 / 2 : ℝ) * I) / T) → E (I * Z) w = 0 := by
  have hc : closedBall 0 1 ⊆ c.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hD.closedBall_subset
  have hK : IsCompact (c.symm '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hc)
  have hC := hN ({1 / 2} ×ˢ (c.symm '' closedBall 0 1)) (isCompact_singleton.prod hK) (by
    rintro ⟨_, p⟩ ⟨rfl, hp⟩
    refine ⟨by norm_num, fun h => ?_, by norm_num, by norm_num⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h.1
    exact (hD.disjoint_lower i).notMem_of_mem_left hi
      (image_mono (closedBall_subset_closedBall (by norm_num)) hp))
  filter_upwards [hC] with r hr Z w hw he
  have h1 := hf.winding_tubeMap Z w hw
  rw [he] at h1
  obtain ⟨p, hp, h2⟩ := (F 0).exists_mem_source_pageMap_eq hD.lt (σ := r + (3 / 2 : ℝ) * I)
    (y := (F 0).tubeMap (I * Z, w)) (by norm_num) (by simpa [PlugField.tubeMap] using h1)
  have h3 : (2 + I * (r + (3 / 2 : ℝ) * I) : ℂ) = (1 / 2 : ℝ) + r * I := by
    push_cast
    linear_combination 3 / 2 * I_sq
  have h4 : 2 - ((1 / 2 : ℝ) + r * I : ℂ).re = (r + (3 / 2 : ℝ) * I : ℂ).im := by
    simp
    norm_num
  rw [h3] at h2
  rw [← h4] at hp
  have h5 : p ∈ c.symm '' closedBall 0 1 := by
    by_contra h5
    refine PlugField.page_ne_short hD.lt hD.irrational hc (q := (p, _)) h5 ?_
      ((PlugField.norm_exp_rotation Z.im ((F 0).short.rotation 0) w).trans_lt hw)
        ((congrArg Prod.snd h2).trans (congrArg Prod.snd ((F 0).tubeMap_eq Z w)))
    norm_num
  refine (h.short_eq_zero_iff hL (q := (I * Z, w)) hw).2 ?_
  rw [← h2]
  exact ((hL.page (_, p) hp).eq_zero_iff (h.isSteadyAt (.inl (.inl ((F 0).page.map_source hp))))
    (h.isBoxAt_pageMap hp).map_nhds).1 (hr ⟨1 / 2, p⟩ ⟨rfl, h5⟩)

/-- Far down a limit that tends to crossings contains no points near the short orbit, except those
of the orbit. -/
theorem IsPlugSequence.exists_forall_short_eq_zero (h : IsPlugSequence F A D P)
    (hD : IsPlugDiagram a b c T) (hL : HasLimit P (F 0) N B E)
    (hf : HasPolynomials (F 0) B E k δ η k₀ f) (hN : TendsToCrossings a b N atBot) :
    ∃ S₁ : ℝ, ∀ Z w : ℂ, Z.re < -S₁ → w ≠ 0 → ‖w‖ ≤ (F 0).short.radius / 2 → E (I * Z) w = 0 :=
  hf.exists_forall_short_eq_zero
    (fun q hq => ⟨h.isSteadyAt_tubeMap hq, h.isBoxAt_tubeMap hq, hL.short q hq⟩)
    (by linarith [hD.lt]) (h.eventually_page_short_eq_zero hD hL hf hN)

end SeibergWitten.HeegaardPlug
