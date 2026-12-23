/-
The parity of the number of zeros of a function of two real variables in a rectangle.
-/
import Canon.Lemmas.Topology.LogPieces
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Winding along the boundary of a rectangle and the parity of zeros

For a continuous function `h` from the plane to the complex numbers without zeros on the boundary
of a rectangle, a logarithm continued counterclockwise along the boundary grows by a multiple
`k · 2πi`.  If `h` has finitely many zeros inside and its derivative at each of them is injective,
`k` has the parity of the number of zeros.

The growth is additive under cutting the rectangle, and it vanishes when there are no zeros.  On a
small square about a zero at which the derivative is injective it is the growth of a linear map,
which is an odd multiple of `2πi` because a linear map is odd.

## Main results

* `Complex.logIncrement f a b`: the growth of a continuous logarithm of `f` from `a` to `b`.
* `Complex.boundaryIncrement h a b c d`: its sum along the boundary of `[a, b] × [c, d]`.
* `Complex.exists_boundaryIncrement_eq_card`: the parity theorem.
-/

open Set Filter Topology
open scoped Real

noncomputable section

namespace Complex

/-! ### The growth of a logarithm along an interval -/

open scoped Classical in
/-- The difference of the values at `b` and at `a` of a continuous logarithm of `f` on `[a, b]`,
and `0` when there is none. -/
def logIncrement (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  if h : ∃ L : ℝ → ℂ, ContinuousOn L (Icc a b) ∧ ∀ x ∈ Icc a b, exp (L x) = f x then
    h.choose b - h.choose a
  else 0

theorem logIncrement_eq {f L : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hL : ContinuousOn L (Icc a b))
    (he : ∀ x ∈ Icc a b, exp (L x) = f x) : logIncrement f a b = L b - L a := by
  have h : ∃ L : ℝ → ℂ, ContinuousOn L (Icc a b) ∧ ∀ x ∈ Icc a b, exp (L x) = f x := ⟨L, hL, he⟩
  rw [logIncrement, dif_pos h]
  exact log_sub_log_eq_of_isPreconnected isPreconnected_Icc h.choose_spec.1 hL
    (fun x hx => (h.choose_spec.2 x hx).trans (he x hx).symm) (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)

theorem exists_log_Icc {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ x ∈ Icc a b, f x ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc a b) ∧ ∀ x ∈ Icc a b, exp (L x) = f x :=
  exists_continuousOn_log_of_starConvex ((convex_Icc a b).starConvex (left_mem_Icc.2 hab))
    (left_mem_Icc.2 hab) hf h0

theorem exp_logIncrement {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ x ∈ Icc a b, f x ≠ 0) : exp (logIncrement f a b) = f b / f a := by
  obtain ⟨L, hL, he⟩ := exists_log_Icc hab hf h0
  rw [logIncrement_eq hab hL he, exp_sub, he b (right_mem_Icc.2 hab), he a (left_mem_Icc.2 hab)]

theorem logIncrement_add {f : ℝ → ℂ} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ x ∈ Icc a b, f x ≠ 0) :
    logIncrement f a m + logIncrement f m b = logIncrement f a b := by
  obtain ⟨L, hL, he⟩ := exists_log_Icc (ham.trans hmb) hf h0
  rw [logIncrement_eq (ham.trans hmb) hL he,
    logIncrement_eq ham (hL.mono (Icc_subset_Icc le_rfl hmb))
      (fun x hx => he x ⟨hx.1, hx.2.trans hmb⟩),
    logIncrement_eq hmb (hL.mono (Icc_subset_Icc ham le_rfl))
      (fun x hx => he x ⟨ham.trans hx.1, hx.2⟩)]
  exact sub_add_sub_cancel' _ _ _

theorem logIncrement_congr {f g : ℝ → ℂ} {a b : ℝ} (h : ∀ x ∈ Icc a b, f x = g x) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ x ∈ Icc a b, f x ≠ 0) :
    logIncrement g a b = logIncrement f a b := by
  obtain ⟨L, hL, he⟩ := exists_log_Icc hab hf h0
  rw [logIncrement_eq hab hL he,
    logIncrement_eq hab hL fun x hx => (he x hx).trans (h x hx)]

theorem logIncrement_mul_of_mem_slitPlane {f u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ x ∈ Icc a b, f x ≠ 0)
    (hu : ContinuousOn u (Icc a b)) (hus : ∀ x ∈ Icc a b, u x ∈ slitPlane) :
    logIncrement (fun x => u x * f x) a b = logIncrement f a b + (log (u b) - log (u a)) := by
  obtain ⟨L, hL, he⟩ := exists_log_Icc hab hf h0
  rw [logIncrement_eq hab hL he,
    logIncrement_eq (L := fun x => log (u x) + L x) hab ((hu.clog hus).add hL) fun x hx => by
      rw [exp_add, exp_log (slitPlane_ne_zero (hus x hx)), he x hx]]
  ring

theorem logIncrement_neg_reflect {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ x ∈ Icc a b, f x ≠ 0) :
    logIncrement (fun x => -f (a + b - x)) a b = -logIncrement f a b := by
  obtain ⟨L, hL, he⟩ := exists_log_Icc hab hf h0
  have hmaps : MapsTo (fun x => a + b - x) (Icc a b) (Icc a b) := fun x hx =>
    ⟨le_sub_iff_add_le.2 (add_le_add le_rfl hx.2), sub_le_iff_le_add'.2 (add_le_add hx.1 le_rfl)⟩
  rw [logIncrement_eq hab hL he,
    logIncrement_eq (L := fun x => L (a + b - x) + π * I) hab
      ((hL.comp (continuous_const.sub continuous_id).continuousOn hmaps).add continuousOn_const)
      fun x hx => by rw [exp_add, exp_pi_mul_I, he _ (hmaps hx), mul_neg_one]]
  simp only [add_sub_cancel_right, add_sub_cancel_left]
  ring

/-! ### The growth along the boundary of a rectangle -/

/-- The growth of a logarithm of `h` along the boundary of `[a, b] × [c, d]`, run
counterclockwise. -/
def boundaryIncrement (h : ℝ × ℝ → ℂ) (a b c d : ℝ) : ℂ :=
  logIncrement (fun x => h (x, c)) a b + logIncrement (fun t => h (b, t)) c d -
    logIncrement (fun x => h (x, d)) a b - logIncrement (fun t => h (a, t)) c d

/-- The boundary of `[a, b] × [c, d]`. -/
def rectBoundary (a b c d : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Icc a b ×ˢ Icc c d ∧ (p.1 = a ∨ p.1 = b ∨ p.2 = c ∨ p.2 = d)}

variable {h : ℝ × ℝ → ℂ} {a b c d : ℝ}

theorem continuousOn_horizontal (hh : ContinuousOn h (Icc a b ×ˢ Icc c d)) {t : ℝ}
    (ht : t ∈ Icc c d) : ContinuousOn (fun x => h (x, t)) (Icc a b) :=
  hh.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx, ht⟩

theorem continuousOn_vertical (hh : ContinuousOn h (Icc a b ×ˢ Icc c d)) {x : ℝ}
    (hx : x ∈ Icc a b) : ContinuousOn (fun t => h (x, t)) (Icc c d) :=
  hh.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ⟨hx, ht⟩

theorem boundaryIncrement_eq_zero (hab : a ≤ b) (hcd : c ≤ d)
    (hh : ContinuousOn h (Icc a b ×ˢ Icc c d)) (h0 : ∀ p ∈ Icc a b ×ˢ Icc c d, h p ≠ 0) :
    boundaryIncrement h a b c d = 0 := by
  obtain ⟨L, hL, he⟩ := exists_continuousOn_log_of_starConvex
    (((convex_Icc a b).prod (convex_Icc c d)).starConvex
      (show ((a, c) : ℝ × ℝ) ∈ Icc a b ×ˢ Icc c d from ⟨left_mem_Icc.2 hab, left_mem_Icc.2 hcd⟩))
    ⟨left_mem_Icc.2 hab, left_mem_Icc.2 hcd⟩ hh h0
  rw [boundaryIncrement,
    logIncrement_eq hab (continuousOn_horizontal hL (left_mem_Icc.2 hcd))
      (fun x hx => he _ ⟨hx, left_mem_Icc.2 hcd⟩),
    logIncrement_eq hab (continuousOn_horizontal hL (right_mem_Icc.2 hcd))
      (fun x hx => he _ ⟨hx, right_mem_Icc.2 hcd⟩),
    logIncrement_eq hcd (continuousOn_vertical hL (left_mem_Icc.2 hab))
      (fun x hx => he _ ⟨left_mem_Icc.2 hab, hx⟩),
    logIncrement_eq hcd (continuousOn_vertical hL (right_mem_Icc.2 hab))
      (fun x hx => he _ ⟨right_mem_Icc.2 hab, hx⟩)]
  ring

theorem boundaryIncrement_split_fst {m : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hcd : c ≤ d)
    (hh : ContinuousOn h (Icc a b ×ˢ Icc c d)) (h0 : ∀ p ∈ rectBoundary a b c d, h p ≠ 0) :
    boundaryIncrement h a m c d + boundaryIncrement h m b c d = boundaryIncrement h a b c d := by
  simp only [boundaryIncrement]
  rw [← logIncrement_add ham hmb (continuousOn_horizontal hh (left_mem_Icc.2 hcd))
      fun x hx => h0 _ ⟨⟨hx, left_mem_Icc.2 hcd⟩, Or.inr (Or.inr (Or.inl rfl))⟩,
    ← logIncrement_add ham hmb (continuousOn_horizontal hh (right_mem_Icc.2 hcd))
      fun x hx => h0 _ ⟨⟨hx, right_mem_Icc.2 hcd⟩, Or.inr (Or.inr (Or.inr rfl))⟩]
  ring

theorem boundaryIncrement_split_snd {m : ℝ} (hcm : c ≤ m) (hmd : m ≤ d) (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b ×ˢ Icc c d)) (h0 : ∀ p ∈ rectBoundary a b c d, h p ≠ 0) :
    boundaryIncrement h a b c m + boundaryIncrement h a b m d = boundaryIncrement h a b c d := by
  simp only [boundaryIncrement]
  rw [← logIncrement_add hcm hmd (continuousOn_vertical hh (left_mem_Icc.2 hab))
      fun t ht => h0 _ ⟨⟨left_mem_Icc.2 hab, ht⟩, Or.inl rfl⟩,
    ← logIncrement_add hcm hmd (continuousOn_vertical hh (right_mem_Icc.2 hab))
      fun t ht => h0 _ ⟨⟨right_mem_Icc.2 hab, ht⟩, Or.inr (Or.inl rfl)⟩]
  ring

/-! ### A small square about a zero with injective derivative -/

/-- Along the boundary of a square centred at the origin a logarithm of an injective linear map
grows by an odd multiple of `2πi`. -/
theorem exists_boundaryIncrement_linear {A : ℝ × ℝ →L[ℝ] ℂ} (hA : Function.Injective A) {ε : ℝ}
    (hε : 0 < ε) : ∃ n : ℤ, boundaryIncrement A (-ε) ε (-ε) ε = (2 * n + 1) * (2 * π * I) := by
  have hle : -ε ≤ ε := neg_le_self hε.le
  have hne : ∀ v : ℝ × ℝ, v ≠ 0 → A v ≠ 0 := fun v hv h0 => hv (hA (h0.trans A.map_zero.symm))
  have hbot : ∀ x : ℝ, A (x, -ε) ≠ 0 := fun x => hne _ fun h0 => by
    have := congrArg Prod.snd h0
    simp only [Prod.snd_zero] at this
    linarith
  have hright : ∀ t : ℝ, A (ε, t) ≠ 0 := fun t => hne _ fun h0 => by
    have := congrArg Prod.fst h0
    simp only [Prod.fst_zero] at this
    exact hε.not_ge this.le
  have hc1 : Continuous fun x => A (x, -ε) := A.continuous.comp (by fun_prop)
  have hc2 : Continuous fun t => A (ε, t) := A.continuous.comp (by fun_prop)
  have hneg : ∀ v : ℝ × ℝ, A v = -A (-v) := fun v => by rw [map_neg, neg_neg]
  have htop : logIncrement (fun x => A (x, ε)) (-ε) ε =
      -logIncrement (fun x => A (x, -ε)) (-ε) ε := by
    rw [← logIncrement_neg_reflect hle hc1.continuousOn fun x _ => hbot x]
    congr 1
    funext x
    rw [hneg, neg_inj]
    congr 1
    ext <;> simp
  have hleft : logIncrement (fun t => A (-ε, t)) (-ε) ε =
      -logIncrement (fun t => A (ε, t)) (-ε) ε := by
    rw [← logIncrement_neg_reflect hle hc2.continuousOn fun t _ => hright t]
    congr 1
    funext t
    rw [hneg, neg_inj]
    congr 1
    ext <;> simp
  have hexp : exp (logIncrement (fun x => A (x, -ε)) (-ε) ε +
      logIncrement (fun t => A (ε, t)) (-ε) ε) = exp (π * I) := by
    rw [exp_add, exp_logIncrement hle hc1.continuousOn fun x _ => hbot x,
      exp_logIncrement hle hc2.continuousOn fun t _ => hright t, exp_pi_mul_I,
      show A (ε, ε) = -A (-ε, -ε) by rw [hneg]; simp]
    field_simp [hbot, hright]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hexp
  refine ⟨n, ?_⟩
  rw [boundaryIncrement, htop, hleft]
  linear_combination 2 * hn

/-- Near a zero at which the derivative is injective the function is the derivative times a
function close to `1`. -/
theorem exists_linear_factor {A : ℝ × ℝ →L[ℝ] ℂ} (hA : Function.Injective A) {p : ℝ × ℝ}
    (hd : HasFDerivAt h A p) (hp : h p = 0) :
    ∃ ε₀ > 0, ∀ v : ℝ × ℝ, ‖v‖ ≤ ε₀ → v ≠ 0 → A v ≠ 0 ∧ h (p + v) / A v ∈ slitPlane := by
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith (A : ℝ × ℝ →ₗ[ℝ] ℂ)
    (LinearMap.ker_eq_bot.2 hA)
  have hlow : ∀ v, ‖v‖ ≤ K * ‖A v‖ := fun v => by
    have := hK.le_mul_dist v 0
    simpa [dist_eq_norm] using this
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1
    ((hd.isLittleO.def (show (0 : ℝ) < 1 / (2 * K) by positivity)))
  refine ⟨ε₀ / 2, by positivity, fun v hv hv0 => ?_⟩
  have hAv : A v ≠ 0 := fun h0 => hv0 (hA (h0.trans A.map_zero.symm))
  refine ⟨hAv, ball_one_subset_slitPlane ?_⟩
  have hb := hball (y := p + v) (by rw [dist_eq_norm, add_sub_cancel_left]; linarith)
  rw [hp, sub_zero, add_sub_cancel_left] at hb
  have hAnorm : 0 < ‖A v‖ := norm_pos_iff.2 hAv
  rw [Metric.mem_ball, dist_eq_norm, div_sub_one hAv, norm_div, div_lt_one hAnorm]
  calc ‖h (p + v) - A v‖ ≤ 1 / (2 * K) * ‖v‖ := hb
    _ ≤ 1 / (2 * K) * (K * ‖A v‖) := by gcongr; exact hlow v
    _ = ‖A v‖ / 2 := by field_simp
    _ < ‖A v‖ := half_lt_self hAnorm

/-- On small squares about a zero with injective derivative a logarithm grows by an odd multiple
of `2πi`. -/
theorem exists_boundaryIncrement_near {A : ℝ × ℝ →L[ℝ] ℂ} (hA : Function.Injective A)
    {p : ℝ × ℝ} (hd : HasFDerivAt h A p) (hp : h p = 0) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p)
    (hh : ContinuousOn h U) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ n : ℤ,
      boundaryIncrement h (p.1 - ε) (p.1 + ε) (p.2 - ε) (p.2 + ε) =
        (2 * n + 1) * (2 * π * I) := by
  obtain ⟨ε₁, hε₁, hfac⟩ := exists_linear_factor hA hd hp
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => ?_⟩
  obtain ⟨hε0, hεle⟩ := hε
  obtain ⟨n, hn⟩ := exists_boundaryIncrement_linear hA hε0
  refine ⟨n, ?_⟩
  rw [← hn]
  -- the four sides, parametrised about the centre
  have side : ∀ (γ : ℝ → ℝ × ℝ) (q : ℝ), Continuous γ →
      (∀ x ∈ Icc (-ε) ε, ‖γ x‖ ≤ ε ∧ γ x ≠ 0) →
      logIncrement (fun x => h (p + γ (x - q))) (q - ε) (q + ε) =
        logIncrement (fun x => A (γ x)) (-ε) ε +
          (log (h (p + γ ε) / A (γ ε)) - log (h (p + γ (-ε)) / A (γ (-ε)))) := by
    intro γ q hγ hbd
    have hle : -ε ≤ ε := neg_le_self hε0.le
    have hin : ∀ x ∈ Icc (-ε) ε, ‖γ x‖ ≤ ε₁ := fun x hx =>
      (hbd x hx).1.trans (hεle.trans (min_le_left _ _))
    have hcA : Continuous fun x => A (γ x) := A.continuous.comp hγ
    have hch : ContinuousOn (fun x => h (p + γ x)) (Icc (-ε) ε) := by
      refine hh.comp (continuous_const.add hγ).continuousOn fun x hx => hball ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (hbd x hx).1.trans (hεle.trans (min_le_right _ _))
    have hu : ContinuousOn (fun x => h (p + γ x) / A (γ x)) (Icc (-ε) ε) :=
      hch.div hcA.continuousOn fun x hx => (hfac _ (hin x hx) (hbd x hx).2).1
    obtain ⟨L, hL, he⟩ := exists_log_Icc hle hcA.continuousOn
      fun x hx => (hfac _ (hin x hx) (hbd x hx).2).1
    have hmaps : MapsTo (fun x => x - q) (Icc (q - ε) (q + ε)) (Icc (-ε) ε) := fun x hx =>
      ⟨le_sub_iff_add_le'.2 hx.1, sub_le_iff_le_add'.2 hx.2⟩
    rw [logIncrement_eq hle hL he,
      logIncrement_eq (L := fun x => log (h (p + γ (x - q)) / A (γ (x - q))) + L (x - q))
        (le_add_of_le_of_nonneg (sub_le_self _ hε0.le) hε0.le) ?_ ?_]
    · simp only [add_sub_cancel_left, show q - ε - q = -ε by ring]
      ring
    · exact ((hu.clog fun x hx => (hfac _ (hin x hx) (hbd x hx).2).2).add hL).comp
        (continuous_id.sub continuous_const).continuousOn hmaps
    · intro x hx
      have hx' := hmaps hx
      rw [exp_add, exp_log (slitPlane_ne_zero (hfac _ (hin _ hx') (hbd _ hx').2).2), he _ hx',
        div_mul_cancel₀ _ (hfac _ (hin _ hx') (hbd _ hx').2).1]
  have hb : ∀ x ∈ Icc (-ε) ε, ‖((x, -ε) : ℝ × ℝ)‖ ≤ ε ∧ ((x, -ε) : ℝ × ℝ) ≠ 0 := fun x hx =>
    ⟨by simp [Prod.norm_def, abs_le, hx.1, hx.2, abs_of_pos hε0],
      fun h0 => hε0.ne' (neg_eq_zero.1 (congrArg Prod.snd h0))⟩
  have ht : ∀ x ∈ Icc (-ε) ε, ‖((x, ε) : ℝ × ℝ)‖ ≤ ε ∧ ((x, ε) : ℝ × ℝ) ≠ 0 := fun x hx =>
    ⟨by simp [Prod.norm_def, abs_le, hx.1, hx.2, abs_of_pos hε0],
      fun h0 => hε0.ne' (congrArg Prod.snd h0)⟩
  have hl : ∀ x ∈ Icc (-ε) ε, ‖((-ε, x) : ℝ × ℝ)‖ ≤ ε ∧ ((-ε, x) : ℝ × ℝ) ≠ 0 := fun x hx =>
    ⟨by simp [Prod.norm_def, abs_le, hx.1, hx.2, abs_of_pos hε0],
      fun h0 => hε0.ne' (neg_eq_zero.1 (congrArg Prod.fst h0))⟩
  have hr : ∀ x ∈ Icc (-ε) ε, ‖((ε, x) : ℝ × ℝ)‖ ≤ ε ∧ ((ε, x) : ℝ × ℝ) ≠ 0 := fun x hx =>
    ⟨by simp [Prod.norm_def, abs_le, hx.1, hx.2, abs_of_pos hε0],
      fun h0 => hε0.ne' (congrArg Prod.fst h0)⟩
  have hB := side (fun x => (x, -ε)) p.1 (by fun_prop) hb
  have hT := side (fun x => (x, ε)) p.1 (by fun_prop) ht
  have hL := side (fun x => (-ε, x)) p.2 (by fun_prop) hl
  have hR := side (fun x => (ε, x)) p.2 (by fun_prop) hr
  have eB : (fun x => h (x, p.2 - ε)) = fun x => h (p + (x - p.1, -ε)) := by
    funext x; congr 1; ext <;> simp [sub_eq_add_neg]
  have eT : (fun x => h (x, p.2 + ε)) = fun x => h (p + (x - p.1, ε)) := by
    funext x; congr 1; ext <;> simp
  have eL : (fun t => h (p.1 - ε, t)) = fun t => h (p + (-ε, t - p.2)) := by
    funext t; congr 1; ext <;> simp [sub_eq_add_neg]
  have eR : (fun t => h (p.1 + ε, t)) = fun t => h (p + (ε, t - p.2)) := by
    funext t; congr 1; ext <;> simp
  rw [boundaryIncrement, boundaryIncrement, eB, eT, eL, eR, hB, hT, hL, hR]
  ring

/-! ### The parity theorem -/

/-- The number of points of `S` in the open rectangle, modulo two. -/
def rectParity (S : Finset (ℝ × ℝ)) (a b c d : ℝ) : ZMod 2 :=
  ((S.filter fun p => p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo c d).card : ZMod 2)

theorem rectParity_split_fst (S : Finset (ℝ × ℝ)) {m : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hS : ∀ p ∈ S, p.1 ≠ m) :
    rectParity S a m c d + rectParity S m b c d = rectParity S a b c d := by
  simp only [rectParity]
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
  · congr 2
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, mem_Ioo]
    constructor
    · rintro (⟨h1, ⟨h2, h3⟩, h4⟩ | ⟨h1, ⟨h2, h3⟩, h4⟩)
      · exact ⟨h1, ⟨h2, h3.trans_le hmb⟩, h4⟩
      · exact ⟨h1, ⟨ham.trans_lt h2, h3⟩, h4⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      rcases lt_or_gt_of_ne (hS p h1) with h | h
      · exact Or.inl ⟨h1, ⟨h2, h⟩, h4⟩
      · exact Or.inr ⟨h1, ⟨h, h3⟩, h4⟩
  · exact Finset.disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1.1.2 h2.1.1

theorem rectParity_split_snd (S : Finset (ℝ × ℝ)) {m : ℝ} (hcm : c ≤ m) (hmd : m ≤ d)
    (hS : ∀ p ∈ S, p.2 ≠ m) :
    rectParity S a b c m + rectParity S a b m d = rectParity S a b c d := by
  simp only [rectParity]
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
  · congr 2
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, mem_Ioo]
    constructor
    · rintro (⟨h1, h4, h2, h3⟩ | ⟨h1, h4, h2, h3⟩)
      · exact ⟨h1, h4, h2, h3.trans_le hmd⟩
      · exact ⟨h1, h4, hcm.trans_lt h2, h3⟩
    · rintro ⟨h1, h4, h2, h3⟩
      rcases lt_or_gt_of_ne (hS p h1) with h | h
      · exact Or.inl ⟨h1, h4, h2, h⟩
      · exact Or.inr ⟨h1, h4, h, h3⟩
  · exact Finset.disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1.2.2 h2.2.1

/-- A logarithm grows along the boundary by a multiple of `2πi` of the parity of the number of
points of `S` inside. -/
def HasBoundaryParity (h : ℝ × ℝ → ℂ) (S : Finset (ℝ × ℝ)) (a b c d : ℝ) : Prop :=
  ∃ k : ℤ, boundaryIncrement h a b c d = k * (2 * π * I) ∧ (k : ZMod 2) = rectParity S a b c d

/-- **The parity of the zeros.**  Let `h` be continuous on `[a, b] × [c, d]`, let `S` be its
zeros there, none of them on the boundary, and let the derivative at each be injective.  Then a
logarithm of `h` grows along the boundary by `k · 2πi` with `k` of the parity of the number of
zeros. -/
theorem exists_boundaryIncrement_eq_card {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ} {S : Finset (ℝ × ℝ)}
    (hab : a ≤ b) (hcd : c ≤ d) (hh : ContinuousOn h (Icc a b ×ˢ Icc c d))
    (hS : ∀ p, p ∈ S ↔ p ∈ Icc a b ×ˢ Icc c d ∧ h p = 0)
    (hbdry : ∀ p ∈ rectBoundary a b c d, h p ≠ 0)
    (hd : ∀ p ∈ S, HasFDerivAt h (A p) p ∧ Function.Injective (A p)) :
    ∃ k : ℤ, boundaryIncrement h a b c d = k * (2 * π * I) ∧ (k : ZMod 2) = (S.card : ZMod 2) := by
  classical
  -- rectangles inside, with boundary free of zeros
  suffices key : ∀ (N : ℕ) (a' b' c' d' : ℝ), a ≤ a' → a' ≤ b' → b' ≤ b → c ≤ c' → c' ≤ d' →
      d' ≤ d → (∀ p ∈ rectBoundary a' b' c' d', h p ≠ 0) →
      (S.filter fun p => p.1 ∈ Ioo a' b' ∧ p.2 ∈ Ioo c' d').card ≤ N →
      HasBoundaryParity h S a' b' c' d' by
    obtain ⟨k, hk1, hk2⟩ := key S.card a b c d le_rfl hab le_rfl le_rfl hcd le_rfl hbdry
      (Finset.card_filter_le _ _)
    refine ⟨k, hk1, hk2.trans ?_⟩
    rw [rectParity, Finset.filter_true_of_mem]
    intro p hp
    obtain ⟨⟨hp1, hp2⟩, hp0⟩ := (hS p).1 hp
    have hnb := fun hor => hbdry p ⟨⟨hp1, hp2⟩, hor⟩ hp0
    exact ⟨⟨lt_of_le_of_ne hp1.1 fun e => hnb (Or.inl e.symm),
      lt_of_le_of_ne hp1.2 fun e => hnb (Or.inr (Or.inl e))⟩,
      lt_of_le_of_ne hp2.1 fun e => hnb (Or.inr (Or.inr (Or.inl e.symm))),
      lt_of_le_of_ne hp2.2 fun e => hnb (Or.inr (Or.inr (Or.inr e)))⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a' b' c' d' ha hab' hb hc hcd' hd' hbd hcard
    have hsub : Icc a' b' ×ˢ Icc c' d' ⊆ Icc a b ×ˢ Icc c d :=
      prod_mono (Icc_subset_Icc ha hb) (Icc_subset_Icc hc hd')
    set T := S.filter fun p => p.1 ∈ Ioo a' b' ∧ p.2 ∈ Ioo c' d' with hT
    rcases T.eq_empty_or_nonempty with hempty | ⟨p, hp⟩
    · refine ⟨0, ?_, ?_⟩
      · rw [Int.cast_zero, zero_mul]
        refine boundaryIncrement_eq_zero hab' hcd' (hh.mono hsub) fun q hq h0 => ?_
        have hqS : q ∈ S := (hS q).2 ⟨hsub hq, h0⟩
        by_cases hin : q.1 ∈ Ioo a' b' ∧ q.2 ∈ Ioo c' d'
        · have : q ∈ T := Finset.mem_filter.2 ⟨hqS, hin⟩
          rw [hempty] at this
          exact absurd this (Finset.notMem_empty q)
        · refine hbd q ⟨hq, ?_⟩ h0
          by_contra hne
          simp only [not_or] at hne
          exact hin ⟨⟨lt_of_le_of_ne hq.1.1 (Ne.symm hne.1), lt_of_le_of_ne hq.1.2 hne.2.1⟩,
            lt_of_le_of_ne hq.2.1 (Ne.symm hne.2.2.1), lt_of_le_of_ne hq.2.2 hne.2.2.2⟩
      · rw [rectParity, ← hT, hempty]; simp
    · obtain ⟨hpS, ⟨hpa, hpb⟩, hpc, hpd⟩ := Finset.mem_filter.1 hp
      obtain ⟨ε₀, hε₀, hsq⟩ := exists_boundaryIncrement_near (hd p hpS).2 (hd p hpS).1
        ((hS p).1 hpS).2
        (prod_mem_nhds (Icc_mem_nhds (ha.trans_lt hpa) (hpb.trans_le hb))
          (Icc_mem_nhds (hc.trans_lt hpc) (hpd.trans_le hd'))) hh
      -- a radius smaller than all the coordinate distances from `p`
      obtain ⟨ε, hεpos, hεle, hεa, hεb, hεc, hεd, hεS⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧
          a' < p.1 - ε ∧ p.1 + ε < b' ∧ c' < p.2 - ε ∧ p.2 + ε < d' ∧
          ∀ q ∈ S, (q.1 = p.1 ∨ ε < |q.1 - p.1|) ∧ (q.2 = p.2 ∨ ε < |q.2 - p.2|) := by
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ ε₀ ∧ a' < p.1 - ε ∧ p.1 + ε < b' ∧
            c' < p.2 - ε ∧ p.2 + ε < d' ∧
            ∀ q ∈ S, (q.1 = p.1 ∨ ε < |q.1 - p.1|) ∧ (q.2 = p.2 ∨ ε < |q.2 - p.2|) := by
          have small : ∀ r : ℝ, 0 < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r := fun r hr =>
            (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
          have hfin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ S,
              (q.1 = p.1 ∨ ε < |q.1 - p.1|) ∧ (q.2 = p.2 ∨ ε < |q.2 - p.2|) := by
            refine (Finset.eventually_all S).2 fun q _ => ?_
            have one : ∀ u v : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), u = v ∨ ε < |u - v| := fun u v => by
              by_cases e : u = v
              · exact Eventually.of_forall fun _ => Or.inl e
              · exact (small _ (abs_pos.2 (sub_ne_zero.2 e))).mono fun _ => Or.inr
            exact (one q.1 p.1).and (one q.2 p.2)
          filter_upwards [small ε₀ hε₀, small _ (sub_pos.2 hpa), small _ (sub_pos.2 hpb),
            small _ (sub_pos.2 hpc), small _ (sub_pos.2 hpd), hfin] with ε h1 h2 h3 h4 h5 h6
          exact ⟨h1.le, lt_sub_comm.1 h2, lt_sub_iff_add_lt'.1 h3, lt_sub_comm.1 h4,
              lt_sub_iff_add_lt'.1
              h5, h6⟩
        obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
        exact ⟨ε, hεpos, hε⟩
      have hline : ∀ q ∈ S, q.1 ≠ p.1 - ε ∧ q.1 ≠ p.1 + ε ∧ q.2 ≠ p.2 - ε ∧ q.2 ≠ p.2 + ε := by
        intro q hq
        obtain ⟨h1, h2⟩ := hεS q hq
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;>
          first
          | (rcases h1 with h | h
             · linarith
             · rw [e] at h; simp [abs_of_pos hεpos] at h)
          | (rcases h2 with h | h
             · linarith
             · rw [e] at h; simp [abs_of_pos hεpos] at h)
      have hfree : ∀ q ∈ Icc a' b' ×ˢ Icc c' d', (q.1 = a' ∨ q.1 = b' ∨ q.2 = c' ∨ q.2 = d' ∨
          q.1 = p.1 - ε ∨ q.1 = p.1 + ε ∨ q.2 = p.2 - ε ∨ q.2 = p.2 + ε) → h q ≠ 0 := by
        intro q hq hor h0
        have hl := hline q ((hS q).2 ⟨hsub hq, h0⟩)
        rcases hor with e | e | e | e | e | e | e | e
        · exact hbd q ⟨hq, Or.inl e⟩ h0
        · exact hbd q ⟨hq, Or.inr (Or.inl e)⟩ h0
        · exact hbd q ⟨hq, Or.inr (Or.inr (Or.inl e))⟩ h0
        · exact hbd q ⟨hq, Or.inr (Or.inr (Or.inr e))⟩ h0
        · exact hl.1 e
        · exact hl.2.1 e
        · exact hl.2.2.1 e
        · exact hl.2.2.2 e
      -- the rectangles cut out around the square have fewer zeros
      have smaller : ∀ a'' b'' c'' d'', a' ≤ a'' → a'' ≤ b'' → b'' ≤ b' → c' ≤ c'' → c'' ≤ d'' →
          d'' ≤ d' → (∀ q ∈ rectBoundary a'' b'' c'' d'', h q ≠ 0) →
          ¬ (p.1 ∈ Ioo a'' b'' ∧ p.2 ∈ Ioo c'' d'') →
          HasBoundaryParity h S a'' b'' c'' d'' := by
        intro a'' b'' c'' d'' h1 h2 h3 h4 h5 h6 h7 hnot
        have hlt : (S.filter fun q => q.1 ∈ Ioo a'' b'' ∧ q.2 ∈ Ioo c'' d'').card < T.card := by
          refine Finset.card_lt_card ⟨fun q hq => ?_, fun hcon => hnot ?_⟩
          · obtain ⟨hqS, hq1, hq2⟩ := Finset.mem_filter.1 hq
            exact Finset.mem_filter.2 ⟨hqS, Ioo_subset_Ioo h1 h3 hq1, Ioo_subset_Ioo h4 h6 hq2⟩
          · exact (Finset.mem_filter.1 (hcon hp)).2
        exact ih _ (hlt.trans_le hcard) a'' b'' c'' d'' (ha.trans h1) h2 (h3.trans hb)
          (hc.trans h4) h5 (h6.trans hd') h7 le_rfl
      have hI : ∀ {u v : ℝ}, a' ≤ u → v ≤ b' → ∀ {q : ℝ × ℝ}, q.1 ∈ Icc u v → q.1 ∈ Icc a' b' :=
        fun hu hv _ hq => ⟨hu.trans hq.1, hq.2.trans hv⟩
      have hJ : ∀ {u v : ℝ}, c' ≤ u → v ≤ d' → ∀ {q : ℝ × ℝ}, q.2 ∈ Icc u v → q.2 ∈ Icc c' d' :=
        fun hu hv _ hq => ⟨hu.trans hq.1, hq.2.trans hv⟩
      obtain ⟨kl, hkl, hkl'⟩ := smaller a' (p.1 - ε) c' d' le_rfl hεa.le
          ((le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le).trans hεb.le) le_rfl
        hcd' le_rfl (fun q ⟨⟨h1, h2⟩, hor⟩ => hfree q ⟨hI le_rfl (by linarith) h1, h2⟩ (by tauto))
        (fun hh' => absurd hh'.1.2 ((sub_le_self _ hεpos.le).not_gt))
      obtain ⟨kr, hkr, hkr'⟩ := smaller (p.1 + ε) b' c' d' (by linarith) hεb.le le_rfl le_rfl
        hcd' le_rfl (fun q ⟨⟨h1, h2⟩, hor⟩ => hfree q ⟨hI (by linarith) le_rfl h1, h2⟩ (by tauto))
        (fun hh' => absurd hh'.1.1 ((le_add_of_nonneg_right hεpos.le).not_gt))
      obtain ⟨kb, hkb, hkb'⟩ := smaller (p.1 - ε) (p.1 + ε) c' (p.2 - ε) hεa.le
          (le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le)
        hεb.le le_rfl hεc.le
            ((le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le).trans hεd.le)
        (fun q ⟨⟨h1, h2⟩, hor⟩ => hfree q ⟨hI hεa.le hεb.le h1, hJ le_rfl
            ((le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le).trans hεd.le) h2⟩
          (by tauto))
        (fun hh' => absurd hh'.2.2 ((sub_le_self _ hεpos.le).not_gt))
      obtain ⟨kt, hkt, hkt'⟩ := smaller (p.1 - ε) (p.1 + ε) (p.2 + ε) d' hεa.le
          (le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le)
        hεb.le (le_add_of_le_of_nonneg (hεc.le.trans (sub_le_self _ hεpos.le)) hεpos.le) hεd.le
            le_rfl
        (fun q ⟨⟨h1, h2⟩, hor⟩ => hfree q ⟨hI hεa.le hεb.le h1, hJ
            (le_add_of_le_of_nonneg (hεc.le.trans (sub_le_self _ hεpos.le)) hεpos.le) le_rfl h2⟩
          (by tauto))
        (fun hh' => absurd hh'.2.1 ((le_add_of_nonneg_right hεpos.le).not_gt))
      obtain ⟨n, hn⟩ := hsq ε ⟨hεpos, hεle⟩
      have hmid : rectParity S (p.1 - ε) (p.1 + ε) (p.2 - ε) (p.2 + ε) = 1 := by
        have : (S.filter fun q => q.1 ∈ Ioo (p.1 - ε) (p.1 + ε) ∧
            q.2 ∈ Ioo (p.2 - ε) (p.2 + ε)) = {p} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_singleton, mem_Ioo]
          constructor
          · rintro ⟨hq, ⟨h1, h2⟩, h3, h4⟩
            obtain ⟨e1, e2⟩ := hεS q hq
            refine Prod.ext (e1.resolve_right ?_) (e2.resolve_right ?_) <;> rw [not_lt, abs_le] <;>
              constructor <;> linarith
          · rintro rfl
            exact ⟨hpS, ⟨sub_lt_self _ hεpos, lt_add_of_pos_right _ hεpos⟩, sub_lt_self _ hεpos,
                lt_add_of_pos_right _
                hεpos⟩
        rw [rectParity, this]; simp
      refine ⟨kl + (kb + (2 * n + 1) + kt) + kr, ?_, ?_⟩
      · rw [← boundaryIncrement_split_fst hεa.le (by linarith) hcd' (hh.mono hsub) hbd,
          ← boundaryIncrement_split_fst (a := p.1 - ε) (m := p.1 + ε) (b := b')
              (le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le)
            hεb.le hcd' (hh.mono ((prod_mono (Icc_subset_Icc hεa.le le_rfl) Subset.rfl).trans hsub))
            (fun q ⟨⟨h1, h2⟩, hor⟩ => hfree q ⟨hI hεa.le le_rfl h1, h2⟩ (by tauto)),
          ← boundaryIncrement_split_snd (c := c') (m := p.2 - ε) (d := d') hεc.le
              ((le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le).trans hεd.le)
            (by linarith)
            (hh.mono ((prod_mono (Icc_subset_Icc hεa.le hεb.le) Subset.rfl).trans hsub))
            (fun q ⟨⟨h1, h2⟩, hor⟩ => hfree q ⟨hI hεa.le hεb.le h1, h2⟩ (by tauto)),
          ← boundaryIncrement_split_snd (c := p.2 - ε) (m := p.2 + ε) (d := d')
              (le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le)
            hεd.le (by linarith)
            (hh.mono ((prod_mono (Icc_subset_Icc hεa.le hεb.le)
              (Icc_subset_Icc hεc.le le_rfl)).trans hsub))
            (fun q ⟨⟨h1, h2⟩, hor⟩ => hfree q ⟨hI hεa.le hεb.le h1, hJ hεc.le le_rfl h2⟩
              (by tauto)),
          hkl, hkr, hkb, hkt, hn]
        push_cast
        ring
      · rw [← rectParity_split_fst (a := a') (m := p.1 - ε) (b := b') S hεa.le
          ((le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le).trans hεb.le)
            fun q hq => (hline q hq).1,
          ← rectParity_split_fst (a := p.1 - ε) (m := p.1 + ε) (b := b') S
              (le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le) hεb.le
            fun q hq => (hline q hq).2.1,
          ← rectParity_split_snd (c := c') (m := p.2 - ε) (d := d') (a := p.1 - ε) S hεc.le
            ((le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le).trans hεd.le) fun q hq =>
                (hline q hq).2.2.1,
          ← rectParity_split_snd (c := p.2 - ε) (m := p.2 + ε) (d := d') (a := p.1 - ε) S
            (le_add_of_le_of_nonneg (sub_le_self _ hεpos.le) hεpos.le) hεd.le fun q hq =>
                (hline q hq).2.2.2,
          hmid]
        push_cast [hkl', hkr', hkb', hkt']
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2]
        ring

end Complex
