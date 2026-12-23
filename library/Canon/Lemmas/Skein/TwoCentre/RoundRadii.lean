/-
Round circles about a centre in the oval chart.
-/
import Canon.Lemmas.Skein.TwoCentre.Charts
import Canon.Lemmas.Skein.ZeroRadius

/-!
# Round circles about a centre in the oval chart

The oval chart `Skein.TwoCentre.ovalChart m f e` about the centre `m + e f` sends `(s, R)` to
the point `m + e W` with `W ^ 2 = f ^ 2 + R exp (2πis)` and `re W > 0`.  The product of the
distances of `W` from `f` and from `-f` is `R`, and along every curve of constant angle the
distance of `W` from `f` increases: the derivative of `|W - f| ^ 2` in `R` is
`|W - f| ^ 2 (|W| ^ 2 + f re W) / (R |W| ^ 2)`.

Hence for `0 < r < f` the closed disc of radius `r` about the centre is, in the chart, the
region below a curve `R = D s`, where `D` is smooth of period `1`.

## Main statements

* `Skein.TwoCentre.norm_sub_mul_norm_add`: the product of the two distances.
* `Skein.TwoCentre.exists_hasDerivAt_sq_norm_ovalChart_sub`: the distance from the centre
  increases along the curves of constant angle.
* `Skein.TwoCentre.exists_roundRadius`: the radius `D` of a round disc in the oval chart.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

open Skein.CircleBand Skein.PlanarAnnuli

variable {m : ℂ} {f r R s : ℝ} {W c : ℂ}

/-- The product of the distances from `f` and from `-f` of a square root of `f ^ 2 + R c`, for
a point `c` of the unit circle and `R ≥ 0`, is `R`. -/
theorem norm_sub_mul_norm_add (hsq : W ^ 2 = (f : ℂ) ^ 2 + R * c) (hc : ‖c‖ = 1) (hR : 0 ≤ R) :
    ‖W - f‖ * ‖W + f‖ = R := by
  have h : (W - f) * (W + f) = R * c := by linear_combination hsq
  rw [← norm_mul, h, norm_mul, hc, mul_one, Complex.norm_real, Real.norm_of_nonneg hR]

/-- A square root `W` of `f ^ 2 + R c` with non-negative real part, for `f ≥ 0` and
`0 ≤ R ≤ r ^ 2`, lies in the closed disc of radius `r` about `f`. -/
theorem norm_sub_le_of_le_sq (hsq : W ^ 2 = (f : ℂ) ^ 2 + R * c) (hc : ‖c‖ = 1) (hR : 0 ≤ R)
    (hf : 0 ≤ f) (hW : 0 ≤ W.re) (hr : 0 ≤ r) (h : R ≤ r ^ 2) : ‖W - f‖ ≤ r := by
  have h1 : ‖W - f‖ ≤ ‖W + f‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [mul_nonneg hW hf]
  have h2 := norm_sub_mul_norm_add hsq hc hR
  refine (sq_le_sq₀ (norm_nonneg _) hr).1 ?_
  nlinarith [norm_nonneg (W - f)]

/-- A square root `W` of `f ^ 2 + R c`, for `f ≥ 0` and `R ≥ r (2 f + r)`, lies outside the
open disc of radius `r` about `f`. -/
theorem le_norm_sub_of_mul_le (hsq : W ^ 2 = (f : ℂ) ^ 2 + R * c) (hc : ‖c‖ = 1) (hf : 0 ≤ f)
    (hr : 0 ≤ r) (h : r * (2 * f + r) ≤ R) : r ≤ ‖W - f‖ := by
  have hR : 0 ≤ R := le_trans (by positivity) h
  have h1 : ‖W + f‖ ≤ ‖W - f‖ + 2 * f := by
    have h3 : W + f = W - f + ((2 * f : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 := norm_sub_mul_norm_add hsq hc hR
  by_contra hlt
  nlinarith [norm_nonneg (W - f), not_le.1 hlt]

/-- **Along a curve of constant angle of the oval chart the distance from the centre
increases**: the square of the distance has a positive derivative in the radius. -/
theorem exists_hasDerivAt_sq_norm_ovalChart_sub (m : ℂ) (hf : 0 < f) (hR : 0 < R)
    (h : (f : ℂ) ^ 2 + R * curve s ∈ Complex.slitPlane) :
    ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun R' : ℝ => ‖ovalChart m f 1 (s, R') - (m + f)‖ ^ 2) d R := by
  have he : (1 : ℝ) ^ 2 = 1 := one_pow 2
  obtain ⟨hx, hy⟩ := hasDerivAt_re_im_ovalChart m he hR.ne' h
  have hsq := ovalChart_sub_sq m f he (s, R)
  have hre : 0 < (ovalChart m f 1 (s, R) - m).re := by
    simpa using re_ovalChart_sub_pos m he h
  have hfun : (fun R' : ℝ => ‖ovalChart m f 1 (s, R') - (m + f)‖ ^ 2) = fun R' : ℝ =>
      ((ovalChart m f 1 (s, R') - m).re - f) ^ 2 + (ovalChart m f 1 (s, R') - m).im ^ 2 := by
    funext R'
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hfun]
  refine ⟨_, ?_, ((hx.sub_const f).pow 2).add (hy.pow 2)⟩
  generalize ovalChart m f 1 (s, R) - m = W at hsq hre
  have hprod := norm_sub_mul_norm_add hsq (norm_curve s) hR.le
  have hn : 0 < W.re * W.re + W.im * W.im := by nlinarith [mul_self_nonneg W.im]
  have hdist : 0 < (W.re - f) ^ 2 + W.im ^ 2 := by
    have h1 : 0 < ‖W - f‖ := (norm_nonneg _).lt_of_ne' fun h0 => by
      rw [h0, zero_mul] at hprod
      exact hR.ne hprod
    have h2 : ‖W - f‖ ^ 2 = (W.re - f) ^ 2 + W.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [← h2]
    positivity
  have key : (2 : ℕ) * (W.re - f) ^ (2 - 1) *
        (W.re * (1 - f ^ 2 / Complex.normSq W) / (2 * R)) +
      (2 : ℕ) * W.im ^ (2 - 1) * (W.im * (1 + f ^ 2 / Complex.normSq W) / (2 * R)) =
      ((W.re - f) ^ 2 + W.im ^ 2) * (W.re * W.re + W.im * W.im + f * W.re) /
        (R * (W.re * W.re + W.im * W.im)) := by
    rw [Complex.normSq_apply]
    push_cast
    field_simp
    ring
  rw [key]
  exact div_pos (mul_pos hdist (by positivity)) (mul_pos hR hn)

/-- **Round circles about a centre in the oval chart.**  For `0 < r < f` the closed disc of
radius `r` about the centre `m + e f` is, in the oval chart of that centre, the region below a
curve `R = D s`, for a smooth positive function `D` of period `1`, and the open disc is the
region strictly below it.  The same `D` serves both centres. -/
theorem exists_roundRadius {f r : ℝ} (hr : 0 < r) (hrf : r < f) (m : ℂ) :
    ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧ (∀ s, D (s + 1) = D s) ∧ (∀ s, 0 < D s) ∧
      (∀ s, curve s = -1 → D s < f ^ 2) ∧
      ∀ e : ℝ, e ^ 2 = 1 → ∀ s R : ℝ, 0 < R → (curve s = -1 → R < f ^ 2) →
        (‖ovalChart m f e (s, R) - (m + e * f)‖ ≤ r ↔ R ≤ D s) ∧
        (‖ovalChart m f e (s, R) - (m + e * f)‖ < r ↔ R < D s) := by
  have hf : 0 < f := hr.trans hrf
  have he : (1 : ℝ) ^ 2 = 1 := one_pow 2
  set Z : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ (curve p.1 = -1 → p.2 < f ^ 2)} with hZdef
  set G : ℝ × ℝ → ℝ := fun p => ‖ovalChart m f 1 p - (m + f)‖ ^ 2 - r ^ 2 with hGdef
  have hslit : ∀ s R, (s, R) ∈ Z → (f : ℂ) ^ 2 + R * curve s ∈ Complex.slitPlane :=
    fun s R hp => sq_add_mul_curve_mem_slitPlane hp.1 hp.2
  have hZ : IsOpen Z := by
    have h1 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have h2 : IsOpen {p : ℝ × ℝ | curve p.1 ≠ -1} :=
      isOpen_ne_fun (contDiff_curve.continuous.comp continuous_fst) continuous_const
    have h3 : IsOpen {p : ℝ × ℝ | p.2 < f ^ 2} := isOpen_lt continuous_snd continuous_const
    convert h1.inter (h2.union h3) using 1
    ext p
    simp only [hZdef, mem_ofPred_eq, mem_inter_iff, mem_union, imp_iff_not_or]
  have hmem : ∀ s, (s, r ^ 2) ∈ Z := fun s =>
    ⟨by positivity, fun _ => by nlinarith⟩
  have hG : ∀ p ∈ Z, ContDiffAt ℝ ∞ G p := by
    rintro ⟨s, R⟩ hp
    exact (((contDiffAt_ovalChart m f 1 (hslit s R hp)).sub contDiffAt_const).norm_sq ℝ).sub
      contDiffAt_const
  have hcont : ∀ s R, (s, R) ∈ Z → ContinuousAt (fun R' : ℝ => G (s, R')) R := fun s R hp =>
    ContinuousAt.comp (g := G) (hG _ hp).continuousAt
      (continuousAt_const.prodMk continuousAt_id)
  have hd : ∀ p ∈ Z, 0 < fderiv ℝ G p ((0 : ℝ), (1 : ℝ)) := by
    rintro ⟨s, R⟩ hp
    obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_sq_norm_ovalChart_sub m hf hp.1 (hslit s R hp)
    have h2 : HasDerivAt (fun R' : ℝ => ((s, R') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) R :=
      (hasDerivAt_const R s).prodMk (hasDerivAt_id R)
    have h3 := ((hG (s, R) hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt R h2
    rw [h3.unique (hd.sub_const (r ^ 2))]
    exact hd0
  have hex : ∀ s R, (s, R) ∈ Z → ∃ R', (s, R') ∈ Z ∧ G (s, R') = 0 := by
    intro s R _
    by_cases hc : curve s = -1
    · -- at the angle of the cut the point of the circle is `m + (f - r)`
      refine ⟨r * (2 * f - r), ⟨by nlinarith, fun _ => by nlinarith⟩, ?_⟩
      have h1 : ovalChart m f 1 (s, r * (2 * f - r)) = m + ((f - r : ℝ) : ℂ) := by
        refine ovalChart_eq_of_sq_eq he ?_ ?_
        · rw [hc]
          push_cast
          ring
        · simp only [add_sub_cancel_left, Complex.ofReal_re]
          linarith
      have h2 : m + ((f - r : ℝ) : ℂ) - (m + f) = ((-r : ℝ) : ℂ) := by
        push_cast
        ring
      simp only [hGdef, h1, h2, Complex.norm_real, norm_neg, Real.norm_of_nonneg hr.le, sub_self]
    · -- elsewhere the circle is met between the radii `r ^ 2` and `r (2 f + r)`
      have hfib : ∀ R' ∈ Icc (r ^ 2) (r * (2 * f + r)), (s, R') ∈ Z := fun R' hR' =>
        ⟨lt_of_lt_of_le (by positivity) hR'.1, fun h => absurd h hc⟩
      have hlo : G (s, r ^ 2) ≤ 0 := by
        have h1 := re_ovalChart_sub_pos m he (hslit s _ (hmem s))
        rw [one_mul] at h1
        have h2 := norm_sub_le_of_le_sq (ovalChart_sub_sq m f he (s, r ^ 2)) (norm_curve s)
          (sq_nonneg r) hf.le h1.le hr.le le_rfl
        rw [sub_sub] at h2
        exact sub_nonpos.2 ((sq_le_sq₀ (norm_nonneg _) hr.le).2 h2)
      have hhi : 0 ≤ G (s, r * (2 * f + r)) := by
        have h2 := le_norm_sub_of_mul_le (ovalChart_sub_sq m f he (s, r * (2 * f + r)))
          (norm_curve s) hf.le hr.le le_rfl
        rw [sub_sub] at h2
        exact sub_nonneg.2 ((sq_le_sq₀ hr.le (norm_nonneg _)).2 h2)
      obtain ⟨R', hR', h0⟩ := intermediate_value_Icc (by nlinarith)
        (fun R' hR' => (hcont s R' (hfib R' hR')).continuousWithinAt) ⟨hlo, hhi⟩
      exact ⟨R', hfib R' hR', h0⟩
  obtain ⟨D, hD, hDper, -, hDZ⟩ := exists_radius_of_forall_zero (ρ := fun _ => 0) hZ
    (fun s => ⟨fun x hx y hy z hz => ⟨hx.1.trans_le hz.1, fun h => hz.2.trans_lt (hy.2 h)⟩⟩)
    (fun s R => by simp only [hZdef, mem_ofPred_eq, periodic_curve s])
    isClosed_univ (fun s _ => ⟨r ^ 2, hmem s⟩) contDiff_const (fun _ => rfl) hG hd
    (fun s R _ => by simp only [hGdef, ovalChart_add_one]) hex
    (fun s R _ hs => absurd (mem_univ s) hs)
  refine ⟨D, hD, hDper, fun s => (hDZ s _ (hmem s)).1.1, fun s => (hDZ s _ (hmem s)).1.2,
    fun e he' s R hR hcut => ?_⟩
  have hnorm : ‖ovalChart m f e (s, R) - (m + e * f)‖ = ‖ovalChart m f 1 (s, R) - (m + f)‖ := by
    have h1 : ∀ e' : ℝ, ovalChart m f e' (s, R) - (m + e' * f) =
        e' * (csqrt ((f : ℂ) ^ 2 + R * curve s) - f) := fun e' => by
      simp only [ovalChart]
      ring
    have h2 : ‖(e : ℂ)‖ = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (he'.trans he.symm) with h | h <;> simp [h]
    have h3 := h1 1
    rw [Complex.ofReal_one, one_mul, one_mul] at h3
    rw [h1, norm_mul, h2, one_mul, h3]
  obtain ⟨-, -, h1, h2⟩ := hDZ s R ⟨hR, hcut⟩
  rw [hnorm]
  constructor
  · rw [← h2, hGdef, sub_nonpos, sq_le_sq₀ (norm_nonneg _) hr.le]
  · rw [← not_le, ← not_le, ← h1, hGdef, sub_nonneg, sq_le_sq₀ hr.le (norm_nonneg _)]

end Skein.TwoCentre
