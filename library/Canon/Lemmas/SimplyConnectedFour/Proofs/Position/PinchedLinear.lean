/-
The linear model of a pinched parallel at a crossing.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.MeridianValue
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The linear model of a pinched parallel

Let `τ` be a change of plane coordinates at a crossing: it takes `(u, 0)` to `(z₀, 0)` and the
first axis to the second to first order.  The points `(x, w)` with `‖w‖` at most a small multiple
of `‖x - u‖` go off the axis `ℂ × 0`, and a small circle of them at a height proportional to the
radius is joined, off both axes, to the linear image of the circle in the fibre over a point
close to `z₀`.

## Main results

* `SimplyConnectedFour.exists_pinched_bound`: the estimates.
-/

open Set Filter Topology Metric

noncomputable section

namespace SimplyConnectedFour

/-- **The straight homotopy of a pinched circle to its linear part** stays off the two axes and
close to their intersection. -/
theorem exists_pinched_bound {τ : ℂ × ℂ → ℂ × ℂ} {T : ℂ × ℂ →L[ℝ] ℂ × ℂ} {u z₀ : ℂ}
    (hd : HasFDerivAt τ T (u, 0)) (hτ0 : τ (u, 0) = (z₀, 0)) (hT1 : ∀ a, (T (a, 0)).1 = 0)
    {D : ℂ →L[ℝ] ℂ} (hD : ∀ a, (T (a, 0)).2 = D a) (hDdet : D.det ≠ 0)
    (he₁ : (T (0, 1)).1 ≠ 0) :
    ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∃ η > 0,
      (∀ x w : ℂ, ‖x - u‖ < η → w ≠ 0 → ‖w‖ ≤ δ₀ * ‖x - u‖ → (τ (x, w)).2 ≠ 0) ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ h : ℂ → ℝ, Continuous h → 0 < h u → h u ≤ 1 → ∀ θ > 0,
        ∀ᶠ r : ℝ in 𝓝[>] 0, ‖(δ * (r * h u)) • (T (0, 1)).1‖ < θ ∧
          (∀ w : ℂ, ‖w‖ ≤ r → ‖D w‖ < θ) ∧
          (∀ t, ‖(((r : ℂ) * turn t, ((δ * (r * h (u + (r : ℂ) * turn t)) : ℝ) : ℂ)) :
            ℂ × ℂ)‖ < θ) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
            let p := (1 - s) • τ (u + (r : ℂ) * turn t,
                ((δ * (r * h (u + (r : ℂ) * turn t)) : ℝ) : ℂ)) +
              s • ((z₀ + (δ * (r * h u)) • (T (0, 1)).1, D ((r : ℂ) * turn t)) : ℂ × ℂ)
            ‖p - (z₀, 0)‖ < θ ∧ p.1 ≠ z₀ ∧ p.2 ≠ 0 := by
  set e₁ : ℂ := (T (0, 1)).1
  obtain ⟨K, hK, hKD⟩ : ∃ K > 0, ∀ a, ‖a‖ ≤ K * ‖D a‖ := by
    obtain ⟨K, hK, hKa⟩ := (D : ℂ →ₗ[ℝ] ℂ).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 fun a b hab => (LinearMap.equivOfDetNeZero _ hDdet).injective hab)
    exact ⟨K, by exact_mod_cast hK, fun a => hKa.le_mul_norm (map_zero _) a⟩
  -- a small height
  set δ₀ : ℝ := min 1 (1 / (4 * K * (‖T‖ + 1)))
  have hδ₀ : 0 < δ₀ := lt_min one_pos (by positivity)
  have hTbd : ∀ b : ℂ, ‖(T (0, b)).2‖ ≤ ‖T‖ * ‖b‖ := fun b =>
    (le_trans (norm_snd_le _) (T.le_opNorm _)).trans (le_of_eq (by simp [Prod.norm_def]))
  have hTsplit : ∀ a b, (T (a, b)).2 = D a + (T (0, b)).2 := fun a b => by
    rw [show ((a, b) : ℂ × ℂ) = (a, 0) + (0, b) by simp, map_add, Prod.snd_add, hD]
  have hT1' : ∀ (a : ℂ) (b : ℝ), (T (a, (b : ℂ))).1 = b • e₁ := fun a b => by
    rw [show ((a, (b : ℂ)) : ℂ × ℂ) = (a, 0) + b • ((0, 1) : ℂ × ℂ) by simp,
      map_add, map_smul, Prod.fst_add, hT1, zero_add]
    rfl
  have hκpos : 0 < 1 / (4 * K) := by positivity
  obtain ⟨η, hη, hlin⟩ : ∃ η > 0, ∀ y : ℂ × ℂ, ‖y‖ < η →
      ‖τ ((u, 0) + y) - τ (u, 0) - T y‖ ≤ 1 / (4 * K) * ‖y‖ := by
    have h := hd.isLittleO.def hκpos
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨η, hη, fun y hy => ?_⟩
    have := hball (y := (u, 0) + y) (by simpa [dist_eq_norm] using hy)
    simpa using this
  have hsnd : ∀ a b : ℂ, ‖b‖ ≤ δ₀ * ‖a‖ → a ≠ 0 →
      1 / (2 * K) * ‖a‖ < ‖(T (a, b)).2‖ := fun a b hb ha => by
    rw [hTsplit]
    have h1 : ‖a‖ / K ≤ ‖D a‖ := by rw [div_le_iff₀ hK, mul_comm]; exact hKD a
    have h2 : ‖(T (0, b)).2‖ ≤ 1 / (4 * K) * ‖a‖ := by
      refine (hTbd b).trans ?_
      have h3 : ‖T‖ * ‖b‖ ≤ ‖T‖ * (1 / (4 * K * (‖T‖ + 1)) * ‖a‖) :=
        mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (norm_nonneg _))) (norm_nonneg _)
      refine h3.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg T, mul_pos hK hK]
    have h4 := norm_sub_le_norm_add (D a) (T (0, b)).2
    have hap : 0 < ‖a‖ / K := div_pos (norm_pos_iff.2 ha) hK
    have h5 : ‖a‖ / K - 1 / (4 * K) * ‖a‖ = 3 / 4 * (‖a‖ / K) := by field_simp; ring
    have h6 : 1 / (2 * K) * ‖a‖ = 1 / 2 * (‖a‖ / K) := by field_simp
    linarith
  refine ⟨δ₀, hδ₀, min_le_left _ _, η, hη, fun x w hx hw hwx h0 => ?_, fun δ hδ hδ' h hh hpos
    hle θ hθ => ?_⟩
  · have ha : x - u ≠ 0 := fun h => hw (by simpa [h] using hwx)
    have hn : ‖((x - u, w) : ℂ × ℂ)‖ = ‖x - u‖ := by
      rw [Prod.norm_def, max_eq_left (hwx.trans (mul_le_of_le_one_left (norm_nonneg _)
        (min_le_left _ _)))]
    have he := hlin (x - u, w) (by rwa [hn])
    simp only [Prod.mk_add_mk, add_sub_cancel, zero_add, hn, hτ0] at he
    have h1 := (norm_snd_le _).trans he
    simp only [Prod.snd_sub, h0, zero_sub, sub_zero, norm_neg] at h1
    have h2 := hsnd _ _ hwx ha
    have h3 : (1 / (4 * K)) * ‖x - u‖ ≤ 1 / (2 * K) * ‖x - u‖ :=
      mul_le_mul_of_nonneg_right (by gcongr; linarith) (norm_nonneg _)
    linarith
  set k := h u
  -- both ends of the homotopy are close to their linear parts
  have hgap : 0 < δ * k * ‖e₁‖ := by positivity
  obtain ⟨ξ, hξ, hξ'⟩ : ∃ ξ > 0, ξ < δ * k * ‖e₁‖ ∧ ξ < 1 / (4 * K) := by
    refine ⟨min (δ * k * ‖e₁‖) (1 / (4 * K)) / 2, by positivity, ?_, ?_⟩
    · linarith [min_le_left (δ * k * ‖e₁‖) (1 / (4 * K))]
    · linarith [min_le_right (δ * k * ‖e₁‖) (1 / (4 * K))]
  obtain ⟨r₁, hr₁, hsmall⟩ : ∃ r₁ > 0, ∀ r : ℝ, 0 < r → r < r₁ → ∀ t,
      0 < h (u + (r : ℂ) * turn t) ∧ h (u + (r : ℂ) * turn t) < 2 ∧
      ‖τ (u + (r : ℂ) * turn t, ((δ * (r * h (u + (r : ℂ) * turn t)) : ℝ) : ℂ)) -
        ((z₀, 0) + T ((r : ℂ) * turn t, ((δ * (r * k) : ℝ) : ℂ)))‖ ≤ ξ * r := by
    have hξ2 : 0 < ξ / 4 := by positivity
    have h1 := hd.isLittleO.def hξ2
    obtain ⟨a, ha, hal⟩ := Metric.eventually_nhds_iff.1 h1
    have hev : ∀ᶠ x in 𝓝 u, 0 < h x ∧ h x < 2 ∧ (δ * ‖T‖) * |h x - k| < ξ / 2 :=
      (hh.continuousAt.eventually_const_lt hpos).and
        ((hh.continuousAt.eventually_lt_const (lt_of_le_of_lt hle one_lt_two)).and
          ((((hh.sub continuous_const).abs).const_mul _).continuousAt.eventually_lt_const
            (by simp; positivity)))
    obtain ⟨b, hb, hbl⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (a / 2) b, lt_min (half_pos ha) hb, fun r hr hrr t => ?_⟩
    have hnt : ‖(r : ℂ) * turn t‖ = r := by
      rw [norm_mul, norm_turn, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    obtain ⟨hp1, hp2, hp3⟩ := hbl (y := u + r * turn t) (by
      rw [dist_eq_norm, add_sub_cancel_left, hnt]; exact hrr.trans_le (min_le_right _ _))
    refine ⟨hp1, hp2, ?_⟩
    set hv := h (u + r * turn t)
    have hw : ‖((δ * (r * hv) : ℝ) : ℂ)‖ ≤ 2 * r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : δ ≤ 1 := hδ'.trans (min_le_left _ _)
      nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hr.le hp1.le),
        mul_lt_mul_of_pos_left hp2 hr]
    have hy : ‖(((r : ℂ) * turn t, ((δ * (r * hv) : ℝ) : ℂ)) : ℂ × ℂ)‖ ≤ 2 * r := by
      rw [Prod.norm_def, hnt]; exact max_le (by linarith) hw
    have he := hal (y := (u, 0) + ((r : ℂ) * turn t, ((δ * (r * hv) : ℝ) : ℂ))) (by
      rw [dist_eq_norm, add_sub_cancel_left]
      linarith [hrr.trans_le (min_le_left (a / 2) b)])
    rw [add_sub_cancel_left] at he
    simp only [hτ0, Prod.mk_add_mk, zero_add] at he
    have hsplit : T ((r : ℂ) * turn t, ((δ * (r * hv) : ℝ) : ℂ)) -
        T ((r : ℂ) * turn t, ((δ * (r * k) : ℝ) : ℂ)) = (δ * (r * (hv - k))) • T (0, 1) := by
      rw [← map_sub, ← map_smul]
      congr 1
      simp [Prod.ext_iff]
      ring
    set v := τ (u + r * turn t, ((δ * (r * hv) : ℝ) : ℂ))
    calc ‖v - ((z₀, 0) + T ((r : ℂ) * turn t, ((δ * (r * k) : ℝ) : ℂ)))‖
        = ‖(v - (z₀, 0) - T ((r : ℂ) * turn t, ((δ * (r * hv) : ℝ) : ℂ))) +
            (δ * (r * (hv - k))) • T (0, 1)‖ := by rw [← hsplit]; congr 1; abel
      _ ≤ ξ / 4 * (2 * r) + |δ * (r * (hv - k))| * ‖T‖ := by
          refine (norm_add_le _ _).trans (add_le_add (he.trans
            (mul_le_mul_of_nonneg_left hy hξ2.le)) ?_)
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans ?_) (abs_nonneg _)
          simp [Prod.norm_def]
      _ ≤ ξ * r := by
          rw [abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos hr]
          nlinarith
  obtain ⟨L, hL, hLb⟩ : ∃ L > 0, ∀ y : ℂ × ℂ, ‖T y‖ ≤ L * ‖y‖ :=
    ⟨‖T‖ + 1, by positivity, fun y => (T.le_opNorm y).trans (by nlinarith [norm_nonneg y])⟩
  have hrad : 0 < min (min r₁ (θ / 2)) (θ / (L + ξ + 1 / (4 * K))) :=
    lt_min (lt_min hr₁ (half_pos hθ)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hrad] with r hr
  obtain ⟨hr0, hrr⟩ := hr
  have hrθ : r * (L + ξ + 1 / (4 * K)) < θ := by
    rw [← lt_div_iff₀ (by positivity)]
    exact hrr.trans_le (min_le_right _ _)
  have hrr₁ : r < r₁ := hrr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrη : r < θ / 2 := hrr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := hδ'.trans (min_le_left _ _)
  have hlem : r * L < θ := by nlinarith [mul_pos hr0 hξ, mul_pos hr0 hκpos]
  refine ⟨?_, fun w hw => ?_, fun t => ?_, fun s hs t => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine lt_of_le_of_lt (mul_le_mul ((mul_le_of_le_one_left (by positivity) hδ1).trans
      (mul_le_of_le_one_right hr0.le hle)) (((norm_fst_le _).trans (hLb _)).trans_eq
        (by simp [Prod.norm_def])) (norm_nonneg _) hr0.le) hlem
  · rw [← hD]
    refine lt_of_le_of_lt ((norm_snd_le _).trans (hLb _)) (lt_of_le_of_lt ?_ hlem)
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), mul_comm r]
    exact mul_le_mul_of_nonneg_left hw hL.le
  · obtain ⟨h1, h2, -⟩ := hsmall r hr0 hrr₁ t
    rw [Prod.norm_def, norm_mul, norm_turn, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (by positivity)]
    refine max_lt (by linarith) ?_
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hr0.le h1.le),
      mul_lt_mul_of_pos_left h2 hr0]
  · obtain ⟨hs0, hs1⟩ := hs
    intro p
    obtain ⟨-, -, he⟩ := hsmall r hr0 hrr₁ t
    set v := τ (u + r * turn t, ((δ * (r * h (u + r * turn t)) : ℝ) : ℂ))
    set b : ℂ := ((δ * (r * k) : ℝ) : ℂ)
    set l := (z₀, (0 : ℂ)) + T (r * turn t, b)
    have hnt : ‖(r : ℂ) * turn t‖ = r := by
      rw [norm_mul, norm_turn, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hbn : ‖b‖ ≤ δ₀ * r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul hδ' (mul_le_of_le_one_right hr0.le hle) (by positivity) hδ₀.le
    have hl1 : l.1 = z₀ + (δ * (r * k)) • e₁ := by
      show z₀ + (T (_, b)).1 = _
      rw [hT1']
    have hPl : p - l = (1 - s) • (v - l) + s • (0, -(T (0, b)).2) := by
      have h2 : l.2 = D (r * turn t) + (T (0, b)).2 := by
        show 0 + (T (_, b)).2 = _
        rw [zero_add, hTsplit]
      have e : ((z₀ + (δ * (r * k)) • e₁, D (r * turn t)) : ℂ × ℂ) = l + (0, -(T (0, b)).2) :=
        Prod.ext (by simp [hl1]) (by simp [h2])
      show (1 - s) • v + s • ((z₀ + (δ * (r * k)) • e₁, D (r * turn t)) : ℂ × ℂ) - l = _
      rw [e, smul_add, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
      abel
    have hTb : ‖(T (0, b)).2‖ ≤ 1 / (4 * K) * r := by
      refine (hTbd b).trans ((mul_le_mul_of_nonneg_left hbn (norm_nonneg _)).trans ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hr0.le
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg T, mul_pos hK hK]
    have hz : p - (z₀, 0) = (p - l) + T (r * turn t, b) := by
      simp only [l]; abel
    have hyn : ‖(((r : ℂ) * turn t, b) : ℂ × ℂ)‖ ≤ r := by
      rw [Prod.norm_def, hnt]
      exact max_le le_rfl (hbn.trans (mul_le_of_le_one_left hr0.le (min_le_left _ _)))
    have hfst : ‖(p - l).1‖ ≤ ξ * r := by
      rw [hPl, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_zero, add_zero, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 hs1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans ((norm_fst_le _).trans he)
    have hsnd' : ‖(p - l).2‖ ≤ (1 - s) * (ξ * r) + s * (1 / (4 * K) * r) := by
      rw [hPl, Prod.snd_add, Prod.smul_snd, Prod.smul_snd]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
      · rw [abs_of_nonneg (sub_nonneg.2 hs1)]
        exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans he) (sub_nonneg.2 hs1)
      · rw [abs_of_nonneg hs0, norm_neg]
        exact mul_le_mul_of_nonneg_left hTb hs0
    have hsnd'' : ‖(p - l).2‖ ≤ 1 / (4 * K) * r := hsnd'.trans (by
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ'.2.le hr0.le)
        (sub_nonneg.2 hs1)])
    refine ⟨?_, fun h0 => ?_, fun h0 => ?_⟩
    · rw [hz]
      calc ‖(p - l) + T (r * turn t, b)‖ ≤ ‖p - l‖ + L * r :=
            (norm_add_le _ _).trans (add_le_add le_rfl
              ((hLb _).trans (mul_le_mul_of_nonneg_left hyn hL.le)))
        _ ≤ (ξ * r + 1 / (4 * K) * r) + L * r := by
            refine add_le_add ?_ le_rfl
            rw [Prod.norm_def]
            exact max_le (hfst.trans (le_add_of_nonneg_right (by positivity)))
              (hsnd''.trans (le_add_of_nonneg_left (by positivity)))
        _ < θ := by linarith
    · have h1 : ((δ * (r * k) : ℝ) : ℝ) • e₁ = -((p - l).1) := by
        simp only [Prod.fst_sub, h0, hl1]; abel
      have h2 := congrArg norm h1
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
      nlinarith [mul_lt_mul_of_pos_right hξ'.1 hr0]
    · have h1 : (T (r * turn t, b)).2 = -((p - l).2) := by
        simp only [Prod.snd_sub, h0, l, Prod.snd_add, zero_add]; abel
      have h2 := hsnd _ _ (hbn.trans_eq (by rw [hnt])) (norm_pos_iff.1 (by rw [hnt]; exact hr0))
      rw [h1, norm_neg, hnt] at h2
      have h3 : (1 / (4 * K)) * r ≤ 1 / (2 * K) * r :=
        mul_le_mul_of_nonneg_right (by gcongr; linarith) hr0.le
      linarith

end SimplyConnectedFour
