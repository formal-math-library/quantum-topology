/-
A diffeomorphism of the ball that turns the legs of a coupon.
-/
import Canon.Lemmas.Links5.Proofs.CouponBall.Segments
import Canon.Lemmas.Links5.Proofs.CouponBall.Supported
import Canon.Lemmas.Links5.Proofs.CouponBall.Turn
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Turning the legs of a coupon

Near a coupon over an arc of the great circle, with legs on rays to points of the arc, the turn of
`Links5.turn` agrees with a diffeomorphism of the ball.

## Main definitions and results

* `Links5.coneFigure A P`: the coupon and its legs in cone coordinates.
* `Links5.exists_turning`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Canon.SpherePlane Real

noncomputable section

namespace Links5

open Canon (IsOrientationPreserving standardOrientation)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A coupon over the part `A` of the great circle, between the distances `1 / 4` and `1 / 2`, with
legs from there to the unit sphere over the points of `P`, in cone coordinates. -/
def coneFigure (A P : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (fun q : ℝ × ℝ => (!₂[q.1, 0], q.2)) '' (A ×ˢ Icc (-log 4) (-log 2) ∪ P ×ˢ Icc (-log 2) 0)

variable {x m g : ℝ → ℝ}

theorem deriv_slopePlace_pos (hx : ContDiff ℝ ∞ x) (hx' : ∀ a, 0 < deriv x a) (a : ℝ) :
    0 < deriv (fun a => slopePlace (x a)) a := by
  have hs := sqrt_one_add_sq_pos (x a)
  have h : HasDerivAt (fun a => slopePlace (x a)) _ a :=
    (hasDerivAt_slopePlace (x a)).comp a (hx.differentiable (by simp) a).hasDerivAt
  rw [h.deriv]
  exact mul_pos (by positivity) (hx' a)

/-- The height in the turned figure grows with the distance. -/
theorem turnedHeight_lt {h k : ℝ} (hhk : h < k) (hk : k ≤ 0) (q : ℝ) :
    -depth h / (1 + q ^ 2 + 4 * depth h) < -depth k / (1 + q ^ 2 + 4 * depth k) := by
  have h1 := depth_denominator_pos (mem_nearUnit (hhk.le.trans hk)) q
  have h2 := depth_denominator_pos (mem_nearUnit hk) q
  have h3 : depth k < depth h := by
    have := Real.exp_lt_exp.2 (show 4 * h < 4 * k by linarith)
    rw [depth, depth]
    linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [sq_nonneg q]

/-- A segment from the identity to an increasing function consists of increasing functions. -/
theorem strictMono_segment {f : ℝ → ℝ} (hf : StrictMono f) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono fun a => (1 - s) * a + s * f a := fun a b hab => by
  rcases hs.1.eq_or_lt with rfl | h0
  · simpa using hab
  · have h1 := mul_lt_mul_of_pos_left (hf hab) h0
    have h2 := mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 hs.2)
    show (1 - s) * a + s * f a < (1 - s) * b + s * f b
    linarith

/-- **Turning the legs.**  Near a coupon with legs the turn agrees with a diffeomorphism of space
which keeps the orientation and the unit ball and rests near the south pole. -/
theorem exists_turning (hx : ContDiff ℝ ∞ x) (hm : ContDiff ℝ ∞ m) (hg : ContDiff ℝ ∞ g)
    (hx' : ∀ a, 0 < deriv x a) {A P : Set ℝ} (hA : IsCompact A) (hP : IsCompact P)
    (hgP : ∀ a ∈ P, g a = 0) (hgm : ∀ a ∈ P, 0 < m a * deriv g a) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Ψ ∧
      (∀ v, ‖Ψ v‖ ≤ 1 ↔ ‖v‖ ≤ 1) ∧ (∀ v, ‖Ψ v‖ = 1 ↔ ‖v‖ = 1) ∧
      (∀ᶠ v in 𝓝 (EuclideanSpace.single 2 (-1)), Ψ v = v) ∧
      ∀ᶠ q in 𝓝ˢ (coneFigure A P), Ψ (cone q) = cone (turn x m g q) := by
  have hlog2 : -log 2 ≤ -(1 / 2) := by linarith [Real.log_two_gt_d9]
  -- the points of the figure
  have hK : ∀ y ∈ coneFigure A P, ∃ a h, y = (!₂[a, 0], h) ∧ h ≤ 0 ∧
      (turnShare h = 0 ∧ deriv turnShare h = 0 ∨ g a = 0 ∧ 0 < m a * deriv g a) := by
    rintro _ ⟨⟨a, h⟩, ⟨-, hh⟩ | ⟨ha, hh⟩, rfl⟩
    · have h1 : h ≤ -(1 / 2) := hh.2.trans hlog2
      exact ⟨a, h, rfl, by linarith, Or.inl ⟨turnShare_eq_zero h1, deriv_turnShare_eq_zero h1⟩⟩
    · exact ⟨a, h, rfl, hh.2, Or.inr ⟨hgP a ha, hgm a ha⟩⟩
  have hKc : IsCompact (coneFigure A P) :=
    ((hA.prod isCompact_Icc).union (hP.prod isCompact_Icc)).image (by fun_prop)
  have hW : IsOpen {p : E2 × ℝ | p.2 ∈ nearUnit} :=
    (isOpen_lt (by fun_prop) continuous_const).preimage continuous_snd
  have hKW : coneFigure A P ⊆ {p | p.2 ∈ nearUnit} := fun y hy => by
    obtain ⟨a, h, rfl, hh, -⟩ := hK y hy
    exact mem_nearUnit hh
  have hsp : StrictMono fun a => slopePlace (x a) :=
    strictMono_of_deriv_pos (deriv_slopePlace_pos hx hx')
  -- the values of the segments on the figure
  have hval : ∀ (s a h : ℝ), (turnShare h = 0 ∧ deriv turnShare h = 0 ∨ g a = 0 ∧
      0 < m a * deriv g a) → (1 - s) • ((!₂[a, 0], h) : E2 × ℝ) + s • turn x m g (!₂[a, 0], h) =
        (!₂[(1 - s) * a + s * slopePlace (x a), 0],
          (1 - s) * h + s * (-depth h / (1 + x a ^ 2 + 4 * depth h))) := by
    intro s a h hh
    have h0 : turnShare h * g a = 0 := by
      rcases hh with hh | hh
      · rw [hh.1, zero_mul]
      · rw [hh.1, mul_zero]
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [turn, h0]
    · simp [turn]
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1,
      InjOn (fun y => (1 - s) • y + s • turn x m g y) (coneFigure A P) := by
    intro s hs y hy z hz e
    obtain ⟨a, h, rfl, hh, h1⟩ := hK y hy
    obtain ⟨b, k, rfl, hk, h2⟩ := hK z hz
    simp only [hval s a h h1, hval s b k h2, Prod.mk.injEq] at e
    obtain rfl : a = b := (strictMono_segment hsp hs).injective (congrArg (fun v : E2 => v 0) e.1)
    have hlt : ∀ {h k : ℝ}, h < k → k ≤ 0 →
        (1 - s) * h + s * (-depth h / (1 + x a ^ 2 + 4 * depth h)) <
          (1 - s) * k + s * (-depth k / (1 + x a ^ 2 + 4 * depth k)) := fun {h k} hhk hk => by
      rcases hs.1.eq_or_lt with rfl | h0
      · simpa using hhk
      · have h1 := mul_lt_mul_of_pos_left (turnedHeight_lt hhk hk (x a)) h0
        have h2 := mul_le_mul_of_nonneg_left hhk.le (sub_nonneg.2 hs.2)
        linarith
    rcases lt_trichotomy h k with h3 | rfl | h3
    · exact absurd e.2 (hlt h3 hk).ne
    · rfl
    · exact absurd e.2 (hlt h3 hh).ne'
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ coneFigure A P, ∀ v,
      (1 - s) • v + s • fderiv ℝ (turn x m g) y v = 0 → v = 0 := by
    rintro s hs y hy ⟨u, c⟩ e
    obtain ⟨a, h, rfl, hh, h1⟩ := hK y hy
    rw [fderiv_turn hx hm hg a (mem_nearUnit hh)] at e
    have e0 : (1 - s) * u 0 + s * (deriv (fun a => slopePlace (x a)) a * u 0 +
        turnShare h * m a * u 1) = 0 := by
      simpa using congrArg (fun v : E2 × ℝ => v.1 0) e
    have e1 : (1 - s) * u 1 + s * ((1 - turnShare h) * u 1 -
        (turnShare h * deriv g a * u 0 + deriv turnShare h * g a * c)) = 0 := by
      simpa using congrArg (fun v : E2 × ℝ => v.1 1) e
    have e2 : (1 - s) * c + s * (depth h * (2 * x a * deriv x a) /
        (1 + x a ^ 2 + 4 * depth h) ^ 2 * u 0 + (1 + x a ^ 2) * (2000 / 363 * Real.exp (4 * h)) /
          (1 + x a ^ 2 + 4 * depth h) ^ 2 * c) = 0 := by
      simpa using congrArg (fun v : E2 × ℝ => v.2) e
    have hp := deriv_slopePlace_pos hx hx' a
    have hd := depth_denominator_pos (mem_nearUnit hh) (x a)
    have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have hmix : ∀ {p : ℝ}, 0 < p → 0 < (1 - s) + s * p := fun {p} hp => by
      rcases hs.1.eq_or_lt with rfl | h0
      · simp
      · have := mul_pos h0 hp
        linarith
    have hu : u 0 = 0 ∧ u 1 = 0 := by
      rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [h2] at e0 e1
        rw [h3] at e1
        refine ⟨(mul_eq_zero.1 (show ((1 - s) + s * deriv (fun a => slopePlace (x a)) a) * u 0 = 0
          by linear_combination e0)).resolve_left (hmix hp).ne', by linear_combination e1⟩
      · rw [h2] at e1
        have hσ0 : 0 ≤ s * turnShare h := mul_nonneg hs.1 (turnShare_nonneg h)
        have hσ1 : s * turnShare h ≤ 1 :=
          mul_le_one₀ hs.2 (turnShare_nonneg h) (turnShare_le_one h)
        have hdet : 0 < ((1 - s) + s * deriv (fun a => slopePlace (x a)) a) *
            (1 - s * turnShare h) + (s * turnShare h) ^ 2 * (m a * deriv g a) := by
          rcases hσ1.eq_or_lt with h4 | h4
          · rw [h4]
            linarith
          · have := mul_pos (hmix hp) (sub_pos.2 h4)
            have := mul_nonneg (sq_nonneg (s * turnShare h)) h3.le
            linarith
        constructor <;> refine (mul_eq_zero.1 ?_).resolve_left hdet.ne'
        · linear_combination (1 - s * turnShare h) * e0 - s * turnShare h * m a * e1
        · linear_combination ((1 - s) + s * deriv (fun a => slopePlace (x a)) a) * e1 +
            s * turnShare h * deriv g a * e0
    have hc : c = 0 := by
      rw [hu.1] at e2
      exact (mul_eq_zero.1 (show ((1 - s) + s * ((1 + x a ^ 2) * (2000 / 363 * Real.exp (4 * h)) /
        (1 + x a ^ 2 + 4 * depth h) ^ 2)) * c = 0 by linear_combination e2)).resolve_left
          (hmix (by positivity)).ne'
    rw [hc]
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    exacts [hu.1, hu.2]
  obtain ⟨Θ, hΘ, hΘK, -, hΘs⟩ := exists_supportedFamily_of_segments hKc hW hKW
    (contDiffOn_turn hx hm hg) hinj hder isClosed_empty (fun y hy => hy.1.elim)
    (fun _ _ _ _ h => h)
  have hsides : Manifold.KeepsSides (ContinuousLinearMap.snd ℝ E2 ℝ) 0 Θ := by
    refine hΘs _ _ ((0 : E2), (1 : ℝ)) rfl ?_ fun s hs y hy => ?_
    · rw [Prod.norm_mk, norm_zero, norm_one, max_eq_right zero_le_one, mul_one]
      exact ContinuousLinearMap.norm_snd_le ℝ E2 ℝ
    · have hd := depth_denominator_pos hy (x (y.1 0))
      show (1 - s) * y.2 + s * (-depth y.2 / (1 + x (y.1 0) ^ 2 + 4 * depth y.2)) = 0 ↔ y.2 = 0
      have hmix : ∀ {p q : ℝ}, 0 < p → 0 < q → 0 < (1 - s) * p + s * q := fun {p q} hp hq => by
        rcases hs.1.eq_or_lt with rfl | h0
        · simpa using hp
        · have := mul_pos h0 hq
          have := mul_nonneg (sub_nonneg.2 hs.2) hp.le
          linarith
      rcases lt_trichotomy y.2 0 with h | h | h
      · have h1 : 0 < depth y.2 := by
          have := Real.exp_lt_one_iff.2 (show 4 * y.2 < 0 by linarith)
          rw [depth]
          linarith
        have h2 := hmix (neg_pos.2 h) (div_pos h1 hd)
        exact iff_of_false (fun h3 => by rw [neg_div] at h3; linarith) h.ne
      · rw [h]
        simp [depth]
      · have h1 : 0 < -depth y.2 := by
          have := Real.one_lt_exp_iff.2 (show 0 < 4 * y.2 by linarith)
          rw [depth]
          linarith
        exact iff_of_false (hmix h (div_pos h1 hd)).ne' h.ne'
  obtain ⟨Ψ, hΨ, hΨc, C, hC, -, hΨC⟩ := exists_diffeomorph_of_isSupportedFamily
    contDiff_cone injective_cone bijective_fderiv_cone hΘ
  have hsign : ∀ q : E2 × ℝ, SignType.sign (Θ 1 q).2 = SignType.sign q.2 := fun q => by
    simpa using hsides 1 q
  have hnorm : ∀ v, (‖Ψ v‖ ≤ 1 ↔ ‖v‖ ≤ 1) ∧ (‖Ψ v‖ = 1 ↔ ‖v‖ = 1) := fun v => by
    by_cases hv : v ∈ cone '' C
    · obtain ⟨q, -, rfl⟩ := hv
      rw [hΨc, norm_cone, norm_cone, Real.exp_le_one_iff, Real.exp_le_one_iff, Real.exp_eq_one_iff,
        Real.exp_eq_one_iff, ← _root_.sign_eq_zero_iff,
        ← _root_.sign_eq_zero_iff (a := q.2), hsign]
      refine ⟨?_, Iff.rfl⟩
      have h := hsign q
      rw [← not_lt, ← not_lt, ← sign_eq_one_iff, ← sign_eq_one_iff (a := q.2), h]
    · rw [hΨC v hv]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hsouth : EuclideanSpace.single 2 (-1) ∉ cone '' C := by
    rintro ⟨q, -, hq⟩
    have h1 : Real.exp q.2 = 1 := by rw [← norm_cone, hq]; simp
    have h2 := congrArg (fun v : E3 => v 2) hq
    have h3 := one_add_embedding q.1
    simp [cone, h1] at h2
    rw [h2, add_neg_cancel] at h3
    exact (div_pos two_pos (denominator_pos q.1)).ne h3
  refine ⟨Ψ, hΨ, fun v => (hnorm v).1, fun v => (hnorm v).2, ?_, ?_⟩
  · filter_upwards [(hC.image contDiff_cone.continuous).isClosed.isOpen_compl.mem_nhds hsouth]
      with v hv using hΨC v hv
  · filter_upwards [hΘK] with q hq
    rw [hΨc, hq]

end Links5

end
