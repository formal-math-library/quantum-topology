/-
A family of functions on the circle `ℝ / ℤ` in which two critical values cross.
-/
import Canon.Lemmas.Manifold.CircleTrig

/-!
# A crossing of two critical values on the circle

For `|c| ≤ 1 / 2` the function `1 - 2 sin² θ + 2 sin θ + c cos³ θ sin θ` on the circle has the
derivative `cos θ (1 - 2 sin θ) (2 + c cos θ (1 + 2 sin θ))`, whose last factor is positive.  Its
critical points are therefore the same four points for every such `c`: the minima `θ = π / 2`
and `θ = 3 π / 2`, with the values `1` and `-3`, and the maxima `θ = π / 6` and `θ = 5 π / 6`,
with the values `3 / 2 ± c r³ / 2`, where `r = cos (π / 6)`.  All of them are non-degenerate, and
the two maxima have the same value exactly when `c = 0`.

## Main definitions

* `Manifold.FlatTorus.crossPoly c`: the function on the line.
* `Manifold.FlatTorus.crossFamily c`: the family of functions on the circle, for a function `c`
  of the parameter.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The function `1 - 2 sin² θ + 2 sin θ + c cos³ θ sin θ` of the real number `x`, where
`θ = 2 π x`. -/
def crossPoly (c x : ℝ) : ℝ :=
  1 - 2 * Real.sin (2 * Real.pi * x) ^ 2 + 2 * Real.sin (2 * Real.pi * x) +
    c * (Real.cos (2 * Real.pi * x) ^ 3 * Real.sin (2 * Real.pi * x))

/-- The family of functions `1 - 2 sin² θ + 2 sin θ + c t cos³ θ sin θ` on the circle `ℝ / ℤ`,
for a function `c` of the parameter `t`. -/
def crossFamily (c : ℝ → ℝ) (t : ℝ) : FlatTorus 1 → ℝ := ofReal (crossPoly (c t))

/-! ### The function on the line -/

section Poly

variable (c : ℝ)

/-- The function on the line has period one. -/
theorem periodic_crossPoly : Function.Periodic (crossPoly c) 1 := by
  intro x
  simp only [crossPoly, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The function on the line is smooth. -/
theorem contDiff_crossPoly : ContDiff ℝ ∞ (crossPoly c) := by
  unfold crossPoly
  fun_prop

/-- The derivative of the function on the line. -/
theorem hasDerivAt_crossPoly (x : ℝ) :
    HasDerivAt (crossPoly c)
      (2 * Real.pi * (2 * Real.cos (2 * Real.pi * x) -
        4 * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) +
        c * (Real.cos (2 * Real.pi * x) ^ 4 -
          3 * Real.cos (2 * Real.pi * x) ^ 2 * Real.sin (2 * Real.pi * x) ^ 2))) x := by
  have hθ : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hC := hθ.cos
  have hS := hθ.sin
  have h := ((((hS.pow 2).const_mul 2).const_sub 1).add (hS.const_mul 2)).add
    (((hC.pow 3).mul hS).const_mul c)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  ring

/-- The function on the line is differentiable. -/
theorem differentiable_crossPoly : Differentiable ℝ (crossPoly c) :=
  fun x => (hasDerivAt_crossPoly c x).differentiableAt

/-- The derivative of the function on the line, as a function. -/
theorem deriv_crossPoly :
    deriv (crossPoly c) = fun x =>
      2 * Real.pi * (2 * Real.cos (2 * Real.pi * x) -
        4 * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) +
        c * (Real.cos (2 * Real.pi * x) ^ 4 -
          3 * Real.cos (2 * Real.pi * x) ^ 2 * Real.sin (2 * Real.pi * x) ^ 2)) :=
  funext fun x => (hasDerivAt_crossPoly c x).deriv

/-- The second derivative of the function on the line. -/
theorem hasDerivAt_deriv_crossPoly (x : ℝ) :
    HasDerivAt (deriv (crossPoly c))
      (4 * Real.pi ^ 2 * (-2 * Real.sin (2 * Real.pi * x) -
        4 * Real.cos (2 * Real.pi * x) ^ 2 + 4 * Real.sin (2 * Real.pi * x) ^ 2 +
        c * (-10 * Real.cos (2 * Real.pi * x) ^ 3 * Real.sin (2 * Real.pi * x) +
          6 * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * x) ^ 3))) x := by
  have hθ : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hC := hθ.cos
  have hS := hθ.sin
  have h := ((((hC.const_mul 2).sub ((hS.const_mul 4).mul hC)).add
    (((hC.pow 4).sub (((hC.pow 2).const_mul 3).mul (hS.pow 2))).const_mul c)).const_mul
      (2 * Real.pi))
  rw [deriv_crossPoly]
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  ring

/-- The derivative of the function on the line is differentiable. -/
theorem differentiable_deriv_crossPoly : Differentiable ℝ (deriv (crossPoly c)) :=
  fun x => (hasDerivAt_deriv_crossPoly c x).differentiableAt

end Poly

/-! ### Real algebra -/

/-- The bound on the product of the parameter and a cosine. -/
theorem cross_mul_bound {c C : ℝ} (hc : |c| ≤ 1 / 2) (hC : C ^ 2 ≤ 1) :
    -(1 / 2) ≤ c * C ∧ c * C ≤ 1 / 2 := by
  have h1 : |c * C| ≤ 1 / 2 * 1 := by
    rw [abs_mul]
    exact mul_le_mul hc ((sq_le_one_iff_abs_le_one C).1 hC) (abs_nonneg _) (by norm_num)
  have h2 := abs_le.1 h1
  constructor <;> linarith [h2.1, h2.2]

/-- The derivative factors, and its last factor is positive: the critical points are given by
`cos θ = 0` or `sin θ = 1 / 2`. -/
theorem cross_deriv_eq_zero_iff {c S C : ℝ} (hc : |c| ≤ 1 / 2) (hsq : S ^ 2 + C ^ 2 = 1) :
    2 * C - 4 * S * C + c * (C ^ 4 - 3 * C ^ 2 * S ^ 2) = 0 ↔ C = 0 ∨ S = 1 / 2 := by
  have hfac : 2 * C - 4 * S * C + c * (C ^ 4 - 3 * C ^ 2 * S ^ 2) =
      C * (1 - 2 * S) * (2 + c * C * (1 + 2 * S)) := by
    linear_combination (c * C ^ 2) * hsq
  have hS : S ^ 2 ≤ 1 := by nlinarith [sq_nonneg C]
  have hS' := abs_le.1 ((sq_le_one_iff_abs_le_one S).1 hS)
  have hb := cross_mul_bound hc (by nlinarith [sq_nonneg S] : C ^ 2 ≤ 1)
  have hpos : 0 < 2 + c * C * (1 + 2 * S) := by
    nlinarith [hb.1, hb.2, hS'.1, hS'.2]
  rw [hfac, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact absurd h hpos.ne'
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (by linarith))

/-- The second derivative does not vanish at the critical points. -/
theorem cross_hess_ne {c S C : ℝ} (hc : |c| ≤ 1 / 2) (hsq : S ^ 2 + C ^ 2 = 1)
    (h : C = 0 ∨ S = 1 / 2) :
    -2 * S - 4 * C ^ 2 + 4 * S ^ 2 + c * (-10 * C ^ 3 * S + 6 * C * S ^ 3) ≠ 0 := by
  have hS : S ^ 2 ≤ 1 := by nlinarith [sq_nonneg C]
  have hS' := abs_le.1 ((sq_le_one_iff_abs_le_one S).1 hS)
  have hb := cross_mul_bound hc (by nlinarith [sq_nonneg S] : C ^ 2 ≤ 1)
  rcases h with h | h
  · have he : -2 * S - 4 * C ^ 2 + 4 * S ^ 2 + c * (-10 * C ^ 3 * S + 6 * C * S ^ 3) =
        4 - 2 * S := by
      rw [h] at hsq ⊢
      linear_combination 4 * hsq
    rw [he]
    linarith [hS'.2]
  · have he : -2 * S - 4 * C ^ 2 + 4 * S ^ 2 + c * (-10 * C ^ 3 * S + 6 * C * S ^ 3) =
        -3 - 3 * (c * C) := by
      rw [h] at hsq ⊢
      linear_combination (-4 - 5 * c * C) * hsq
    rw [he]
    linarith [hb.2]

/-- The critical points: `(sin θ, cos θ)` is `(1, 0)`, `(-1, 0)` or `(1 / 2, C)` with
`C² = 3 / 4`. -/
theorem cross_crit_cases {S C : ℝ} (hsq : S ^ 2 + C ^ 2 = 1) (h : C = 0 ∨ S = 1 / 2) :
    (C = 0 ∧ (S = 1 ∨ S = -1)) ∨ (S = 1 / 2 ∧ C ^ 2 = 3 / 4) := by
  rcases h with h | h
  · left
    refine ⟨h, ?_⟩
    rw [h] at hsq
    have h1 : (S - 1) * (S + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · right
    refine ⟨h, ?_⟩
    rw [h] at hsq
    linarith

/-- The value of the function at a critical point with `sin θ = 1 / 2`. -/
theorem cross_value_half {c C : ℝ} (hC : C ^ 2 = 3 / 4) :
    1 - 2 * (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) + c * (C ^ 3 * (1 / 2)) = 3 / 2 + 3 / 8 * (c * C) := by
  linear_combination (c * C / 2) * hC

/-- For `c ≠ 0` the critical values are pairwise distinct. -/
theorem cross_value_inj {c S C S' C' : ℝ} (hc : |c| ≤ 1 / 2) (h0 : c ≠ 0)
    (hsq : S ^ 2 + C ^ 2 = 1) (hsq' : S' ^ 2 + C' ^ 2 = 1) (h : C = 0 ∨ S = 1 / 2)
    (h' : C' = 0 ∨ S' = 1 / 2)
    (hv : 1 - 2 * S ^ 2 + 2 * S + c * (C ^ 3 * S) = 1 - 2 * S' ^ 2 + 2 * S' + c * (C' ^ 3 * S')) :
    S = S' ∧ C = C' := by
  have hb := cross_mul_bound hc (by nlinarith [sq_nonneg S] : C ^ 2 ≤ 1)
  have hb' := cross_mul_bound hc (by nlinarith [sq_nonneg S'] : C' ^ 2 ≤ 1)
  rcases cross_crit_cases hsq h with ⟨hC, hS | hS⟩ | ⟨hS, hC⟩ <;>
    rcases cross_crit_cases hsq' h' with ⟨hC', hS' | hS'⟩ | ⟨hS', hC'⟩
  · exact ⟨by rw [hS, hS'], by rw [hC, hC']⟩
  · rw [hS, hC, hS', hC'] at hv
    norm_num at hv
  · rw [hS, hC, hS', cross_value_half hC'] at hv
    exfalso
    linarith [hb'.1]
  · rw [hS, hC, hS', hC'] at hv
    norm_num at hv
  · exact ⟨by rw [hS, hS'], by rw [hC, hC']⟩
  · rw [hS, hC, hS', cross_value_half hC'] at hv
    exfalso
    linarith [hb'.1]
  · rw [hS, hS', hC', cross_value_half hC] at hv
    exfalso
    linarith [hb.1]
  · rw [hS, hS', hC', cross_value_half hC] at hv
    exfalso
    linarith [hb.1]
  · rw [hS, hS', cross_value_half hC, cross_value_half hC'] at hv
    refine ⟨by rw [hS, hS'], ?_⟩
    have h1 : c * (C - C') = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 h0
    · linarith

/-! ### The family on the circle -/

section Circle

variable (c : ℝ → ℝ) (t : ℝ)

/-- The value of the function on the circle, in terms of the sine and the cosine of the
point. -/
theorem crossFamily_apply (q : FlatTorus 1) :
    crossFamily c t q =
      1 - 2 * sinCoord q ^ 2 + 2 * sinCoord q + c t * (cosCoord q ^ 3 * sinCoord q) :=
  ofReal_eq (periodic_crossPoly (c t)) q

/-- The family is smooth on the product of the circle and the line if the parameter is a smooth
function. -/
theorem contMDiff_crossFamily {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : FlatTorus 1 × ℝ => crossFamily c p.2 p.1) := by
  have h : (fun p : FlatTorus 1 × ℝ => crossFamily c p.2 p.1) =
      fun p : FlatTorus 1 × ℝ => 1 - 2 * sinCoord p.1 ^ 2 + 2 * sinCoord p.1 +
        c p.2 * (cosCoord p.1 ^ 3 * sinCoord p.1) :=
    funext fun p => crossFamily_apply c p.2 p.1
  rw [h]
  have hC : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : FlatTorus 1 × ℝ => cosCoord p.1) :=
    contMDiff_cosCoord.comp contMDiff_fst
  have hS : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : FlatTorus 1 × ℝ => sinCoord p.1) :=
    contMDiff_sinCoord.comp contMDiff_fst
  have hp : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : FlatTorus 1 × ℝ => c p.2) :=
    hc.contMDiff.comp contMDiff_snd
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun _ : FlatTorus 1 × ℝ => (1 : ℝ)) :=
    contMDiff_const
  have h2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun _ : FlatTorus 1 × ℝ => (2 : ℝ)) :=
    contMDiff_const
  exact ((h1.sub (h2.mul (hS.pow 2))).add (h2.mul hS)).add (hp.mul ((hC.pow 3).mul hS))

variable {c t}

/-- For `|c t| ≤ 1 / 2` the critical points of the function on the circle are given by
`cos θ = 0` or `sin θ = 1 / 2`. -/
theorem isCriticalPoint_crossFamily_iff (hc : |c t| ≤ 1 / 2) (q : FlatTorus 1) :
    IsCriticalPoint (𝓡 1) (crossFamily c t) q ↔ cosCoord q = 0 ∨ sinCoord q = 1 / 2 := by
  rw [crossFamily, isCriticalPoint_ofReal_iff (periodic_crossPoly (c t))
    (differentiable_crossPoly (c t)), deriv_crossPoly, mul_eq_zero]
  have h := cross_deriv_eq_zero_iff hc (sinCoord_sq_add_cosCoord_sq q)
  exact ⟨fun h' => h.1 (h'.resolve_left (by positivity)), fun h' => Or.inr (h.2 h')⟩

/-- For `|c t| ≤ 1 / 2` every critical point of the function on the circle is
non-degenerate. -/
theorem isNondegenerateCriticalPointB_crossFamily (hc : |c t| ≤ 1 / 2) {q : FlatTorus 1}
    (hq : IsCriticalPoint (𝓡 1) (crossFamily c t) q) :
    IsNondegenerateCriticalPointB (𝓡 1) (crossFamily c t) q := by
  have hq' := (isCriticalPoint_crossFamily_iff hc q).1 hq
  rw [crossFamily] at hq ⊢
  rw [isNondegenerateCriticalPointB_ofReal_iff (periodic_crossPoly (c t))
    (differentiable_crossPoly (c t)) q (differentiable_deriv_crossPoly (c t) _)]
  refine ⟨(isCriticalPoint_ofReal_iff (periodic_crossPoly (c t))
    (differentiable_crossPoly (c t)) q).1 hq, ?_⟩
  rw [(hasDerivAt_deriv_crossPoly (c t) (coord q)).deriv]
  exact mul_ne_zero (by positivity) (cross_hess_ne hc (sinCoord_sq_add_cosCoord_sq q) hq')

/-- For `|c t| ≤ 1 / 2` and `c t ≠ 0` the critical values of the function on the circle are
pairwise distinct. -/
theorem injOn_crossFamily (hc : |c t| ≤ 1 / 2) (h0 : c t ≠ 0) :
    InjOn (crossFamily c t) {q | IsCriticalPoint (𝓡 1) (crossFamily c t) q} := by
  intro q hq q' hq' hv
  rw [crossFamily_apply, crossFamily_apply] at hv
  obtain ⟨hs, hcos⟩ := cross_value_inj hc h0 (sinCoord_sq_add_cosCoord_sq q)
    (sinCoord_sq_add_cosCoord_sq q') ((isCriticalPoint_crossFamily_iff hc q).1 hq)
    ((isCriticalPoint_crossFamily_iff hc q').1 hq') hv
  exact eq_of_sinCoord_eq_of_cosCoord_eq hs hcos

end Circle

/-! ### The two maxima -/

/-- The sine of the point `θ = π / 6`. -/
theorem sinCoord_point_twelfth : sinCoord (point (1 / 12)) = 1 / 2 := by
  rw [sinCoord_point, show 2 * Real.pi * (1 / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six]

/-- The cosine of the point `θ = π / 6` is positive. -/
theorem cosCoord_point_twelfth_pos : 0 < cosCoord (point (1 / 12)) := by
  rw [cosCoord_point, show 2 * Real.pi * (1 / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six]
  positivity

/-- The sine of the point `θ = 5 π / 6`. -/
theorem sinCoord_point_five_twelfths : sinCoord (point (5 / 12)) = 1 / 2 := by
  rw [sinCoord_point, show 2 * Real.pi * (5 / 12) = Real.pi - Real.pi / 6 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_six]

/-- The cosine of the point `θ = 5 π / 6` is the opposite of the cosine of the point
`θ = π / 6`. -/
theorem cosCoord_point_five_twelfths :
    cosCoord (point (5 / 12)) = -cosCoord (point (1 / 12)) := by
  rw [cosCoord_point, cosCoord_point,
    show 2 * Real.pi * (5 / 12) = Real.pi - 2 * Real.pi * (1 / 12) by ring, Real.cos_pi_sub]

/-- The points `θ = π / 6` and `θ = 5 π / 6` of the circle are distinct. -/
theorem point_twelfth_ne_point_five_twelfths : point (1 / 12) ≠ point (5 / 12) := by
  intro h
  have h1 := congrArg cosCoord h
  rw [cosCoord_point_five_twelfths] at h1
  linarith [cosCoord_point_twelfth_pos]

/-- A point of the circle with `sin θ = 1 / 2` is `θ = π / 6` or `θ = 5 π / 6`. -/
theorem eq_point_of_sinCoord_eq_half {q : FlatTorus 1} (h : sinCoord q = 1 / 2) :
    q = point (1 / 12) ∨ q = point (5 / 12) := by
  have hsq := sinCoord_sq_add_cosCoord_sq q
  have hsq' := sinCoord_sq_add_cosCoord_sq (point (1 / 12))
  rw [h] at hsq
  rw [sinCoord_point_twelfth] at hsq'
  have h1 : (cosCoord q - cosCoord (point (1 / 12))) *
      (cosCoord q + cosCoord (point (1 / 12))) = 0 := by
    linear_combination hsq - hsq'
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl (eq_of_sinCoord_eq_of_cosCoord_eq (by rw [h, sinCoord_point_twelfth])
      (by linarith))
  · exact Or.inr (eq_of_sinCoord_eq_of_cosCoord_eq (by rw [h, sinCoord_point_five_twelfths])
      (by rw [cosCoord_point_five_twelfths]; linarith))

/-- The difference of the values of the function at the two maxima. -/
theorem crossFamily_point_sub (c : ℝ → ℝ) (t : ℝ) :
    crossFamily c t (point (1 / 12)) - crossFamily c t (point (5 / 12)) =
      c t * cosCoord (point (1 / 12)) ^ 3 := by
  rw [crossFamily_apply, crossFamily_apply, sinCoord_point_twelfth,
    sinCoord_point_five_twelfths, cosCoord_point_five_twelfths]
  ring

/-- The points `θ = π / 6` and `θ = 5 π / 6` are critical points of the function on the
circle. -/
theorem isCriticalPoint_crossFamily_point {c : ℝ → ℝ} {t : ℝ} (hc : |c t| ≤ 1 / 2) :
    IsCriticalPoint (𝓡 1) (crossFamily c t) (point (1 / 12)) ∧
      IsCriticalPoint (𝓡 1) (crossFamily c t) (point (5 / 12)) :=
  ⟨(isCriticalPoint_crossFamily_iff hc _).2 (Or.inr sinCoord_point_twelfth),
    (isCriticalPoint_crossFamily_iff hc _).2 (Or.inr sinCoord_point_five_twelfths)⟩

/-- For `c t = 0` two distinct critical points of the function on the circle with the same value
are the points `θ = π / 6` and `θ = 5 π / 6`. -/
theorem eq_or_eq_of_crossFamily_eq {c : ℝ → ℝ} {t : ℝ} (h0 : c t = 0) {q q' : FlatTorus 1}
    (hq : IsCriticalPoint (𝓡 1) (crossFamily c t) q)
    (hq' : IsCriticalPoint (𝓡 1) (crossFamily c t) q')
    (hv : crossFamily c t q = crossFamily c t q') :
    q = q' ∨ (q = point (1 / 12) ∧ q' = point (5 / 12)) ∨
      (q = point (5 / 12) ∧ q' = point (1 / 12)) := by
  have hc : |c t| ≤ 1 / 2 := by
    rw [h0, abs_zero]
    norm_num
  have hsq := sinCoord_sq_add_cosCoord_sq q
  have hsq' := sinCoord_sq_add_cosCoord_sq q'
  rw [crossFamily_apply, crossFamily_apply, h0] at hv
  rcases cross_crit_cases hsq ((isCriticalPoint_crossFamily_iff hc q).1 hq) with
    ⟨hC, hS⟩ | ⟨hS, -⟩ <;>
  rcases cross_crit_cases hsq' ((isCriticalPoint_crossFamily_iff hc q').1 hq') with
    ⟨hC', hS'⟩ | ⟨hS', -⟩
  · refine Or.inl (eq_of_sinCoord_eq_of_cosCoord_eq ?_ (by rw [hC, hC']))
    rcases hS with hS | hS <;> rcases hS' with hS' | hS' <;> rw [hS, hS'] at hv ⊢ <;>
      norm_num at hv
  · exfalso
    rcases hS with hS | hS <;> rw [hS, hS'] at hv <;> norm_num at hv
  · exfalso
    rcases hS' with hS' | hS' <;> rw [hS, hS'] at hv <;> norm_num at hv
  · rcases eq_point_of_sinCoord_eq_half hS with h1 | h1 <;>
      rcases eq_point_of_sinCoord_eq_half hS' with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inl (h1.trans h2.symm)

/-- The points of the circle with `cos θ = 0` or `sin θ = 1 / 2` form a finite set. -/
theorem finite_setOf_cosCoord_eq_zero_or_sinCoord_eq_half :
    {q : FlatTorus 1 | cosCoord q = 0 ∨ sinCoord q = 1 / 2}.Finite := by
  have hF : ({((1 : ℝ), (0 : ℝ)), (-1, 0), (1 / 2, cosCoord (point (1 / 12))),
      (1 / 2, -cosCoord (point (1 / 12)))} : Set (ℝ × ℝ)).Finite := by
    simp
  refine (hF.preimage (f := fun q : FlatTorus 1 => (sinCoord q, cosCoord q)) ?_).subset ?_
  · intro q _ q' _ h
    exact eq_of_sinCoord_eq_of_cosCoord_eq (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro q hq
    rcases cross_crit_cases (sinCoord_sq_add_cosCoord_sq q) hq with ⟨hC, hS | hS⟩ | ⟨hS, -⟩
    · exact Or.inl (Prod.ext hS hC)
    · exact Or.inr (Or.inl (Prod.ext hS hC))
    · rcases eq_point_of_sinCoord_eq_half hS with h | h
      · exact Or.inr (Or.inr (Or.inl (Prod.ext hS (congrArg cosCoord h))))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext hS
          ((congrArg cosCoord h).trans cosCoord_point_five_twelfths))))

/-- A curve of critical points of the family which is continuous at a time `s` is constant near
`s`, as long as `|c t| ≤ 1 / 2` near `s`: the critical points do not move. -/
theorem eventually_eq_of_isCriticalPoint_crossFamily {c : ℝ → ℝ} {s : ℝ} {γ : ℝ → FlatTorus 1}
    (hγ : ContinuousAt γ s) (hc : ∀ᶠ t in 𝓝 s, |c t| ≤ 1 / 2)
    (hcrit : ∀ᶠ t in 𝓝 s, IsCriticalPoint (𝓡 1) (crossFamily c t) (γ t)) :
    ∀ᶠ t in 𝓝 s, γ t = γ s := by
  have hfin : ({q : FlatTorus 1 | cosCoord q = 0 ∨ sinCoord q = 1 / 2} \ {γ s}).Finite :=
    finite_setOf_cosCoord_eq_zero_or_sinCoord_eq_half.subset sdiff_subset
  have hopen : ({q : FlatTorus 1 | cosCoord q = 0 ∨ sinCoord q = 1 / 2} \ {γ s})ᶜ ∈ 𝓝 (γ s) :=
    hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [hγ.preimage_mem_nhds hopen, hc, hcrit] with t h1 h2 h3
  by_contra hne
  exact h1 ⟨(isCriticalPoint_crossFamily_iff h2 (γ t)).1 h3, hne⟩

end FlatTorus

end Manifold
