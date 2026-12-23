import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.CobordismSingularities.HalfRise
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The coordinates round a bead

Round a bead on a strand a framed three-manifold with strands has the radial coordinates `r₃` and
`r₂` of the bead and of the strand, a point `p` of the plane across the strand and a height `x`
along it.  On the cut manifold `r₃` and `r₂` are not negative; there `p` lies on the unit circle and
`(coneRise r₂, x)` as well.  With the cut pieces filled in, the points `(r₃, r₂, p, x)` form the set

  `lowerRise r₂ ^ 2 + |p| ^ 2 = 1`, `lowerRise r₃ ^ 2 + upperRise r₂ ^ 2 + x ^ 2 = 1`,

which is diffeomorphic to `ℝ³` by an explicit map.

## Main definitions

* `Supplements.beadSpace`: the set of the coordinates.
* `Supplements.beadMap`: the map to `ℝ³`.
* `Supplements.beadChart`: its inverse.

## Main results

* `Supplements.contDiff_beadChart`: the inverse is smooth.
* `Supplements.beadChart_eq_in_tube`: near the strand it is a product.
* `Supplements.eq_zero_of_tangent`: the framings of the set that come from framings of its pieces.
-/

open scoped ContDiff Topology
open CobordismSingularities HigherBord

noncomputable section

namespace Supplements

/-- The coordinates `r₃`, `r₂`, `p` and `x` round a bead. -/
def beadSpace : Set (Fin 5 → ℝ) :=
  {v | lowerRise (v 1) ^ 2 + (v 2 ^ 2 + v 3 ^ 2) = 1 ∧
    lowerRise (v 0) ^ 2 + upperRise (v 1) ^ 2 + v 4 ^ 2 = 1}

/-- The factor of the plane across the strand. -/
def beadScale (v : Fin 5 → ℝ) : ℝ :=
  Real.exp (v 1) * (1 + upperRise (v 1) * Real.exp (v 0))

/-- The point of `ℝ³` with given coordinates. -/
def beadMap (v : Fin 5 → ℝ) : Fin 3 → ℝ :=
  ![beadScale v * v 2, beadScale v * v 3, Real.exp (v 0) * v 4]

/-- The factor of the plane is positive. -/
theorem beadScale_pos (v : Fin 5 → ℝ) : 0 < beadScale v :=
  mul_pos (Real.exp_pos _) (by nlinarith [upperRise_nonneg (v 1), Real.exp_pos (v 0)])

/-- The equations of the coordinates, followed by the point. -/
def beadSystem (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![lowerRise (v 1) ^ 2 + (v 2 ^ 2 + v 3 ^ 2), lowerRise (v 0) ^ 2 + upperRise (v 1) ^ 2 + v 4 ^ 2,
    beadScale v * v 2, beadScale v * v 3, Real.exp (v 0) * v 4]

/-- The equations and the point are smooth. -/
theorem contDiff_beadSystem : ContDiff ℝ ∞ beadSystem := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ fun v : Fin 5 → ℝ => v i := contDiff_apply ℝ ℝ
  have hS : ContDiff ℝ ∞ beadScale :=
    (hc 1).exp.mul (contDiff_const.add ((contDiff_upperRise.comp (hc 1)).mul (hc 0).exp))
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((contDiff_lowerRise.comp (hc 1)).pow 2).add (((hc 2).pow 2).add ((hc 3).pow 2))
  · exact (((contDiff_lowerRise.comp (hc 0)).pow 2).add
      ((contDiff_upperRise.comp (hc 1)).pow 2)).add ((hc 4).pow 2)
  · exact hS.mul (hc 2)
  · exact hS.mul (hc 3)
  · exact (hc 0).exp.mul (hc 4)

/-- The derivative of the equations and the point. -/
theorem fderiv_beadSystem (v u : Fin 5 → ℝ) : fderiv ℝ beadSystem v u =
    ![2 * lowerRise (v 1) * (deriv lowerRise (v 1) * u 1) + (2 * v 2 * u 2 + 2 * v 3 * u 3),
      2 * lowerRise (v 0) * (deriv lowerRise (v 0) * u 0) +
        2 * upperRise (v 1) * (deriv upperRise (v 1) * u 1) + 2 * v 4 * u 4,
      (Real.exp (v 1) * u 1 * (1 + upperRise (v 1) * Real.exp (v 0)) + Real.exp (v 1) *
        (deriv upperRise (v 1) * u 1 * Real.exp (v 0) + upperRise (v 1) * (Real.exp (v 0) * u 0))) *
          v 2 + beadScale v * u 2,
      (Real.exp (v 1) * u 1 * (1 + upperRise (v 1) * Real.exp (v 0)) + Real.exp (v 1) *
        (deriv upperRise (v 1) * u 1 * Real.exp (v 0) + upperRise (v 1) * (Real.exp (v 0) * u 0))) *
          v 3 + beadScale v * u 3,
      Real.exp (v 0) * u 0 * v 4 + Real.exp (v 0) * u 4] := by
  have hl : ∀ i : Fin 5, HasDerivAt (fun s : ℝ => (v + s • u) i) (u i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (v i)
  have h0 : ∀ i : Fin 5, (v + (0 : ℝ) • u) i = v i := fun i => by simp
  have hcomp : ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ ∞ f) (i : Fin 5),
      HasDerivAt (fun s : ℝ => f ((v + s • u) i)) (deriv f (v i) * u i) 0 := fun f hf i => by
    have h : HasDerivAt f (deriv f (v i)) ((v + (0 : ℝ) • u) i) := by
      rw [h0]
      exact (hf.differentiable (by simp) (v i)).hasDerivAt
    exact h.comp (0 : ℝ) (hl i)
  have he : ∀ i : Fin 5, HasDerivAt (fun s : ℝ => Real.exp ((v + s • u) i))
      (Real.exp (v i) * u i) 0 := fun i => (hl i).exp.congr_deriv (by rw [h0])
  have hS : HasDerivAt (fun s : ℝ => beadScale (v + s • u))
      (Real.exp (v 1) * u 1 * (1 + upperRise (v 1) * Real.exp (v 0)) + Real.exp (v 1) *
        (deriv upperRise (v 1) * u 1 * Real.exp (v 0) +
          upperRise (v 1) * (Real.exp (v 0) * u 0))) 0 :=
    ((he 1).mul (((hcomp _ contDiff_upperRise 1).mul (he 0)).const_add 1)).congr_deriv (by
      simp only [h0, Pi.mul_apply])
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_beadSystem.differentiable (by simp) v) fun i => ?_
  fin_cases i
  · exact (((hcomp _ contDiff_lowerRise 1).pow 2).add (((hl 2).pow 2).add
      ((hl 3).pow 2))).congr_deriv (by simp)
  · exact ((((hcomp _ contDiff_lowerRise 0).pow 2).add
      ((hcomp _ contDiff_upperRise 1).pow 2)).add ((hl 4).pow 2)).congr_deriv (by simp)
  · exact (hS.mul (hl 2)).congr_deriv (by simp)
  · exact (hS.mul (hl 3)).congr_deriv (by simp)
  · exact ((he 0).mul (hl 4)).congr_deriv (by simp)

/-- One minus a square of a half of the rise, with its derivative. -/
theorem lowerRise_regular {s : ℝ} (h : lowerRise s ^ 2 ≤ 1) :
    0 < 1 - lowerRise s ^ 2 - lowerRise s * deriv lowerRise s := by
  by_cases h0 : lowerRise s = 0
  · simp [h0]
  · have h1 := (lowerRise_nonpos s).lt_of_ne h0
    nlinarith [mul_pos (neg_pos.2 h1) (deriv_lowerRise_pos h0)]

/-- A tangent vector `u` of `beadSpace` at `v` vanishes if its height component `u₄ + v₄ u₀` and
its component `α (u' + u₁ p) + (β u₁ + γ r u₀) p` in the plane do, where `p` and `u'` are the parts
of `v` and `u` in the plane and `r = upperRise (v 1)`. -/
theorem eq_zero_of_tangent {v : Fin 5 → ℝ} (hv : v ∈ beadSpace) {u : Fin 5 → ℝ} {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (h1 : lowerRise (v 1) * deriv lowerRise (v 1) * u 1 + (v 2 * u 2 + v 3 * u 3) = 0)
    (h2 : lowerRise (v 0) * deriv lowerRise (v 0) * u 0 +
      upperRise (v 1) * deriv upperRise (v 1) * u 1 + v 4 * u 4 = 0)
    (hp : α * (u 2 + u 1 * v 2) + (β * u 1 + γ * upperRise (v 1) * u 0) * v 2 = 0)
    (hq : α * (u 3 + u 1 * v 3) + (β * u 1 + γ * upperRise (v 1) * u 0) * v 3 = 0)
    (hx : u 4 + v 4 * u 0 = 0) : u = 0 := by
  obtain ⟨e1, e2⟩ := hv
  have hI : (1 - lowerRise (v 1) ^ 2) * ((α + β) * u 1 + γ * upperRise (v 1) * u 0) =
      α * (lowerRise (v 1) * deriv lowerRise (v 1)) * u 1 := by
    linear_combination v 2 * hp + v 3 * hq - α * h1 -
      ((α + β) * u 1 + γ * upperRise (v 1) * u 0) * e1
  have hII : (v 4 ^ 2 - lowerRise (v 0) * deriv lowerRise (v 0)) * u 0 =
      upperRise (v 1) * deriv upperRise (v 1) * u 1 := by
    linear_combination v 4 * hx - h2
  have h01 : u 0 = 0 ∧ u 1 = 0 := by
    by_cases hU : upperRise (v 1) = 0
    · rw [hU] at hI hII e2
      have hL : lowerRise (v 1) ^ 2 ≤ 1 := by linarith [sq_nonneg (v 2), sq_nonneg (v 3)]
      have hpos := lowerRise_regular hL
      have k1 : (α * (1 - lowerRise (v 1) ^ 2 - lowerRise (v 1) * deriv lowerRise (v 1)) +
          β * (1 - lowerRise (v 1) ^ 2)) * u 1 = 0 := by
        linear_combination hI
      have k0 : (1 - lowerRise (v 0) ^ 2 - lowerRise (v 0) * deriv lowerRise (v 0)) * u 0 = 0 := by
        linear_combination hII - u 0 * e2
      exact ⟨(mul_eq_zero.1 k0).resolve_left (lowerRise_regular (by
        linarith [sq_nonneg (v 4)])).ne',
        (mul_eq_zero.1 k1).resolve_left (add_pos_of_pos_of_nonneg (mul_pos hα hpos)
          (mul_nonneg hβ (by linarith))).ne'⟩
    · have hL : lowerRise (v 1) = 0 :=
        lowerRise_eq_zero (by linarith [one_lt_of_upperRise_ne_zero hU])
      have hU' := deriv_upperRise_pos hU
      have hU0 := (upperRise_nonneg (v 1)).lt_of_ne' hU
      have hm : 0 ≤ v 4 ^ 2 - lowerRise (v 0) * deriv lowerRise (v 0) := by
        have := lowerRise_nonpos (v 0)
        by_cases hl : lowerRise (v 0) = 0
        · rw [hl, zero_mul, sub_zero]
          exact sq_nonneg _
        · linarith [mul_nonpos_of_nonpos_of_nonneg this (deriv_lowerRise_pos hl).le,
            sq_nonneg (v 4)]
      rw [hL] at hI
      have k0 : ((v 4 ^ 2 - lowerRise (v 0) * deriv lowerRise (v 0)) * (α + β) +
          upperRise (v 1) ^ 2 * deriv upperRise (v 1) * γ) * u 0 = 0 := by
        linear_combination (α + β) * hII + upperRise (v 1) * deriv upperRise (v 1) * hI
      have hu0 : u 0 = 0 := (mul_eq_zero.1 k0).resolve_left (by positivity)
      rw [hu0] at hI
      have k1 : (α + β) * u 1 = 0 := by linear_combination hI
      exact ⟨hu0, (mul_eq_zero.1 k1).resolve_left (by positivity)⟩
  obtain ⟨hu0, hu1⟩ := h01
  rw [hu0, hu1] at hp hq
  rw [hu0, mul_zero, add_zero] at hx
  funext i
  fin_cases i
  · exact hu0
  · exact hu1
  · exact (mul_eq_zero.1 (show α * u 2 = 0 by linear_combination hp)).resolve_left hα.ne'
  · exact (mul_eq_zero.1 (show α * u 3 = 0 by linear_combination hq)).resolve_left hα.ne'
  · exact hx

/-- At the coordinates round a bead the derivative of the equations and the point is injective. -/
theorem eq_zero_of_fderiv_beadSystem {v : Fin 5 → ℝ} (hv : v ∈ beadSpace) {u : Fin 5 → ℝ}
    (hu : fderiv ℝ beadSystem v u = 0) : u = 0 := by
  rw [fderiv_beadSystem] at hu
  have c0 := congrFun hu 0
  have c1 := congrFun hu 1
  have c2 := congrFun hu 2
  have c3 := congrFun hu 3
  have c4 := congrFun hu 4
  simp only [Matrix.cons_val, Pi.zero_apply, beadScale] at c0 c1 c2 c3 c4
  have hE0 := Real.exp_pos (v 0)
  have hU' : 0 ≤ deriv upperRise (v 1) := monotone_upperRise.deriv_nonneg
  refine eq_zero_of_tangent hv (beadScale_pos v)
    (β := Real.exp (v 1) * deriv upperRise (v 1) * Real.exp (v 0))
    (γ := Real.exp (v 1) * Real.exp (v 0)) (by positivity) (by positivity)
    (by linear_combination c0 / 2) (by linear_combination c1 / 2) ?_ ?_
    (mul_left_cancel₀ hE0.ne' (by linear_combination c4))
  · unfold beadScale
    linear_combination c2
  · unfold beadScale
    linear_combination c3

/-- The equations and the point determine the coordinates near a point of `beadSpace`, smoothly. -/
theorem exists_section_beadSystem {v : Fin 5 → ℝ} (hv : v ∈ beadSpace) :
    ∃ τ : (Fin 5 → ℝ) → Fin 5 → ℝ, ContDiffAt ℝ ∞ τ (beadSystem v) ∧
      ∀ᶠ y in 𝓝 (beadSystem v), beadSystem (τ y) = y := by
  have hinj : Function.Injective (fderiv ℝ beadSystem v) :=
    (injective_iff_map_eq_zero _).2 fun u hu => eq_zero_of_fderiv_beadSystem hv hu
  let e : (Fin 5 → ℝ) ≃L[ℝ] Fin 5 → ℝ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ beadSystem v).toLinearMap hinj).toContinuousLinearEquiv
  have he : HasFDerivAt beadSystem (e : (Fin 5 → ℝ) →L[ℝ] Fin 5 → ℝ) v :=
    (contDiff_beadSystem.differentiable (by simp) v).hasFDerivAt
  have hc : ContDiffAt ℝ ∞ beadSystem v := contDiff_beadSystem.contDiffAt
  exact ⟨hc.localInverse he (by simp), hc.to_localInverse he (by simp),
    (hc.hasStrictFDerivAt' he (by simp)).eventually_right_inverse⟩

/-- The values of the equations and the point of coordinates of `q` are smooth in `q`. -/
theorem contDiff_beadTarget : ContDiff ℝ ∞ fun q : Fin 3 → ℝ => ![1, 1, q 0, q 1, q 2] := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  exacts [contDiff_const, contDiff_const, contDiff_apply ℝ ℝ 0, contDiff_apply ℝ ℝ 1,
    contDiff_apply ℝ ℝ 2]

/-- The equations and the point of coordinates round a bead. -/
theorem mem_beadSpace_iff {v : Fin 5 → ℝ} {q : Fin 3 → ℝ} :
    beadSystem v = ![1, 1, q 0, q 1, q 2] ↔ v ∈ beadSpace ∧ beadMap v = q := by
  constructor
  · intro h
    refine ⟨⟨congrFun h 0, congrFun h 1⟩, funext fun i => ?_⟩
    fin_cases i
    exacts [congrFun h 2, congrFun h 3, congrFun h 4]
  · rintro ⟨h, rfl⟩
    funext i
    fin_cases i
    exacts [h.1, h.2, rfl, rfl, rfl]

/-- On the curve `lowerRise s ^ 2 + x ^ 2 = 1` the distance `exp s * |x|` determines `s`. -/
theorem lowerRise_curve_injective {s t c d : ℝ} (hst : s < t) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : lowerRise s ^ 2 + c = 1) (ht : lowerRise t ^ 2 + d = 1) :
    Real.exp s ^ 2 * c ≠ Real.exp t ^ 2 * d := by
  intro h
  have hE := Real.exp_lt_exp.2 hst
  have hEs := Real.exp_pos s
  have hle := lowerRise_sq_le hst.le
  rcases hd.eq_or_lt with rfl | hd
  · have hl : lowerRise s ≠ 0 := fun h0 => by
      rw [h0] at hle
      linarith
    nlinarith [lowerRise_lt_lowerRise hst hl, lowerRise_nonpos s, lowerRise_nonpos t]
  · have h₁ : Real.exp s ^ 2 * c ≤ Real.exp s ^ 2 * d :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₂ : Real.exp s ^ 2 * d < Real.exp t ^ 2 * d :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hE hEs.le two_ne_zero) hd
    linarith

/-- The coordinate `r₂` is determined by the point. -/
theorem le_of_beadMap_eq {v w : Fin 5 → ℝ} (hv : v ∈ beadSpace) (hw : w ∈ beadSpace)
    (h : beadMap v = beadMap w) : w 1 ≤ v 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have h0 : beadScale v * v 2 = beadScale w * w 2 := congrFun h 0
  have h1 : beadScale v * v 3 = beadScale w * w 3 := congrFun h 1
  have h2 : Real.exp (v 0) * v 4 = Real.exp (w 0) * w 4 := congrFun h 2
  have hk : beadScale v ^ 2 * (v 2 ^ 2 + v 3 ^ 2) = beadScale w ^ 2 * (w 2 ^ 2 + w 3 ^ 2) := by
    linear_combination (beadScale v * v 2 + beadScale w * w 2) * h0 +
      (beadScale v * v 3 + beadScale w * w 3) * h1
  by_cases hU : upperRise (w 1) = 0
  · have hUv : upperRise (v 1) = 0 :=
      le_antisymm (hU ▸ monotone_upperRise hlt.le) (upperRise_nonneg _)
    refine lowerRise_curve_injective hlt (by positivity) (by positivity) hv.1 hw.1 ?_
    simpa [beadScale, hU, hUv] using hk
  · have hL : lowerRise (w 1) = 0 :=
      lowerRise_eq_zero (by linarith [one_lt_of_upperRise_ne_zero hU])
    have hp : w 2 ^ 2 + w 3 ^ 2 = 1 := by
      have := hw.1
      rw [hL] at this
      linarith
    have hp' : v 2 ^ 2 + v 3 ^ 2 ≤ 1 := by linarith [hv.1, sq_nonneg (lowerRise (v 1))]
    have hS : beadScale w ≤ beadScale v := by
      rw [hp, mul_one] at hk
      refine le_of_sq_le_sq ?_ (beadScale_pos v).le
      rw [← hk]
      exact mul_le_of_le_one_right (sq_nonneg _) hp'
    have hUlt := upperRise_lt_upperRise hlt hU
    have hUv := upperRise_nonneg (v 1)
    have hE := Real.exp_lt_exp.2 hlt
    have hEv := Real.exp_pos (v 0)
    have hEw := Real.exp_pos (w 0)
    have hE1 := Real.exp_pos (v 1)
    have ha : Real.exp (w 0) < Real.exp (v 0) := by
      by_contra hle
      rw [not_lt] at hle
      have h₁ : upperRise (v 1) * Real.exp (v 0) ≤ upperRise (w 1) * Real.exp (w 0) :=
        mul_le_mul hUlt.le hle hEv.le (upperRise_nonneg _)
      have h₂ : beadScale v < beadScale w :=
        mul_lt_mul hE (by linarith) (by positivity) (Real.exp_pos _).le
      exact absurd h₂ (not_lt.2 hS)
    have hx : w 4 ^ 2 < v 4 ^ 2 := by
      linarith [hv.2, hw.2, lowerRise_sq_le (Real.exp_lt_exp.1 ha).le,
        pow_lt_pow_left₀ hUlt hUv two_ne_zero]
    have h₁ : Real.exp (w 0) ^ 2 * w 4 ^ 2 < Real.exp (w 0) ^ 2 * v 4 ^ 2 :=
      mul_lt_mul_of_pos_left hx (by positivity)
    have h₂ : Real.exp (w 0) ^ 2 * v 4 ^ 2 ≤ Real.exp (v 0) ^ 2 * v 4 ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hEw.le ha.le 2) (sq_nonneg _)
    have h₃ : Real.exp (v 0) ^ 2 * v 4 ^ 2 = Real.exp (w 0) ^ 2 * w 4 ^ 2 := by
      rw [← mul_pow, ← mul_pow, h2]
    linarith

/-- The coordinates round a bead are determined by the point. -/
theorem injOn_beadMap : Set.InjOn beadMap beadSpace := by
  intro v hv w hw h
  have h1 : v 1 = w 1 := le_antisymm (le_of_beadMap_eq hw hv h.symm) (le_of_beadMap_eq hv hw h)
  have hp0 : beadScale v * v 2 = beadScale w * w 2 := congrFun h 0
  have hp1 : beadScale v * v 3 = beadScale w * w 3 := congrFun h 1
  have hx : Real.exp (v 0) * v 4 = Real.exp (w 0) * w 4 := congrFun h 2
  have h0 : v 0 = w 0 := by
    by_cases hU : upperRise (v 1) = 0
    · have hx2 : Real.exp (v 0) ^ 2 * v 4 ^ 2 = Real.exp (w 0) ^ 2 * w 4 ^ 2 := by
        rw [← mul_pow, ← mul_pow, hx]
      have hv2 := hv.2
      have hw2 := hw.2
      rw [hU, zero_pow two_ne_zero, add_zero] at hv2
      rw [← h1, hU, zero_pow two_ne_zero, add_zero] at hw2
      rcases lt_trichotomy (v 0) (w 0) with h | h | h
      · exact absurd hx2 (lowerRise_curve_injective h (sq_nonneg _) (sq_nonneg _) hv2 hw2)
      · exact h
      · exact absurd hx2.symm (lowerRise_curve_injective h (sq_nonneg _) (sq_nonneg _) hw2 hv2)
    · have hL : lowerRise (v 1) = 0 :=
        lowerRise_eq_zero (by linarith [one_lt_of_upperRise_ne_zero hU])
      have hv1 := hv.1
      have hw1 := hw.1
      rw [hL, zero_pow two_ne_zero, zero_add] at hv1
      rw [← h1, hL, zero_pow two_ne_zero, zero_add] at hw1
      have hS : beadScale v = beadScale w := by
        refine (sq_eq_sq₀ (beadScale_pos v).le (beadScale_pos w).le).1 ?_
        linear_combination (beadScale v * v 2 + beadScale w * w 2) * hp0 +
          (beadScale v * v 3 + beadScale w * w 3) * hp1 - beadScale v ^ 2 * hv1 +
            beadScale w ^ 2 * hw1
      unfold beadScale at hS
      rw [← h1] at hS
      have := mul_left_cancel₀ (Real.exp_pos _).ne' hS
      exact Real.exp_injective (mul_left_cancel₀ hU (add_left_cancel this))
  have hS : beadScale v = beadScale w := by rw [beadScale, beadScale, h0, h1]
  rw [hS] at hp0 hp1
  rw [h0] at hx
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact mul_left_cancel₀ (beadScale_pos w).ne' hp0
  · exact mul_left_cancel₀ (beadScale_pos w).ne' hp1
  · exact mul_left_cancel₀ (Real.exp_pos _).ne' hx

/-- The points with coordinates round a bead form an open set. -/
theorem isOpen_image_beadMap : IsOpen (beadMap '' beadSpace) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨τ, -, hinv⟩ := exists_section_beadSystem hv
  rw [mem_beadSpace_iff.2 ⟨hv, rfl⟩] at hinv
  filter_upwards [contDiff_beadTarget.continuous.continuousAt.eventually hinv] with y hy
  exact ⟨_, mem_beadSpace_iff.1 hy⟩

/-- The upper half is at most `1` only up to `2`. -/
theorem le_two_of_upperRise {s : ℝ} (h : upperRise s ^ 2 ≤ 1) : s ≤ 2 := by
  by_contra hs
  rw [upperRise_eq_coneRise (by linarith), coneRise_of_le (by linarith)] at h
  nlinarith

/-- The lower half is at least `-1` only from `-2` on. -/
theorem neg_two_le_of_lowerRise {s : ℝ} (h : lowerRise s ^ 2 ≤ 1) : -2 ≤ s := by
  rw [lowerRise_eq_neg_upperRise, neg_sq] at h
  linarith [le_two_of_upperRise h]

/-- The coordinates of the points of a bounded set are bounded. -/
theorem norm_le_of_mem_beadSpace {v : Fin 5 → ℝ} (hv : v ∈ beadSpace) :
    ‖v‖ ≤ 2 + 2 * ‖beadMap v‖ := by
  have hN := norm_nonneg (beadMap v)
  have hle : ∀ i, beadMap v i ^ 2 ≤ ‖beadMap v‖ ^ 2 := fun i =>
    sq_le_sq' (by linarith [neg_abs_le (beadMap v i), norm_le_pi_norm (beadMap v) i,
      Real.norm_eq_abs (beadMap v i)]) ((le_abs_self _).trans (norm_le_pi_norm (beadMap v) i))
  have hone : ∀ x : ℝ, x ^ 2 ≤ 1 → |x| ≤ 2 + 2 * ‖beadMap v‖ := fun x hx => by
    linarith [(sq_le_one_iff_abs_le_one x).1 hx]
  obtain ⟨h1, h2⟩ := hv
  have hlow := neg_two_le_of_lowerRise (s := v 0) (by
    linarith [sq_nonneg (upperRise (v 1)), sq_nonneg (v 4)])
  have hup : v 0 ≤ 2 * ‖beadMap v‖ := by
    rcases le_or_gt (v 0) 0 with h | h
    · linarith
    · rw [lowerRise_eq_zero (r := v 0) (by linarith)] at h2
      have hE := Real.exp_pos (v 0)
      have hU : (upperRise (v 1) * Real.exp (v 0)) ^ 2 ≤ 2 * ‖beadMap v‖ ^ 2 := by
        by_cases hU : upperRise (v 1) = 0
        · rw [hU, zero_mul, zero_pow two_ne_zero]
          positivity
        · have h3 := one_lt_of_upperRise_ne_zero hU
          rw [lowerRise_eq_zero (r := v 1) (by linarith)] at h1
          have h4 : upperRise (v 1) * Real.exp (v 0) ≤ beadScale v := by
            have := Real.one_le_exp (show 0 ≤ v 1 by linarith)
            have h5 : 0 ≤ upperRise (v 1) * Real.exp (v 0) :=
              mul_nonneg (upperRise_nonneg _) hE.le
            exact (le_add_of_nonneg_left zero_le_one).trans
              (le_mul_of_one_le_left (by linarith) this)
          have h5 : beadScale v ^ 2 = beadMap v 0 ^ 2 + beadMap v 1 ^ 2 := by
            show beadScale v ^ 2 = (beadScale v * v 2) ^ 2 + (beadScale v * v 3) ^ 2
            linear_combination -beadScale v ^ 2 * h1
          have h6 : (upperRise (v 1) * Real.exp (v 0)) ^ 2 ≤ beadScale v ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (upperRise_nonneg _) hE.le) h4 2
          linarith [hle 0, hle 1]
      have h3 : Real.exp (v 0) ^ 2 ≤ (2 * ‖beadMap v‖) ^ 2 := by
        have h4 : Real.exp (v 0) ^ 2 =
            (upperRise (v 1) * Real.exp (v 0)) ^ 2 + beadMap v 2 ^ 2 := by
          show Real.exp (v 0) ^ 2 =
            (upperRise (v 1) * Real.exp (v 0)) ^ 2 + (Real.exp (v 0) * v 4) ^ 2
          linear_combination -Real.exp (v 0) ^ 2 * h2
        linarith [hle 2, sq_nonneg ‖beadMap v‖]
      have h4 := (sq_le_sq₀ hE.le (by linarith)).1 h3
      linarith [Real.add_one_le_exp (v 0)]
  rw [pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact abs_le.2 (show _ ≤ v 0 ∧ v 0 ≤ _ from ⟨by linarith, by linarith⟩)
  · have h3 := neg_two_le_of_lowerRise (s := v 1) (by linarith [sq_nonneg (v 2), sq_nonneg (v 3)])
    have h4 := le_two_of_upperRise (s := v 1) (by
      linarith [sq_nonneg (v 4), sq_nonneg (lowerRise (v 0))])
    exact abs_le.2 (show _ ≤ v 1 ∧ v 1 ≤ _ from ⟨by linarith, by linarith⟩)
  · exact hone (v 2) (by linarith [sq_nonneg (v 3), sq_nonneg (lowerRise (v 1))])
  · exact hone (v 3) (by linarith [sq_nonneg (v 2), sq_nonneg (lowerRise (v 1))])
  · exact hone (v 4) (by linarith [sq_nonneg (lowerRise (v 0)), sq_nonneg (upperRise (v 1))])

/-- The points with coordinates round a bead form a closed set. -/
theorem isClosed_image_beadMap : IsClosed (beadMap '' beadSpace) := by
  have hS : IsClosed beadSpace := by
    have hc := contDiff_beadSystem.continuous
    exact (isClosed_eq ((continuous_apply 0).comp hc) continuous_const).inter
      (isClosed_eq ((continuous_apply 1).comp hc) continuous_const)
  have hM : Continuous beadMap := by
    have hc := contDiff_beadSystem.continuous
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [(continuous_apply 2).comp hc, (continuous_apply 3).comp hc,
      (continuous_apply 4).comp hc]
  refine isClosed_of_closure_subset fun q hq => ?_
  have hK : IsCompact (beadSpace ∩ beadMap ⁻¹' Metric.closedBall q 1) := by
    refine Metric.isCompact_of_isClosed_isBounded
      (hS.inter (Metric.isClosed_closedBall.preimage hM))
      ((Metric.isBounded_closedBall (x := 0) (r := 2 + 2 * (‖q‖ + 1))).subset fun v hv => ?_)
    have h1 := norm_le_of_mem_beadSpace hv.1
    have h2 : ‖beadMap v‖ ≤ ‖q‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (beadMap v) q
      have h3 : ‖beadMap v - q‖ ≤ 1 := mem_closedBall_iff_norm.1 hv.2
      linarith
    rw [mem_closedBall_zero_iff]
    linarith
  have hq' : q ∈ closure (beadMap '' (beadSpace ∩ beadMap ⁻¹' Metric.closedBall q 1)) := by
    rw [mem_closure_iff_frequently] at hq ⊢
    refine (hq.and_eventually (Metric.closedBall_mem_nhds q one_pos)).mono ?_
    rintro _ ⟨⟨v, hv, rfl⟩, hb⟩
    exact ⟨v, ⟨hv, hb⟩, rfl⟩
  rw [(hK.image hM).isClosed.closure_eq] at hq'
  exact Set.image_mono Set.inter_subset_left hq'

/-- Every point has coordinates round a bead. -/
theorem surjOn_beadMap : Set.SurjOn beadMap beadSpace Set.univ := by
  have hne : (beadMap '' beadSpace).Nonempty := by
    refine ⟨_, ![0, 0, 1, 0, 1], ⟨?_, ?_⟩, rfl⟩
    · simp [lowerRise_eq_zero]
    · simp [lowerRise_eq_zero, upperRise_eq_zero]
  exact (IsClopen.eq_univ ⟨isClosed_image_beadMap, isOpen_image_beadMap⟩ hne).ge

/-- The coordinates of the points of `ℝ³`. -/
def beadChart (q : Fin 3 → ℝ) : Fin 5 → ℝ :=
  Function.invFunOn beadMap beadSpace q

/-- The coordinates of a point are coordinates round a bead. -/
theorem beadChart_mem (q : Fin 3 → ℝ) : beadChart q ∈ beadSpace :=
  Function.invFunOn_mem (surjOn_beadMap (Set.mem_univ q))

/-- The point with the coordinates of `q` is `q`. -/
theorem beadMap_beadChart (q : Fin 3 → ℝ) : beadMap (beadChart q) = q :=
  Function.invFunOn_eq (surjOn_beadMap (Set.mem_univ q))

/-- The coordinates of the point with given coordinates. -/
theorem beadChart_beadMap {v : Fin 5 → ℝ} (hv : v ∈ beadSpace) : beadChart (beadMap v) = v :=
  injOn_beadMap (beadChart_mem _) hv (beadMap_beadChart _)

/-- The coordinates are smooth functions. -/
theorem contDiff_beadChart : ContDiff ℝ ∞ beadChart := by
  rw [contDiff_iff_contDiffAt]
  intro q
  obtain ⟨τ, hτ, hinv⟩ := exists_section_beadSystem (beadChart_mem q)
  have h₁ := mem_beadSpace_iff.2 ⟨beadChart_mem q, beadMap_beadChart q⟩
  rw [h₁] at hτ hinv
  refine (hτ.comp q contDiff_beadTarget.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [contDiff_beadTarget.continuous.continuousAt.eventually hinv] with y hy
  obtain ⟨hm, hy⟩ := mem_beadSpace_iff.1 hy
  exact injOn_beadMap (beadChart_mem y) hm ((beadMap_beadChart y).trans hy.symm)

/-- The reflection in the plane across the strand reflects the height. -/
theorem beadChart_reflect (q : Fin 3 → ℝ) :
    beadChart (Function.update q 2 (-q 2)) = Function.update (beadChart q) 4 (-beadChart q 4) := by
  have hv := beadChart_mem q
  have hm : Function.update (beadChart q) 4 (-beadChart q 4) ∈ beadSpace :=
    ⟨by simpa using hv.1, by simpa using hv.2⟩
  have h : beadMap (Function.update (beadChart q) 4 (-beadChart q 4)) =
      Function.update q 2 (-q 2) := by
    conv_rhs => rw [← beadMap_beadChart q]
    funext i
    fin_cases i <;> simp [beadMap, beadScale]
  rw [← h, beadChart_beadMap hm]

/-- The tube of the strand, where the upper half of the rise vanishes. -/
theorem beadChart_one_le_iff (q : Fin 3 → ℝ) :
    beadChart q 1 ≤ 1 ↔ q 0 ^ 2 + q 1 ^ 2 ≤ Real.exp 1 ^ 2 := by
  obtain ⟨h1, -⟩ := beadChart_mem q
  set v := beadChart q
  have hq : q 0 ^ 2 + q 1 ^ 2 = beadScale v ^ 2 * (v 2 ^ 2 + v 3 ^ 2) := by
    rw [← beadMap_beadChart q]
    show (beadScale v * v 2) ^ 2 + (beadScale v * v 3) ^ 2 = _
    ring
  constructor
  · intro h
    have hS : beadScale v ≤ Real.exp 1 := by
      rw [beadScale, upperRise_eq_zero h, zero_mul, add_zero, mul_one]
      exact Real.exp_le_exp.2 h
    have h2 : beadScale v ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (beadScale_pos v).le hS 2
    rw [hq]
    exact (mul_le_of_le_one_right (sq_nonneg _) (by
      linarith [sq_nonneg (lowerRise (v 1))])).trans h2
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    rw [lowerRise_eq_zero (r := v 1) (by linarith), zero_pow two_ne_zero, zero_add] at h1
    have hS : Real.exp 1 < beadScale v :=
      (Real.exp_lt_exp.2 hlt).trans_le (le_mul_of_one_le_right (Real.exp_pos _).le
        (le_add_of_nonneg_right (mul_nonneg (upperRise_nonneg _) (Real.exp_pos _).le)))
    rw [hq, h1, mul_one] at h
    exact absurd h (not_le.2 (pow_lt_pow_left₀ hS (Real.exp_pos _).le two_ne_zero))

/-- In the tube of the strand the coordinates `r₂` and `p` depend on the point across the strand
alone, and `r₃` and `x` on the height alone. -/
theorem beadChart_eq_in_tube {q : Fin 3 → ℝ} (h : q 0 ^ 2 + q 1 ^ 2 ≤ Real.exp 1 ^ 2)
    {q' : Fin 3 → ℝ} (h' : q' 0 ^ 2 + q' 1 ^ 2 ≤ Real.exp 1 ^ 2) :
    beadChart ![q 0, q 1, q' 2] = ![beadChart q' 0, beadChart q 1, beadChart q 2, beadChart q 3,
      beadChart q' 4] := by
  have h1 := (beadChart_one_le_iff q).2 h
  have h1' := (beadChart_one_le_iff q').2 h'
  have hm : ![beadChart q' 0, beadChart q 1, beadChart q 2, beadChart q 3, beadChart q' 4] ∈
      beadSpace := by
    refine ⟨(beadChart_mem q).1, ?_⟩
    have := (beadChart_mem q').2
    rw [upperRise_eq_zero h1'] at this
    simpa [upperRise_eq_zero h1] using this
  have he : beadMap ![beadChart q' 0, beadChart q 1, beadChart q 2, beadChart q 3, beadChart q' 4] =
      ![q 0, q 1, q' 2] := by
    have e := beadMap_beadChart q
    have e' := beadMap_beadChart q'
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e' 2
    simp only [beadMap, beadScale, upperRise_eq_zero h1, Matrix.cons_val, zero_mul, add_zero,
      mul_one] at e0 e1 e2
    funext i
    fin_cases i <;> simp [beadMap, beadScale, upperRise_eq_zero h1, e0, e1, e2]
  rw [← he, beadChart_beadMap hm]

end Supplements
