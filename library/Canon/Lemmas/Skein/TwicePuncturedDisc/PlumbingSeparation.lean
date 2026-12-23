/-
The double points of the plumbing map, in the coordinates of the cylinder.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The double points of the plumbing map in the coordinates of the cylinder

The plane map of the plumbing embedding of the thickened punctured torus in the thickened
twice-punctured disc is the folded map of the cylinder (`PlumbingFibre`) after two charts with
values in the cylinder: on the band, `(θ, ν) ↦ (sin θ + δ, θ)` with a small `δ`, and on the bridge,
`(θb, v) ↦ (sin θb - 1/40 cos (π v), θb · turn (sin (π v)))`, where `turn` is a non-decreasing odd
profile.  Two points of the cylinder with the same image under the folded map are equal or
exchanged by `(μ, θ) ↦ (-μ, π - θ)`; this file draws the consequences for points of the band and
of the bridge:

* `Skein.TwicePuncturedDisc.Plumbing.band_band`: two points of the band with the same image are
  equal, or lie over the crossing of the figure-eight curve, on its two branches, where the
  cosines of the angles are opposite and at least `199/200` in absolute value
  (`Skein.TwicePuncturedDisc.Plumbing.le_abs_cos`);
* `Skein.TwicePuncturedDisc.Plumbing.band_bridge`: a point of the band and a point of the middle
  of the bridge have different images;
* `Skein.TwicePuncturedDisc.Plumbing.bridge_bridge`: two points of the bridge with the same image
  are equal.

The statements take the conclusion of the fibre lemma as a hypothesis, so that they do not depend
on the way the folded map is written.
-/

open Real

namespace Skein.TwicePuncturedDisc.Plumbing

/-- **Band against band.**  Two points `(sin θ + δ, θ)`, `(sin θ' + δ', θ')` of the cylinder with
`|δ|, |δ'| < d` that are equal or exchanged by the involution `(μ, θ) ↦ (-μ, π - θ)` either have
the same `δ` and the same angle, or have opposite cosines and sines smaller than `d` in absolute
value. -/
theorem band_band {d δ δ' θ θ' : ℝ} (hδ : |δ| < d) (hδ' : |δ'| < d)
    (h : (sin θ' + δ' = sin θ + δ ∧ sin θ' = sin θ ∧ cos θ' = cos θ) ∨
      (sin θ' + δ' = -(sin θ + δ) ∧ sin θ' = sin θ ∧ cos θ' = -cos θ)) :
    (δ' = δ ∧ sin θ' = sin θ ∧ cos θ' = cos θ) ∨
      (|sin θ| < d ∧ sin θ' = sin θ ∧ cos θ' = -cos θ) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨by linarith, h2, h3⟩
  · refine Or.inr ⟨?_, h2, h3⟩
    rw [abs_lt] at hδ hδ' ⊢
    constructor <;> linarith

/-- An angle whose sine is less than `1/40` in absolute value has cosine at least `199/200` in
absolute value. -/
theorem le_abs_cos {θ : ℝ} (h : |sin θ| < 1 / 40) : 199 / 200 ≤ |cos θ| := by
  have h1 : sin θ ^ 2 < (1 / 40) ^ 2 := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2
  have h2 := sin_sq_add_cos_sq θ
  by_contra hcon
  rw [not_le, abs_lt] at hcon
  have h3 : cos θ ^ 2 < (199 / 200) ^ 2 := sq_lt_sq' hcon.1 hcon.2
  linarith

/-- **Band against the middle of the bridge.**  A point `(μ, θ)` of the cylinder with
`|μ - sin θ| < d` and a point `(μ', θ')` with `|θ'| ≤ θb ≤ π/2` and `sin θb + d ≤ μ'` are neither
equal nor exchanged by the involution `(μ, θ) ↦ (-μ, π - θ)`. -/
theorem band_bridge {d μ θ μ' θ' θb : ℝ} (hband : |μ - sin θ| < d) (hθb : θb ≤ π / 2)
    (hθ' : |θ'| ≤ θb) (hμ' : sin θb + d ≤ μ')
    (h : (μ' = μ ∧ sin θ' = sin θ ∧ cos θ' = cos θ) ∨
      (μ' = -μ ∧ sin θ' = sin θ ∧ cos θ' = -cos θ)) : False := by
  rw [abs_le] at hθ'
  rw [abs_lt] at hband
  have h1 : sin θ' ≤ sin θb := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθb hθ'.2
  have h2 : -sin θb ≤ sin θ' := by
    rw [← sin_neg]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hθ'.1
  rcases h with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩ <;> linarith

/-- The function `x ↦ sin (π x)` does not increase on `[1/2, 3/2]`. -/
theorem sin_pi_mul_le_of_le {v v' : ℝ} (hv : 1 / 2 ≤ v) (hvv : v ≤ v') (hv' : v' ≤ 3 / 2) :
    sin (π * v') ≤ sin (π * v) := by
  have h1 : ∀ x : ℝ, sin (π * x) = cos (π * x - π / 2) := fun x => by rw [cos_sub_pi_div_two]
  have hπ := pi_pos
  rw [h1, h1]
  exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)

/-- The function `x ↦ sin (π x)` is positive on `[1/2, 1)`. -/
theorem sin_pi_mul_pos {v : ℝ} (hv : 1 / 2 ≤ v) (hv' : v < 1) : 0 < sin (π * v) := by
  have hπ := pi_pos
  exact sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)

/-- The function `x ↦ sin (π x)` is negative on `(1, 3/2]`. -/
theorem sin_pi_mul_neg {v : ℝ} (hv : 1 < v) (hv' : v ≤ 3 / 2) : sin (π * v) < 0 := by
  have hπ := pi_pos
  have h : sin (π * v) = -sin (π * v - π) := by rw [sin_sub_pi, neg_neg]
  rw [h, neg_lt_zero]
  exact sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)

/-- Two points of the bridge at different levels `v < v'` have different coordinates in the
cylinder: for a non-decreasing profile `turn` that vanishes at `0` and has the sign of its
argument, the equations `θb · turn (sin (π v)) = θb' · turn (sin (π v'))` and
`sin θb - 1/40 cos (π v) = sin θb' - 1/40 cos (π v')` have no solution with
`0 < θb, θb' ≤ π/2` and `1/2 ≤ v < v' ≤ 3/2`. -/
theorem bridge_level_ne {turn : ℝ → ℝ} (hmono : Monotone turn) (h0 : turn 0 = 0)
    (hpos : ∀ x, 0 < x → 0 < turn x) (hneg : ∀ x, x < 0 → turn x < 0)
    {θb θb' v v' : ℝ} (hθb : 0 < θb) (hθb2 : θb ≤ π / 2) (hθb' : 0 < θb') (hθb'2 : θb' ≤ π / 2)
    (hv : 1 / 2 ≤ v) (hvv : v < v') (hv' : v' ≤ 3 / 2)
    (h1 : θb * turn (sin (π * v)) = θb' * turn (sin (π * v')))
    (h2 : sin θb - 1 / 40 * cos (π * v) = sin θb' - 1 / 40 * cos (π * v')) : False := by
  have hπ := pi_pos
  have hT : turn (sin (π * v')) ≤ turn (sin (π * v)) :=
    hmono (sin_pi_mul_le_of_le hv hvv.le hv')
  rcases lt_trichotomy v' 1 with hlt | heq | hgt
  · -- both levels are below `1`: the angle `θb` grows with the level and so does `-cos (π v)`
    have hT' : 0 < turn (sin (π * v')) := hpos _ (sin_pi_mul_pos (by linarith) hlt)
    have hle : θb ≤ θb' := by
      by_contra hcon
      rw [not_le] at hcon
      have h3 : θb' * turn (sin (π * v')) < θb * turn (sin (π * v)) :=
        calc θb' * turn (sin (π * v')) < θb * turn (sin (π * v')) :=
              mul_lt_mul_of_pos_right hcon hT'
          _ ≤ θb * turn (sin (π * v)) := mul_le_mul_of_nonneg_left hT hθb.le
      linarith
    have hs : sin θb ≤ sin θb' := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθb'2 hle
    have hc : cos (π * v') < cos (π * v) :=
      cos_lt_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
    linarith
  · -- the upper level is `1`, where the angle vanishes
    rw [heq, mul_one, sin_pi, h0, mul_zero] at h1
    have hT0 : 0 < turn (sin (π * v)) := hpos _ (sin_pi_mul_pos hv (by linarith))
    have h3 := mul_pos hθb hT0
    linarith
  · -- the upper level is above `1`: then so is the lower one, and the angle `θb` decreases
    have hT' : turn (sin (π * v')) < 0 := hneg _ (sin_pi_mul_neg hgt hv')
    have hTneg : turn (sin (π * v)) < 0 := by
      by_contra hcon
      rw [not_lt] at hcon
      have h3 : 0 ≤ θb * turn (sin (π * v)) := mul_nonneg hθb.le hcon
      have h4 : θb' * turn (sin (π * v')) < 0 := mul_neg_of_pos_of_neg hθb' hT'
      linarith
    have hv1 : 1 < v := by
      by_contra hcon
      rw [not_lt] at hcon
      rcases hcon.lt_or_eq with h | h
      · have h3 := hpos _ (sin_pi_mul_pos hv h)
        linarith
      · rw [h, mul_one, sin_pi, h0] at hTneg
        exact lt_irrefl _ hTneg
    have hle : θb' ≤ θb := by
      by_contra hcon
      rw [not_le] at hcon
      have h3 : θb' * turn (sin (π * v')) < θb * turn (sin (π * v)) :=
        calc θb' * turn (sin (π * v')) < θb * turn (sin (π * v')) :=
              mul_lt_mul_of_neg_right hcon hT'
          _ ≤ θb * turn (sin (π * v)) := mul_le_mul_of_nonneg_left hT hθb.le
      linarith
    have hs : sin θb' ≤ sin θb := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθb2 hle
    have hc : cos (π * v) < cos (π * v') := by
      have e : ∀ x : ℝ, cos (π * x) = -cos (π * x - π) := fun x => by rw [cos_sub_pi, neg_neg]
      rw [e v, e v', neg_lt_neg_iff]
      exact cos_lt_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
    linarith

/-- **Bridge against bridge.**  Let `turn` be a non-decreasing profile with values in `[-1, 1]`
that vanishes at `0` and has the sign of its argument.  Two points
`(sin θb - 1/40 cos (π v), θb · turn (sin (π v)))` of the cylinder, with `0 < θb ≤ π/2` and
`1/2 < v < 3/2`, that are equal or exchanged by the involution `(μ, θ) ↦ (-μ, π - θ)` have the
same `θb` and the same `v`. -/
theorem bridge_bridge {turn : ℝ → ℝ} (hmono : Monotone turn) (h0 : turn 0 = 0)
    (hpos : ∀ x, 0 < x → 0 < turn x) (hneg : ∀ x, x < 0 → turn x < 0)
    (hle : ∀ x, |turn x| ≤ 1)
    {θb θb' v v' : ℝ} (hθb : 0 < θb) (hθb2 : θb ≤ π / 2) (hθb' : 0 < θb') (hθb'2 : θb' ≤ π / 2)
    (hv : 1 / 2 < v) (hv2 : v < 3 / 2) (hv' : 1 / 2 < v') (hv'2 : v' < 3 / 2)
    (h : (sin θb' - 1 / 40 * cos (π * v') = sin θb - 1 / 40 * cos (π * v) ∧
          sin (θb' * turn (sin (π * v'))) = sin (θb * turn (sin (π * v))) ∧
          cos (θb' * turn (sin (π * v'))) = cos (θb * turn (sin (π * v)))) ∨
        (sin θb' - 1 / 40 * cos (π * v') = -(sin θb - 1 / 40 * cos (π * v)) ∧
          sin (θb' * turn (sin (π * v'))) = sin (θb * turn (sin (π * v))) ∧
          cos (θb' * turn (sin (π * v'))) = -cos (θb * turn (sin (π * v))))) :
    θb' = θb ∧ v' = v := by
  have hπ := pi_pos
  have hcneg : ∀ x : ℝ, 1 / 2 < x → x < 3 / 2 → cos (π * x) < 0 := fun x hx hx' =>
    cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  have hμ : 0 < sin θb - 1 / 40 * cos (π * v) := by
    have h3 := hcneg v hv hv2
    have h4 := sin_pos_of_pos_of_lt_pi hθb (by linarith)
    linarith
  have hμ' : 0 < sin θb' - 1 / 40 * cos (π * v') := by
    have h3 := hcneg v' hv' hv'2
    have h4 := sin_pos_of_pos_of_lt_pi hθb' (by linarith)
    linarith
  have hmem : ∀ θ x : ℝ, 0 < θ → θ ≤ π / 2 → θ * turn x ∈ Set.Icc (-(π / 2)) (π / 2) := by
    intro θ x hθ hθ2
    have h3 := abs_le.1 (hle x)
    constructor <;> nlinarith
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, -, -⟩
  · have h3 : θb' * turn (sin (π * v')) = θb * turn (sin (π * v)) :=
      injOn_sin (hmem _ _ hθb' hθb'2) (hmem _ _ hθb hθb2) h2
    have hvv : v' = v := by
      rcases lt_trichotomy v v' with h | h | h
      · exact (bridge_level_ne hmono h0 hpos hneg hθb hθb2 hθb' hθb'2 hv.le h hv'2.le h3.symm
          h1.symm).elim
      · exact h.symm
      · exact (bridge_level_ne hmono h0 hpos hneg hθb' hθb'2 hθb hθb2 hv'.le h hv2.le h3 h1).elim
    refine ⟨?_, hvv⟩
    rw [hvv] at h1
    have h4 : sin θb' = sin θb := by linarith
    exact injOn_sin ⟨by linarith, hθb'2⟩ ⟨by linarith, hθb2⟩ h4
  · linarith

end Skein.TwicePuncturedDisc.Plumbing
