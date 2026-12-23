/-
Curves near the polygon of widely spaced corner data.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Basic

/-!
# Curves near a rectilinear polygon

Corner data are *spread* when different segments of one kind are at distance at least ten.  A
curve near their polygon runs, on the vertical parts, within distance two of the vertical lines
and monotonically along them, on the horizontal parts within distance two of the horizontal lines
and monotonically along them, its first coordinate not turning back next to the horizontal parts,
and rests in its first coordinate far from the ends of the vertical parts.  Such a curve has the
crossings of the polygon and no other double points, so that with levels of the parts it is the
projection of a knot.  Linear interpolations of rounded curves of different data are of this kind.

* `LowDimensionalTopology.GridPicture.IsSpread`, `IsNearCurve`: the hypotheses.
* `LowDimensionalTopology.GridPicture.IsNearCurve.sameParam_or_crosses`: the double points.
* `LowDimensionalTopology.GridPicture.IsNearCurve.isGeneric`, `exists_link`: general position and the knot
  at the heights of the levels.
-/

open Real Set Grid.RoundStair

open scoped ContDiff Manifold Real

namespace LowDimensionalTopology.GridPicture

/-- Different segments of one kind are at distance at least ten. -/
structure IsSpread (n : ℕ) (a b : ℤ → ℝ) : Prop where
  periodic_fst : ∀ q, a (q + n) = a q
  periodic_snd : ∀ q, b (q + n) = b q
  fst : ∀ q q', |a q - a q'| < 10 → (n : ℤ) ∣ q - q'
  snd : ∀ q q', |b q - b q'| < 10 → (n : ℤ) ∣ q - q'
  two_le : 2 ≤ n

/-- The pair `X`, `Y` runs near the polygon of the corner data `a`, `b`, vertical parts being
`[2q, 2q + 1]` and horizontal ones `[2q + 1, 2q + 2]`, and is within `c` of no end of a part when
it is far from the ends of the segment. -/
structure IsNearCurve (n : ℕ) (c : ℝ) (a b : ℤ → ℝ) (X Y : ℝ → ℝ) : Prop where
  periodic_fst : ∀ τ, X (τ + 2 * n) = X τ
  periodic_snd : ∀ τ, Y (τ + 2 * n) = Y τ
  contDiff_fst : ContDiff ℝ ∞ X
  contDiff_snd : ContDiff ℝ ∞ Y
  near_vertical : ∀ (q : ℤ) τ, τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1) → |X τ - a q| ≤ 2 ∧
    min (b q) (b (q + 1)) - 2 ≤ Y τ ∧ Y τ ≤ max (b q) (b (q + 1)) + 2
  near_horizontal : ∀ (q : ℤ) τ, τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2) → |Y τ - b (q + 1)| ≤ 2 ∧
    min (a q) (a (q + 1)) - 2 ≤ X τ ∧ X τ ≤ max (a q) (a (q + 1)) + 2
  move_vertical : ∀ (q : ℤ) τ, τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1) →
    0 < (b (q + 1) - b q) * deriv Y τ
  turn_horizontal : ∀ (q : ℤ) τ σ, τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2) →
    σ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2) → X τ = X σ → Y τ = Y σ → τ = σ
  ends_horizontal : ∀ (q : ℤ),
    (∀ σ ∈ Ioc (2 * (q : ℝ) + 1) (2 * q + 2),
      (a (q + 1) - a q) * X (2 * q + 1) < (a (q + 1) - a q) * X σ) ∧
    ∀ σ ∈ Ico (2 * (q : ℝ) + 1) (2 * q + 2),
      (a (q + 1) - a q) * X σ < (a (q + 1) - a q) * X (2 * q + 2)
  immersed_horizontal : ∀ (q : ℤ) τ, τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2) →
    deriv X τ ≠ 0 ∨ deriv Y τ ≠ 0
  move_crossing : ∀ (q p : ℤ) σ, Crosses a b q p → σ ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2) →
    X σ = a q → deriv X σ ≠ 0
  first_half : ∀ (q : ℤ) τ, τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1 / 2) →
    2 < |Y τ - b (q + 1)| ∧ 0 ≤ (a q - a (q - 1)) * deriv X τ
  second_half : ∀ (q : ℤ) τ, τ ∈ Icc (2 * (q : ℝ) + 1 / 2) (2 * q + 1) →
    2 < |Y τ - b q| ∧ 0 ≤ (a (q + 1) - a q) * deriv X τ
  rest_vertical : ∀ (q : ℤ) τ, τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1) →
    4 ≤ |Y τ - b q| → 4 ≤ |Y τ - b (q + 1)| →
      X τ = a q ∧ deriv X τ = 0 ∧ τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c)
  rest_horizontal : ∀ (q : ℤ) τ, τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2) →
    4 ≤ |X τ - a q| → 4 ≤ |X τ - a (q + 1)| → τ ∈ Icc (2 * (q : ℝ) + 1 + c) (2 * q + 2 - c)

variable {n : ℕ} {c : ℝ} {a b lev : ℤ → ℝ} {X Y : ℝ → ℝ} {q p : ℤ} {τ σ : ℝ}

/-- A point within two of a value and of the two-enlargement of an interval with ends at least ten
from the value: the value is strictly inside. -/
theorem strictly_of_near_interval {x v u u' : ℝ} (hx : |x - v| ≤ 2)
    (h1 : min u u' - 2 ≤ x) (h2 : x ≤ max u u' + 2) (hu : 10 ≤ |v - u|) (hu' : 10 ≤ |v - u'|) :
    Strictly v u u' ∧ 8 ≤ |x - u| ∧ 8 ≤ |x - u'| := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  refine ⟨?_, ?_, ?_⟩
  · rcases le_abs.1 hu with g | g <;> rcases le_abs.1 hu' with g' | g'
    · exfalso; rcases le_total u u' with e | e <;> simp [e] at h1 h2 <;> linarith
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exfalso; rcases le_total u u' with e | e <;> simp [e] at h1 h2 <;> linarith
  · rcases le_abs.1 hu with g | g
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  · rcases le_abs.1 hu' with g | g
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))

namespace IsNearCurve

/-- The pair has period `2nj` for all `j`. -/
theorem periodic_mul (h : IsNearCurve n c a b X Y) (τ : ℝ) (j : ℤ) :
    X (τ + 2 * ((n * j : ℤ) : ℝ)) = X τ ∧ Y (τ + 2 * ((n * j : ℤ) : ℝ)) = Y τ := by
  have e : 2 * ((n * j : ℤ) : ℝ) = (j : ℝ) * (2 * n) := by push_cast; ring
  rw [e]
  exact ⟨Function.Periodic.int_mul h.periodic_fst j τ,
    Function.Periodic.int_mul h.periodic_snd j τ⟩

/-- On an interval on which the derivative does not oppose `d`, the function does not turn back. -/
theorem le_of_deriv {f : ℝ → ℝ} {d u v : ℝ} (hf : ContDiff ℝ ∞ f) (huv : u ≤ v)
    (hd : ∀ x ∈ Ioo u v, 0 ≤ d * deriv f x) : d * f u ≤ d * f v := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  refine monotoneOn_of_deriv_nonneg (f := fun y => d * f y) (convex_Icc u v)
    (continuous_const.mul hdiff.continuous).continuousOn
    ((hdiff.const_mul d).differentiableOn) (fun x hx => ?_) (left_mem_Icc.2 huv)
    (right_mem_Icc.2 huv) huv
  rw [interior_Icc] at hx
  rw [deriv_const_mul d (hdiff x)]
  exact hd x hx

/-- On an interval on which the derivative agrees with `d`, the function moves. -/
theorem lt_of_deriv {f : ℝ → ℝ} {d u v : ℝ} (hf : ContDiff ℝ ∞ f) (huv : u < v)
    (hd : ∀ x ∈ Ioo u v, 0 < d * deriv f x) : d * f u < d * f v := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  refine strictMonoOn_of_deriv_pos (f := fun y => d * f y) (convex_Icc u v)
    (continuous_const.mul hdiff.continuous).continuousOn (fun x hx => ?_) (left_mem_Icc.2 huv.le)
    (right_mem_Icc.2 huv.le) huv
  rw [interior_Icc] at hx
  rw [deriv_const_mul d (hdiff x)]
  exact hd x hx

/-- The first coordinate separates the two parts at the corner after a vertical part. -/
theorem eq_of_corner_after (h : IsNearCurve n c a b X Y) (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1))
    (hσ : σ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2)) (hx : X τ = X σ) (hy : Y τ = Y σ) : τ = σ := by
  have hτ' : 2 * (q : ℝ) + 1 / 2 ≤ τ := by
    by_contra hlt
    have := (h.first_half q τ ⟨hτ.1, (not_le.1 hlt).le⟩).1
    rw [hy] at this
    linarith [(h.near_horizontal q σ hσ).1]
  have h1 := le_of_deriv (d := a (q + 1) - a q) h.contDiff_fst hτ.2
    fun x hx => (h.second_half q x ⟨by linarith [hx.1], hx.2.le⟩).2
  rcases hσ.1.eq_or_lt with e | hlt
  · subst e
    rcases hτ.2.eq_or_lt with e | hlt
    · exact e
    · have := lt_of_deriv (d := b (q + 1) - b q) h.contDiff_snd hlt
        fun x hx => h.move_vertical q x ⟨by linarith [hx.1, hτ.1], hx.2.le⟩
      exact absurd (congrArg (fun y => (b (q + 1) - b q) * y) hy) this.ne
  · have h2 := (h.ends_horizontal q).1 σ ⟨hlt, hσ.2⟩
    rw [hx] at h1
    linarith

/-- The first coordinate separates the two parts at the corner before a vertical part. -/
theorem eq_of_corner_before (h : IsNearCurve n c a b X Y)
    (hσ : σ ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2))
    (hτ : τ ∈ Icc (2 * (p : ℝ) + 2) (2 * p + 3)) (hx : X τ = X σ) (hy : Y τ = Y σ) : τ = σ := by
  have e2 : 2 * ((p + 1 : ℤ) : ℝ) = 2 * (p : ℝ) + 2 := by push_cast; ring
  have hτ' : τ ≤ 2 * (p : ℝ) + 2 + 1 / 2 := by
    by_contra hlt
    have := (h.second_half (p + 1) τ
      ⟨by rw [e2]; linarith [not_le.1 hlt], by rw [e2]; linarith [hτ.2]⟩).1
    rw [hy] at this
    linarith [(h.near_horizontal p σ hσ).1]
  have h1 := le_of_deriv (d := a (p + 1) - a p) h.contDiff_fst hτ.1 fun x hx => by
    have := (h.first_half (p + 1) x ⟨by rw [e2]; exact hx.1.le, by rw [e2]; linarith [hx.2]⟩).2
    rwa [add_sub_cancel_right] at this
  rcases hσ.2.eq_or_lt with e | hlt
  · subst e
    rcases hτ.1.eq_or_lt with e | hlt
    · exact e.symm
    · have := lt_of_deriv (d := b (p + 1 + 1) - b (p + 1)) h.contDiff_snd hlt fun x hx =>
        h.move_vertical (p + 1) x ⟨by rw [e2]; exact hx.1.le, by rw [e2]; linarith [hx.2, hτ.2]⟩
      exact absurd (congrArg (fun y => (b (p + 1 + 1) - b (p + 1)) * y) hy.symm) this.ne
  · have h2 := (h.ends_horizontal p).2 σ ⟨hσ.1, hlt⟩
    rw [hx] at h1
    linarith

/-- Two points of one vertical part with one image are one point. -/
theorem eq_of_same_vertical (h : IsNearCurve n c a b X Y)
    (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1)) (hσ : σ ∈ Icc (2 * (q : ℝ)) (2 * q + 1))
    (he : Y τ = Y σ) : τ = σ := by
  rcases lt_trichotomy τ σ with g | g | g
  · exact absurd (congrArg (fun y => (b (q + 1) - b q) * y) he) (lt_of_deriv h.contDiff_snd g
      fun x hx => h.move_vertical q x ⟨hτ.1.trans hx.1.le, hx.2.le.trans hσ.2⟩).ne
  · exact g
  · exact absurd (congrArg (fun y => (b (q + 1) - b q) * y) he.symm)
      (lt_of_deriv h.contDiff_snd g
        fun x hx => h.move_vertical q x ⟨hσ.1.trans hx.1.le, hx.2.le.trans hτ.2⟩).ne

/-- A vertical and a horizontal part: a corner or a crossing. -/
theorem same_or_crosses (h : IsNearCurve n c a b X Y) (hs : IsSpread n a b)
    (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1)) (hσ : σ ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2))
    (hx : X τ = X σ) (hy : Y τ = Y σ) :
    (∃ j : ℤ, τ - σ = 2 * ((n * j : ℤ) : ℝ)) ∨
      (Crosses a b q p ∧ τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c) ∧
        σ ∈ Icc (2 * (p : ℝ) + 1 + c) (2 * p + 2 - c) ∧ deriv X τ = 0 ∧ deriv X σ ≠ 0) := by
  obtain ⟨nX, nY1, nY2⟩ := h.near_vertical q τ hτ
  obtain ⟨mY, mX1, mX2⟩ := h.near_horizontal p σ hσ
  rw [hx] at nX
  rw [← hy] at mY
  have corner : ∀ r : ℤ, r = p ∨ r = p + 1 → (n : ℤ) ∣ q - r →
      ∃ j : ℤ, τ - σ = 2 * ((n * j : ℤ) : ℝ) := by
    rintro r hr ⟨j, hj⟩
    refine ⟨j, ?_⟩
    obtain ⟨e1, e2⟩ := h.periodic_mul (τ - 2 * ((n * j : ℤ) : ℝ)) j
    rw [sub_add_cancel] at e1 e2
    have hq : (q : ℝ) = r + ((n * j : ℤ) : ℝ) := by exact_mod_cast (by omega : q = r + n * j)
    rcases hr with rfl | rfl
    · have := h.eq_of_corner_after (q := r) (τ := τ - 2 * ((n * j : ℤ) : ℝ))
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hσ (e1.symm.trans hx) (e2.symm.trans hy)
      linarith
    · push_cast at hq
      have := h.eq_of_corner_before (p := p) (τ := τ - 2 * ((n * j : ℤ) : ℝ)) hσ
        ⟨by push_cast; linarith [hτ.1], by push_cast; linarith [hτ.2]⟩
        (e1.symm.trans hx) (e2.symm.trans hy)
      linarith
  by_cases d1 : |a q - a p| < 10
  · exact Or.inl (corner p (Or.inl rfl) (hs.fst _ _ d1))
  by_cases d2 : |a q - a (p + 1)| < 10
  · exact Or.inl (corner (p + 1) (Or.inr rfl) (hs.fst _ _ d2))
  by_cases d3 : |b (p + 1) - b q| < 10
  · exact Or.inl (corner (p + 1) (Or.inr rfl) (dvd_sub_comm.1 (hs.snd _ _ d3)))
  by_cases d4 : |b (p + 1) - b (q + 1)| < 10
  · exact Or.inl (corner p (Or.inl rfl) (by simpa using dvd_sub_comm.1 (hs.snd _ _ d4)))
  obtain ⟨cA, A1, A2⟩ := strictly_of_near_interval nX mX1 mX2 (not_lt.1 d1) (not_lt.1 d2)
  obtain ⟨cB, B1, B2⟩ := strictly_of_near_interval mY nY1 nY2 (not_lt.1 d3) (not_lt.1 d4)
  obtain ⟨r0, r1, r2⟩ := h.rest_vertical q τ hτ (by linarith) (by linarith)
  exact Or.inr ⟨⟨cA, cB⟩, r2, h.rest_horizontal p σ hσ (by linarith) (by linarith), r1,
    h.move_crossing q p σ ⟨cA, cB⟩ hσ (hx.symm.trans r0)⟩

/-- **The double points.** -/
theorem sameParam_or_crosses (h : IsNearCurve n c a b X Y) (hs : IsSpread n a b) {s t : ℝ}
    (hx : X s = X t) (hy : Y s = Y t) :
    (∃ j : ℤ, s - t = 2 * ((n * j : ℤ) : ℝ)) ∨ ∃ (q p : ℤ) (τ σ : ℝ),
      (s = τ ∧ t = σ ∨ t = τ ∧ s = σ) ∧ Crosses a b q p ∧
        τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c) ∧
        σ ∈ Icc (2 * (p : ℝ) + 1 + c) (2 * p + 2 - c) ∧ deriv X τ = 0 ∧ deriv X σ ≠ 0 := by
  obtain ⟨q, hq | hq⟩ := Grid.RoundStair.exists_part s <;>
    obtain ⟨p, hp | hp⟩ := Grid.RoundStair.exists_part t
  · left
    have e1 := abs_le.1 (h.near_vertical q s hq).1
    have e2 := abs_le.1 (h.near_vertical p t hp).1
    rw [hx] at e1
    obtain ⟨j, hj⟩ := hs.fst q p (abs_lt.2 ⟨by linarith, by linarith⟩)
    obtain ⟨g1, g2⟩ := h.periodic_mul t j
    have hq' : (q : ℝ) = p + ((n * j : ℤ) : ℝ) := by exact_mod_cast (by omega : q = p + n * j)
    refine ⟨j, ?_⟩
    have := h.eq_of_same_vertical (q := q) (τ := s) (σ := t + 2 * ((n * j : ℤ) : ℝ))
      hq ⟨by linarith [hp.1], by linarith [hp.2]⟩ (hy.trans g2.symm)
    linarith
  · exact (h.same_or_crosses hs hq hp hx hy).imp_right fun hh =>
      ⟨q, p, s, t, Or.inl ⟨rfl, rfl⟩, hh⟩
  · refine (h.same_or_crosses hs hp hq hx.symm hy.symm).imp ?_
      fun hh => ⟨p, q, t, s, Or.inr ⟨rfl, rfl⟩, hh⟩
    rintro ⟨j, hj⟩
    exact ⟨-j, by push_cast at hj ⊢; linarith⟩
  · left
    have e1 := abs_le.1 (h.near_horizontal q s hq).1
    have e2 := abs_le.1 (h.near_horizontal p t hp).1
    rw [hy] at e1
    obtain ⟨j, hj⟩ := hs.snd (q + 1) (p + 1) (abs_lt.2 ⟨by linarith, by linarith⟩)
    obtain ⟨g1, g2⟩ := h.periodic_mul t j
    have hq' : (q : ℝ) = p + ((n * j : ℤ) : ℝ) := by exact_mod_cast (by omega : q = p + n * j)
    refine ⟨j, ?_⟩
    have := h.turn_horizontal q s (t + 2 * ((n * j : ℤ) : ℝ))
      hq ⟨by linarith [hp.1], by linarith [hp.2]⟩ (hx.trans g1.symm) (hy.trans g2.symm)
    linarith

/-- The plane curve of a near curve, in the parameter of the circle. -/
noncomputable def plane (n : ℕ) (X Y : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[X (s / (π / n)), Y (s / (π / n))]

/-- The derivative of the plane curve. -/
theorem hasDerivAt_plane (h : IsNearCurve n c a b X Y) (s : ℝ) :
    HasDerivAt (plane n X Y)
      !₂[deriv X (s / (π / n)) * (π / n)⁻¹, deriv Y (s / (π / n)) * (π / n)⁻¹] s := by
  have e : HasDerivAt (fun t : ℝ => t / (π / n)) (π / n)⁻¹ s := by
    simpa using (hasDerivAt_id s).div_const (π / n)
  have hv : HasDerivAt (fun t => ![X (t / (π / n)), Y (t / (π / n))])
      ![deriv X (s / (π / n)) * (π / n)⁻¹, deriv Y (s / (π / n)) * (π / n)⁻¹] s :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [(h.contDiff_fst.differentiable (by simp) _).hasDerivAt.comp s e,
        (h.contDiff_snd.differentiable (by simp) _).hasDerivAt.comp s e]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s hv

/-- The plane curve is smooth and of period `2π`. -/
theorem contDiff_periodic_plane (h : IsNearCurve n c a b X Y) (hn : 0 < n) :
    ContDiff ℝ ∞ (plane n X Y) ∧ Function.Periodic (plane n X Y) (2 * π) := by
  constructor
  · rw [contDiff_euclidean]
    intro i
    have ht : ContDiff ℝ ∞ fun s : ℝ => s / (π / n) := contDiff_id.div_const _
    fin_cases i
    exacts [h.contDiff_fst.comp ht, h.contDiff_snd.comp ht]
  · intro s
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [plane]
    rw [show (s + 2 * π) / (π / n) = s / (π / n) + 2 * n by field_simp, h.periodic_fst,
      h.periodic_snd]

/-- The velocity of the plane curve vanishes nowhere. -/
theorem deriv_plane_ne_zero (h : IsNearCurve n c a b X Y) (hn : 0 < n) (s : ℝ) :
    deriv (plane n X Y) s ≠ 0 := by
  have hsc : (π / n)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne'))
  rw [(h.hasDerivAt_plane s).deriv]
  intro h0
  obtain ⟨q, hq | hq⟩ := Grid.RoundStair.exists_part (s / (π / n))
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply] at h1
    rw [mul_eq_zero, or_iff_left hsc] at h1
    have := h.move_vertical q _ hq
    simp [h1] at this
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.zero_apply] at h1 h2
    rw [mul_eq_zero, or_iff_left hsc] at h1 h2
    exact (h.immersed_horizontal q _ hq).elim (fun g => g h1) fun g => g h2

/-- The double points of the plane curve. -/
theorem plane_sameParam_or_crosses (h : IsNearCurve n c a b X Y) (hs : IsSpread n a b) (hn : 0 < n)
    {s t : ℝ} (he : plane n X Y s = plane n X Y t) :
    (∃ k : ℤ, s - t = k * (2 * π)) ∨ ∃ (q p : ℤ) (τ σ : ℝ),
      (s / (π / n) = τ ∧ t / (π / n) = σ ∨ t / (π / n) = τ ∧ s / (π / n) = σ) ∧
        Crosses a b q p ∧ τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c) ∧
        σ ∈ Icc (2 * (p : ℝ) + 1 + c) (2 * p + 2 - c) ∧ deriv X τ = 0 ∧ deriv X σ ≠ 0 := by
  rcases h.sameParam_or_crosses hs (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he)
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) he) with ⟨j, hj⟩ | hc'
  · exact Or.inl (exists_eq_add_of_div hn hj)
  · exact Or.inr hc'

/-- **A near curve is in general position.** -/
theorem isGeneric (h : IsNearCurve n c a b X Y) (hs : IsSpread n a b) (hn : 0 < n) (hc : 0 < c) :
    Reidemeister.IsGeneric (2 * π) fun _ : Fin 1 => plane n X Y where
  period_pos := by positivity
  contDiff _ := (h.contDiff_periodic_plane hn).1.of_le (by exact_mod_cast le_top)
  periodic _ := (h.contDiff_periodic_plane hn).2
  deriv_ne_zero _ := h.deriv_plane_ne_zero hn
  transversal i j s t hst := by
    rcases h.plane_sameParam_or_crosses hs hn hst.1 with
      hk | ⟨q, p, τ, σ, hcase, hX, hτ, hσ, dX, dX'⟩
    · exact absurd ⟨Subsingleton.elim i j, hk⟩ hst.2
    have hsc : (π / n)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne'))
    have d1 := h.move_vertical q τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    show Diagram.planeDet (deriv (plane n X Y) s) (deriv (plane n X Y) t) ≠ 0
    rw [(h.hasDerivAt_plane s).deriv, (h.hasDerivAt_plane t).deriv, Diagram.planeDet]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have key : deriv Y τ * (π / n)⁻¹ * (deriv X σ * (π / n)⁻¹) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (fun e => by simp [e] at d1) hsc)
        (mul_ne_zero dX' hsc)
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, dX] <;> simp only [zero_mul, mul_zero,
      zero_sub, sub_zero, neg_ne_zero] <;> first
      | exact key
      | exact fun e => key (by linarith)
  no_triple i j k s t u h1 h2 := by
    rcases h.plane_sameParam_or_crosses hs hn h1 with g1 | ⟨q, p, τ, σ, c1, -, v1, w1, -⟩
    · exact Or.inl ⟨Subsingleton.elim i j, g1⟩
    rcases h.plane_sameParam_or_crosses hs hn h2 with g2 | ⟨q', p', τ', σ', c2, -, v2, w2, -⟩
    · exact Or.inr (Or.inl ⟨Subsingleton.elim j k, g2⟩)
    rcases h.plane_sameParam_or_crosses hs hn (h1.trans h2) with
      g3 | ⟨q'', p'', τ'', σ'', c3, -, v3, w3, -⟩
    · exact Or.inr (Or.inr ⟨Subsingleton.elim i k, g3⟩)
    have excl : ∀ {q p : ℤ} {x : ℝ}, x ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c) →
        x ∈ Icc (2 * (p : ℝ) + 1 + c) (2 * p + 2 - c) → False := by
      intro q p x hv hh
      rcases le_or_gt q p with g | g
      · have : (q : ℝ) ≤ p := by exact_mod_cast g
        linarith [hv.2, hh.1]
      · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast g
        linarith [hv.1, hh.2]
    rcases c1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases c2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      rcases c3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;> subst a1 b1 a2 b2 a3 b3 <;>
      first
      | exact (excl v1 w2).elim
      | exact (excl v2 w1).elim
      | exact (excl v1 w3).elim
      | exact (excl v3 w1).elim
      | exact (excl v2 w3).elim
      | exact (excl v3 w2).elim

/-- The knot at the heights of the levels over a near curve. -/
theorem exists_link (h : IsNearCurve n c a b X Y) (hs : IsSpread n a b) (hl : IsLevels n a b lev)
    (hn : 0 < n) {K : ℝ} (hc : IsSmall K c) (hc' : 0 < c) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ s, L 0 s = !₂[plane n X Y s 0, plane n X Y s 1, level lev c (s / (π / n))]) ∧
      ∀ i s, Diagram.vertProj (L i s) = plane n X Y s := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s => !₂[plane n X Y s 0, plane n X Y s 1, level lev c (s / (π / n))] with hγ
  have hproj : (fun s => Diagram.vertProj (γ s)) = plane n X Y := by
    funext s
    ext i
    fin_cases i <;> rfl
  obtain ⟨hcd, hper'⟩ := h.contDiff_periodic_plane hn
  have ht : ContDiff ℝ ∞ fun s : ℝ => s / (π / n) := contDiff_id.div_const _
  have hsh : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun s => shift c (f s) :=
    fun hf => contDiff_shift.comp (contDiff_const.prodMk hf)
  have hw : ContDiff ℝ ∞ fun s : ℝ => weight c (s / (π / n)) :=
    smoothTransition.contDiff.comp
      (contDiff_const.add ((contDiff_sin.comp (contDiff_const.mul ht)).div_const _))
  have hsm : ContDiff ℝ ∞ γ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_euclidean.1 hcd 0
    · exact contDiff_euclidean.1 hcd 1
    · exact (hw.mul ((contDiff_stair _).comp (hsh ht))).add
        ((contDiff_const.sub hw).mul ((contDiff_stair _).comp (hsh (ht.add contDiff_const))))
  have hper : Function.Periodic γ (2 * π) := by
    intro s
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [hγ, hper' s]
    rw [show (s + 2 * π) / (π / n) = s / (π / n) + 2 * n by field_simp, periodic_level hl.periodic]
  have hder : ∀ s, deriv γ s ≠ 0 := by
    intro s h0
    refine h.deriv_plane_ne_zero hn s ?_
    rw [← hproj, Diagram.deriv_vertProj_comp (hsm.differentiable (by simp) s), h0]
    ext i
    fin_cases i <;> rfl
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π) := by
    intro s t hst
    have hp : plane n X Y s = plane n X Y t := by rw [← hproj]; simp only [hst]
    have hz : level lev c (s / (π / n)) = level lev c (t / (π / n)) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hst
    rcases h.plane_sameParam_or_crosses hs hn hp with hk | ⟨q, p, τ, σ, hcase, hX, hτ, hσ, -⟩
    · exact hk
    · refine absurd ?_ (hl.ne q p hX)
      rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        rw [e1, e2, level_vertical hc hc' hτ, level_horizontal hc hc' hσ] at hz
      · exact hz
      · exact hz.symm
  refine ⟨Knot.Link.ofContDiff (fun _ => γ) (fun _ => hsm) (fun _ => hper) (fun _ => hder)
    (fun i j s t hst => ⟨Subsingleton.elim i j, hinj s t hst⟩),
    fun _ => Knot.Link.ofContDiff_apply .., fun i s => ?_⟩
  rw [Knot.Link.ofContDiff_apply]
  exact congrFun hproj s

end IsNearCurve

end LowDimensionalTopology.GridPicture
