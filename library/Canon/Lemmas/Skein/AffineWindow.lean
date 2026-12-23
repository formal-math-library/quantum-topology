/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BandLengthwise

/-!
# Making lengthwise windows of bands affine

A band `b i` of a family of bands may run through a rectangle at a varying speed: for `y` in an
interval `[y₀, y₁]` the cross-section of the rectangle at `y` is the cross-section
`t ↦ b i (S y, t)` of the band, for a smooth function `S` whose derivative has one sign on the
interval.  Reparametrising the band lengthwise makes the speed constant: there is a family of
bands `b'` with the same band set in which this cross-section is `t ↦ b' i (α + κ y, t)` for
constants `α` and `κ ≠ 0`, so that the rectangle is an affine window of the band.  The other
bands, and the band `i` away from the window, are not changed, so that several windows, also of
one band, can be made affine together.

## Main results

* `Skein.AffineWindow.exists_lengthwise`: the change of the length which turns a window run
  through at varying speed into an affine one.
* `Skein.IsBandFamily.exists_affine_window`: a window of a band run through at varying speed is
  an affine window of a family of bands with the same band set.
* `Skein.IsBandFamily.exists_affine_windows`: the same for finitely many windows which, when
  they lie on one band, are apart from each other.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace AffineWindow

/-- A function whose derivative has one sign on an interval takes the interval into the interval
between its values at the ends. -/
private theorem mem_uIcc_of_deriv {S : ℝ → ℝ} {y₀ y₁ : ℝ} (hS : ContDiff ℝ ∞ S)
    (hS' : (∀ y ∈ Icc y₀ y₁, 0 < deriv S y) ∨ ∀ y ∈ Icc y₀ y₁, deriv S y < 0) {y : ℝ}
    (hy : y ∈ Icc y₀ y₁) : S y ∈ uIcc (S y₀) (S y₁) := by
  have h01 : y₀ ≤ y₁ := hy.1.trans hy.2
  rw [mem_uIcc]
  rcases hS' with hpos | hneg
  · have hmono : StrictMonoOn S (Icc y₀ y₁) :=
      strictMonoOn_of_deriv_pos (convex_Icc y₀ y₁) hS.continuous.continuousOn
        fun x hx => hpos x (interior_subset hx)
    exact Or.inl ⟨hmono.monotoneOn ⟨le_rfl, h01⟩ hy hy.1, hmono.monotoneOn hy ⟨h01, le_rfl⟩ hy.2⟩
  · have hanti : StrictAntiOn S (Icc y₀ y₁) :=
      strictAntiOn_of_deriv_neg (convex_Icc y₀ y₁) hS.continuous.continuousOn
        fun x hx => hneg x (interior_subset hx)
    exact Or.inr ⟨hanti.antitoneOn hy ⟨h01, le_rfl⟩ hy.2, hanti.antitoneOn ⟨le_rfl, h01⟩ hy hy.1⟩

/-- The affine function which takes the values `u` and `v` at the ends of an interval takes the
interval into the interval between `u` and `v`. -/
private theorem affine_mem_uIcc {y₀ y₁ : ℝ} (h : y₀ < y₁) (u v : ℝ) {y : ℝ}
    (hy : y ∈ Icc y₀ y₁) : u + (v - u) / (y₁ - y₀) * (y - y₀) ∈ uIcc u v := by
  have hL : 0 < y₁ - y₀ := sub_pos.2 h
  have e : u + (v - u) / (y₁ - y₀) * (y - y₀) = u + (v - u) * ((y - y₀) / (y₁ - y₀)) := by
    field_simp
  have h0 : 0 ≤ (y - y₀) / (y₁ - y₀) := div_nonneg (sub_nonneg.2 hy.1) hL.le
  have h1 : (y - y₀) / (y₁ - y₀) ≤ 1 := (div_le_one hL).2 (by linarith [hy.2])
  rw [e, mem_uIcc]
  rcases le_total u v with huv | huv
  · exact Or.inl ⟨by nlinarith [mul_nonneg (sub_nonneg.2 huv) h0],
      by nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 h1)]⟩
  · exact Or.inr ⟨by nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 h1)],
      by nlinarith [mul_nonneg (sub_nonneg.2 huv) h0]⟩

/-- The change of the length for a window which the band runs through forwards. -/
private theorem exists_lengthwise_of_pos {S : ℝ → ℝ} {y₀ y₁ : ℝ} (hy : y₀ < y₁)
    (hS : ContDiff ℝ ∞ S) (hS' : ∀ y ∈ Icc y₀ y₁, 0 < deriv S y) (h1 : S y₁ - S y₀ < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, 0 < deriv ρ s) ∧ (∀ s, ρ (s + 1) = ρ s + 1) ∧
      (∀ y ∈ Icc y₀ y₁, ρ (S y₀ + (S y₁ - S y₀) / (y₁ - y₀) * (y - y₀)) = S y) ∧
      ∀ s, (∀ k : ℤ, s - (k : ℝ) ∉ Ioo (S y₀ - ε) (S y₁ + ε)) → ρ s = s := by
  have hSd : Differentiable ℝ S := hS.differentiable (by simp)
  have hmono : StrictMonoOn S (Icc y₀ y₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc y₀ y₁) hS.continuous.continuousOn
      fun x hx => hS' x (interior_subset hx)
  have h01 : S y₀ < S y₁ := hmono ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy
  have hL : 0 < y₁ - y₀ := sub_pos.2 hy
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = S y₀ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = S y₁ - S y₀ := ⟨_, rfl⟩
  rw [← hc, ← ha]
  have hS1 : S y₁ = a + c := by rw [ha, hc]; ring
  rw [hS1]
  have hcpos : 0 < c := by rw [hc]; exact sub_pos.2 h01
  have hc1 : c < 1 := by rw [hc]; exact h1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = c / (y₁ - y₀) := ⟨_, rfl⟩
  rw [← hκ]
  have hκpos : 0 < κ := by rw [hκ]; exact div_pos hcpos hL
  have hκL : κ * (y₁ - y₀) = c := by
    rw [hκ]
    field_simp
  -- the window in the parameter of the band
  set F : ℝ → ℝ := fun s => S (y₀ + (s - a) / κ) with hF
  have hFs : ContDiff ℝ ∞ F :=
    hS.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const κ))
  have hFa : F a = a := by
    simp only [hF, sub_self, zero_div, add_zero]
    exact ha.symm
  have hFc : F (a + c) = a + c := by
    have e : y₀ + (a + c - a) / κ = y₁ := by
      rw [← hκL]
      field_simp
      ring
    simp only [hF, e]
    exact hS1
  have hFd : ∀ s, HasDerivAt F (deriv S (y₀ + (s - a) / κ) * (1 / κ)) s := fun s => by
    have h2 : HasDerivAt (fun s : ℝ => y₀ + (s - a) / κ) (1 / κ) s :=
      (((hasDerivAt_id s).sub_const a).div_const κ).const_add y₀
    exact (hSd _).hasDerivAt.comp s h2
  have hF' : ∀ s ∈ Icc a (a + c), 0 < deriv F s := by
    intro s hs
    rw [(hFd s).deriv]
    refine mul_pos (hS' _ ⟨?_, ?_⟩) (by positivity)
    · have : 0 ≤ (s - a) / κ := div_nonneg (by linarith [hs.1]) hκpos.le
      linarith
    · have : (s - a) / κ ≤ y₁ - y₀ := by
        rw [div_le_iff₀ hκpos, mul_comm, hκL]
        linarith [hs.2]
      linarith
  -- the room left on the circle
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε ((1 - c) / 2) := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by rw [hε']; exact lt_min hε (by linarith)
  have hε'ε : ε' ≤ ε := by rw [hε']; exact min_le_left _ _
  have hε'c : ε' ≤ (1 - c) / 2 := by rw [hε']; exact min_le_right _ _
  obtain ⟨ρ, hρs, hρpos, hρper, hρF, hρid⟩ := SmoothReparam.exists_periodic_eq_on_Icc
    (a := a) (b := a + c) (c := a - ε') (d := a + c + ε') hFs hF' (by linarith) (by linarith)
    (by linarith) (by linarith) (by rw [hFa]; linarith) (by rw [hFc]; linarith)
  refine ⟨ρ, hρs, hρpos, hρper, fun y hy' => ?_, fun s hs => ?_⟩
  · have h2 : 0 ≤ κ * (y - y₀) := mul_nonneg hκpos.le (sub_nonneg.2 hy'.1)
    have h3 : κ * (y - y₀) ≤ c := by
      rw [← hκL]
      exact mul_le_mul_of_nonneg_left (by linarith [hy'.2]) hκpos.le
    rw [hρF _ ⟨by linarith, by linarith⟩]
    have e : y₀ + (a + κ * (y - y₀) - a) / κ = y := by
      field_simp
      ring
    simp only [hF, e]
  · have hm1 : (⌊s - (a + c + ε')⌋ : ℝ) ≤ s - (a + c + ε') := Int.floor_le _
    have hm2 : s - (a + c + ε') < ⌊s - (a + c + ε')⌋ + 1 := Int.lt_floor_add_one _
    have h3 : s - ⌊s - (a + c + ε')⌋ ≤ a - ε' + 1 := by
      by_contra hcon
      rw [not_le] at hcon
      refine hs (⌊s - (a + c + ε')⌋ + 1) ⟨?_, ?_⟩
      · push_cast
        linarith
      · push_cast
        linarith
    have h4 := hρid (s - ⌊s - (a + c + ε')⌋) ⟨by linarith, h3⟩
    have h5 := SmoothReparam.apply_add_intCast hρper (s - ⌊s - (a + c + ε')⌋) ⌊s - (a + c + ε')⌋
    rw [sub_add_cancel, h4] at h5
    rw [h5]
    ring

/-- **The change of the length which makes a window affine.**  Let `S` be a smooth function
whose derivative has one sign on `[y₀, y₁]`, with `|S y₁ - S y₀| < 1`.  Then there is a smooth
function `ρ` with positive derivative which commutes with the shift by `1`, takes the value
`S y` at the point `S y₀ + (S y₁ - S y₀) / (y₁ - y₀) * (y - y₀)` for every `y` in `[y₀, y₁]`,
and fixes every point which has no translate by an integer within `ε` of the interval between
`S y₀` and `S y₁`. -/
theorem exists_lengthwise {S : ℝ → ℝ} {y₀ y₁ : ℝ} (hy : y₀ < y₁) (hS : ContDiff ℝ ∞ S)
    (hS' : (∀ y ∈ Icc y₀ y₁, 0 < deriv S y) ∨ ∀ y ∈ Icc y₀ y₁, deriv S y < 0)
    (h1 : |S y₁ - S y₀| < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, 0 < deriv ρ s) ∧ (∀ s, ρ (s + 1) = ρ s + 1) ∧
      (∀ y ∈ Icc y₀ y₁, ρ (S y₀ + (S y₁ - S y₀) / (y₁ - y₀) * (y - y₀)) = S y) ∧
      ∀ s, (∀ k : ℤ, s - (k : ℝ) ∉ Ioo (min (S y₀) (S y₁) - ε) (max (S y₀) (S y₁) + ε)) →
        ρ s = s := by
  have hSd : Differentiable ℝ S := hS.differentiable (by simp)
  have hL : y₁ - y₀ ≠ 0 := (sub_pos.2 hy).ne'
  rcases hS' with hpos | hneg
  · have hmono : StrictMonoOn S (Icc y₀ y₁) :=
      strictMonoOn_of_deriv_pos (convex_Icc y₀ y₁) hS.continuous.continuousOn
        fun x hx => hpos x (interior_subset hx)
    have h01 : S y₀ < S y₁ := hmono ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy
    rw [min_eq_left h01.le, max_eq_right h01.le]
    exact exists_lengthwise_of_pos hy hS hpos (abs_lt.1 h1).2 hε
  · have hanti : StrictAntiOn S (Icc y₀ y₁) :=
      strictAntiOn_of_deriv_neg (convex_Icc y₀ y₁) hS.continuous.continuousOn
        fun x hx => hneg x (interior_subset hx)
    have h01 : S y₁ < S y₀ := hanti ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy
    rw [min_eq_right h01.le, max_eq_left h01.le]
    have hτd : ∀ x, HasDerivAt (fun x : ℝ => S (y₀ + y₁ - x)) (-deriv S (y₀ + y₁ - x)) x :=
      fun x => by
        have h2 : HasDerivAt (fun x : ℝ => y₀ + y₁ - x) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (y₀ + y₁)
        have h3 := (hSd (y₀ + y₁ - x)).hasDerivAt.comp x h2
        rw [mul_neg, mul_one] at h3
        exact h3
    have e0 : y₀ + y₁ - y₀ = y₁ := by ring
    have e1 : y₀ + y₁ - y₁ = y₀ := by ring
    obtain ⟨ρ, hρs, hρpos, hρper, hρwin, hρid⟩ := exists_lengthwise_of_pos
      (S := fun x => S (y₀ + y₁ - x)) hy (hS.comp (contDiff_const.sub contDiff_id))
      (fun x hx => by
        rw [(hτd x).deriv]
        exact neg_pos.2 (hneg _ ⟨by linarith [hx.2], by linarith [hx.1]⟩))
      (by
        simp only [e0, e1]
        linarith [(abs_lt.1 h1).1]) hε
    simp only [e0, e1] at hρwin hρid
    refine ⟨ρ, hρs, hρpos, hρper, fun y hy' => ?_, hρid⟩
    have h2 := hρwin (y₀ + y₁ - y) ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
    have e2 : S y₁ + (S y₀ - S y₁) / (y₁ - y₀) * (y₀ + y₁ - y - y₀) =
        S y₀ + (S y₁ - S y₀) / (y₁ - y₀) * (y - y₀) := by
      field_simp
      ring
    have e3 : y₀ + y₁ - (y₀ + y₁ - y) = y := by ring
    rw [e2, e3] at h2
    exact h2

end AffineWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Making a lengthwise window affine.**  Let the band `b i` of a family of bands run through
a window at a varying speed: for `y` in `[y₀, y₁]` the cross-section of the window at `y` is
`t ↦ b i (S y, t)`, for a smooth function `S` whose derivative has one sign on `[y₀, y₁]`, with
`|S y₁ - S y₀| < 1`.  Then there is a family of bands `b'` with the same band set in which the
window is affine: its cross-section at `y` is
`t ↦ b' i (S y₀ + (S y₁ - S y₀) / (y₁ - y₀) * (y - y₀), t)`.  The other bands are not changed,
and `b' i` agrees with `b i` at the points `(s, t)` for which no translate of `s` by an integer
is within `ε` of the interval between `S y₀` and `S y₁`. -/
theorem IsBandFamily.exists_affine_window {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (i : Fin n) {S : ℝ → ℝ} {y₀ y₁ : ℝ} (hy : y₀ < y₁)
    (hS : ContDiff ℝ ∞ S)
    (hS' : (∀ y ∈ Icc y₀ y₁, 0 < deriv S y) ∨ ∀ y ∈ Icc y₀ y₁, deriv S y < 0)
    (h1 : |S y₁ - S y₀| < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧ bandSet b' = bandSet b ∧
      (∀ j, j ≠ i → b' j = b j) ∧
      (∀ y ∈ Icc y₀ y₁, ∀ t,
        b' i (S y₀ + (S y₁ - S y₀) / (y₁ - y₀) * (y - y₀), t) = b i (S y, t)) ∧
      ∀ s t, (∀ k : ℤ, s - (k : ℝ) ∉ Ioo (min (S y₀) (S y₁) - ε) (max (S y₀) (S y₁) + ε)) →
        b' i (s, t) = b i (s, t) := by
  classical
  obtain ⟨ρ, hρs, hρpos, hρper, hρwin, hρid⟩ := AffineWindow.exists_lengthwise hy hS hS' h1 hε
  have h2 : ∀ j, ContDiff ℝ ∞ (if j = i then ρ else id) := fun j => by
    by_cases hj : j = i
    · simpa [hj] using hρs
    · simpa [hj] using contDiff_id
  have h3 : ∀ j x, (if j = i then ρ else id) (x + 1) = (if j = i then ρ else id) x + 1 :=
    fun j x => by
      by_cases hj : j = i
      · simpa [hj] using hρper x
      · simp [hj]
  have h4 : ∀ j x, 0 < deriv (if j = i then ρ else id) x := fun j x => by
    by_cases hj : j = i
    · simpa [hj] using hρpos x
    · simp [hj]
  refine ⟨fun j p => b j ((if j = i then ρ else id) p.1, p.2), hb.comp_lengthwise h2 h3 h4,
    bandSet_comp_lengthwise b (fun j => (h2 j).continuous) h3, fun j hj => ?_, fun y hy' t => ?_,
    fun s t hs => ?_⟩
  · funext p
    simp [hj]
  · simp only [if_true]
    rw [hρwin y hy']
  · simp only [if_true]
    rw [hρid s hs]

/-- **Making lengthwise windows affine.**  Let bands of a family of bands run through finitely
many windows at varying speeds: for `y` in `[y₀ j, y₁ j]` the cross-section of the `j`-th window
at `y` is `t ↦ b (ι j) (S j y, t)`, for a smooth function `S j` whose derivative has one sign on
`[y₀ j, y₁ j]`, with `|S j (y₁ j) - S j (y₀ j)| < 1`.  Suppose that two windows of one band are
apart: no translate by an integer of a point between the ends `S j (y₀ j)` and `S j (y₁ j)` of
one of them is within `ε` of the interval between the ends of the other.  Then there is a
family of bands `b'` with the same band set in which all the windows are affine: the
cross-section of the `j`-th window at `y` is
`t ↦ b' (ι j) (S j (y₀ j) + (S j (y₁ j) - S j (y₀ j)) / (y₁ j - y₀ j) * (y - y₀ j), t)`.
Moreover `b' i` agrees with `b i` at the points `(s, t)` for which no translate of `s` by an
integer is within `ε` of a window of the band `i`. -/
theorem IsBandFamily.exists_affine_windows {n m : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (ι : Fin m → Fin n) {S : Fin m → ℝ → ℝ} {y₀ y₁ : Fin m → ℝ}
    (hy : ∀ j, y₀ j < y₁ j) (hS : ∀ j, ContDiff ℝ ∞ (S j))
    (hS' : ∀ j, (∀ y ∈ Icc (y₀ j) (y₁ j), 0 < deriv (S j) y) ∨
      ∀ y ∈ Icc (y₀ j) (y₁ j), deriv (S j) y < 0)
    (h1 : ∀ j, |S j (y₁ j) - S j (y₀ j)| < 1) {ε : ℝ} (hε : 0 < ε)
    (hdisj : ∀ j j', j ≠ j' → ι j = ι j' → ∀ s ∈ uIcc (S j (y₀ j)) (S j (y₁ j)), ∀ k : ℤ,
      s - (k : ℝ) ∉ Ioo (min (S j' (y₀ j')) (S j' (y₁ j')) - ε)
        (max (S j' (y₀ j')) (S j' (y₁ j')) + ε)) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧ bandSet b' = bandSet b ∧
      (∀ j, ∀ y ∈ Icc (y₀ j) (y₁ j), ∀ t,
        b' (ι j) (S j (y₀ j) + (S j (y₁ j) - S j (y₀ j)) / (y₁ j - y₀ j) * (y - y₀ j), t) =
          b (ι j) (S j y, t)) ∧
      ∀ i s t, (∀ j, ι j = i → ∀ k : ℤ, s - (k : ℝ) ∉
        Ioo (min (S j (y₀ j)) (S j (y₁ j)) - ε) (max (S j (y₀ j)) (S j (y₁ j)) + ε)) →
        b' i (s, t) = b i (s, t) := by
  induction m with
  | zero => exact ⟨b, hb, rfl, fun j => j.elim0, fun i s t _ => rfl⟩
  | succ m ih =>
    obtain ⟨b₁, hb₁, hset₁, hwin₁, hid₁⟩ := ih (fun j => ι j.castSucc)
      (S := fun j => S j.castSucc) (y₀ := fun j => y₀ j.castSucc) (y₁ := fun j => y₁ j.castSucc)
      (fun j => hy _) (fun j => hS _) (fun j => hS' _) (fun j => h1 _)
      (fun j j' hjj' hι => hdisj _ _ (fun h => hjj' (Fin.castSucc_injective _ h)) hι)
    obtain ⟨b₂, hb₂, hset₂, hne₂, hwin₂, hid₂⟩ := hb₁.exists_affine_window (ι (Fin.last m))
      (hy (Fin.last m)) (hS _) (hS' _) (h1 _) hε
    refine ⟨b₂, hb₂, hset₂.trans hset₁, fun j => ?_, fun i s t hs => ?_⟩
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro y hy' t
        rw [hwin₂ y hy' t]
        exact hid₁ _ _ _ fun j' hj' k =>
          hdisj (Fin.last m) j'.castSucc (Fin.castSucc_lt_last j').ne' hj'.symm _
            (AffineWindow.mem_uIcc_of_deriv (hS _) (hS' _) hy') k
      · intro y hy' t
        rw [← hwin₁ j' y hy' t]
        by_cases hι : ι j'.castSucc = ι (Fin.last m)
        · rw [hι]
          exact hid₂ _ _ fun k =>
            hdisj j'.castSucc (Fin.last m) (Fin.castSucc_lt_last j').ne hι _
              (AffineWindow.affine_mem_uIcc (hy _) _ _ hy') k
        · rw [hne₂ _ hι]
    · have h2 : b₂ i (s, t) = b₁ i (s, t) := by
        by_cases hi : i = ι (Fin.last m)
        · subst hi
          exact hid₂ s t (hs (Fin.last m) rfl)
        · rw [hne₂ i hi]
      rw [h2]
      exact hid₁ i s t fun j hj => hs j.castSucc hj

end Skein
