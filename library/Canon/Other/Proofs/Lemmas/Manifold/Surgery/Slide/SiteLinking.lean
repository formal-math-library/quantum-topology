import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BandArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingBand

/-!
# The framing number of a slide at a crossing

When one summand of a band sum runs up its side of the band and the other down, windings along
the band sum add with one sign. At a crossing site this is so, and the framing number of the slid
component is the sum of the two framing numbers and twice the linking number.

## Main results

* `Canon.IsBandSum.exists_addsWindings_self`
* `Canon.SpatialFramedLink.CrossingSite.linkingMatrix_self_of_isBandedAlong`
* `Canon.SpatialFramedLink.CrossingSite.eventually_linkingMatrix_self`
-/

noncomputable section

open Set Function Filter
open scoped Topology ContDiff Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3}

/-- A loop that meets the cube in a side and runs along it at constant speed runs outside the
square between the two passages at its ends. -/
lemma IsSimpleLoop.outer_arc_of_side (hφ : IsBandChart φ) {δ : ℝ → E3} (hδ : IsSimpleLoop δ)
    {a σ t c : ℝ} (ha : |a| ≤ 1) (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c)
    (hpre : φ ⁻¹' range δ ∩ bandCube = bandSide a)
    (hrun : ∀ y, |y| ≤ 2 → δ (t + c * y) = φ (bandSideEnd a (σ * y))) :
    4 * c < 1 ∧ δ '' Ioo (t + 2 * c) (t - 2 * c + 1) = range δ \ φ '' bandSquare ∧
      (∀ u ∈ Icc (t - 2 * c + 1 - 1) (t + 2 * c), δ u ∈ φ '' bandSquare) ∧
      δ (t + 2 * c) = φ (bandSideEnd a (2 * σ)) ∧
      δ (t - 2 * c + 1) = φ (bandSideEnd a (-2 * σ)) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have habs : ∀ {y : ℝ}, |y| ≤ 2 → |σ * y| ≤ 2 := fun {y} hy => by
    rcases hσ with rfl | rfl <;> simpa using hy
  have hin : ∀ u ∈ Icc (t - 2 * c + 1 - 1) (t + 2 * c), δ u ∈ φ '' bandSquare := fun u hu => by
    have hy : |(u - t) / c| ≤ 2 := by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, abs_le]
      constructor <;> linarith [hu.1, hu.2]
    refine ⟨bandSideEnd a (σ * ((u - t) / c)), ⟨fun k => ?_, by simp [bandSideEnd]⟩, ?_⟩
    · fin_cases k
      · simpa [bandSideEnd] using ha.trans one_le_two
      · simpa [bandSideEnd] using habs hy
      · simp [bandSideEnd]
    · rw [← hrun _ hy]
      congr 1
      field_simp
      ring
  have h4 : 4 * c < 1 := by
    by_contra hle
    push Not at hle
    have hy : |-2 + 1 / c| ≤ 2 := by
      have h1 : 1 / c ≤ 4 := by rw [div_le_iff₀ hc]; linarith
      have h0 : 0 < 1 / c := one_div_pos.2 hc
      rw [abs_le]; constructor <;> linarith
    have h2 : (|(-2 : ℝ)| ≤ 2) := by norm_num
    have e : δ (t + c * (-2 + 1 / c)) = δ (t + c * -2) := by
      rw [show t + c * (-2 + 1 / c) = t + c * -2 + 1 by field_simp; ring, hδ.periodic]
    rw [hrun _ hy, hrun _ h2] at e
    have := congrArg (fun v : E3 => v 1) (hφ.injective e)
    simp only [bandSideEnd] at this
    have h := mul_left_cancel₀ hσ0 (show σ * (-2 + 1 / c) = σ * -2 by simpa using this)
    linarith [one_div_pos.2 hc]
  refine ⟨h4, Subset.antisymm ?_ ?_, hin, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨mem_range_self u, fun ⟨q, hq, e⟩ => ?_⟩
    obtain ⟨q0, q1, q2⟩ : q ∈ bandSide a := hpre ▸ ⟨⟨u, e.symm⟩, hq.1⟩
    have hy : |σ * q 1| ≤ 2 := habs q1
    have hq' : q = bandSideEnd a (σ * (σ * q 1)) := by
      ext k
      rcases hσ with rfl | rfl <;> fin_cases k <;> simp [bandSideEnd, q0, q2]
    rw [hq', ← hrun _ hy] at e
    obtain ⟨k, hk⟩ := hδ.eq_imp _ _ e
    obtain ⟨y0, y1⟩ := abs_le.1 hy
    have h0 : (0 : ℝ) < k := by nlinarith [hu.1]
    have h1 : (k : ℝ) < 1 := by nlinarith [hu.2]
    have := Int.cast_pos.1 h0
    have : k < 1 := by exact_mod_cast h1
    omega
  · rintro x ⟨hx, hn⟩
    obtain ⟨u, hu, rfl⟩ := hδ.exists_mem_Ico (t - 2 * c) hx
    exact ⟨u, ⟨lt_of_not_ge fun h => hn (hin u ⟨by linarith [hu.1], h⟩), by linarith [hu.2]⟩, rfl⟩
  · rw [show t + 2 * c = t + c * 2 by ring, hrun 2 (by norm_num), mul_comm 2 σ]
  · rw [hδ.periodic, show t - 2 * c = t + c * -2 by ring, hrun (-2) (by norm_num),
      show -2 * σ = σ * -2 by ring]

variable {γ₁ u₁ γ₂ u₂ γ u : ℝ → E3}

/-- Windings along a band sum add with one sign when the first summand runs up its side of the
band and the second runs down. -/
theorem IsBandSum.exists_addsWindings_self (H : IsBandSum φ γ₁ u₁ γ₂ u₂ γ u)
    (hy : ∀ q ∈ bandCube, φ q ∈ range γ → q 1 ≠ 0) {t₁ c₁ t₂ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (h₁ : ∀ y, |y| ≤ 2 → γ₁ (t₁ + c₁ * y) = φ (bandSideEnd (-1) y))
    (h₂ : ∀ y, |y| ≤ 2 → γ₂ (t₂ + c₂ * y) = φ (bandSideEnd 1 (-y))) :
    ∃ s : ℤˣ, AddsWindings φ γ₁ γ₂ γ s s := by
  obtain ⟨h41, him₁, hin₁, ea₁, eb₁⟩ := H.loop₁.simple.outer_arc_of_side H.chart (σ := 1)
    (by norm_num) (.inl rfl) hc₁ H.side₁ (by simpa using h₁)
  obtain ⟨h42, him₂, hin₂, ea₂, eb₂⟩ := H.loop₂.simple.outer_arc_of_side H.chart (σ := -1)
    (by norm_num) (.inr rfl) hc₂ H.side₂ (by simpa using h₂)
  obtain ⟨x, y, z, w, σ, hxy, hyz, hzw, hwx, hσ, i1, i2, ey, ez, ew, ex, hA, hB⟩ := H.exists_arcs hy
  have hγ := H.loop.simple
  obtain ⟨s₁, d₁, E₁⟩ := logExcess_congr hγ.continuous H.loop₁.simple hxy
    (show t₁ + 2 * c₁ < t₁ - 2 * c₁ + 1 by linarith) (by linarith)
    ((hγ.injOn_Ioo x).mono (Ioo_subset_Ioo_right (by linarith))) (i1.trans him₁.symm)
  obtain ⟨s₂, d₂, E₂⟩ := logExcess_congr hγ.continuous H.loop₂.simple hzw
    (show t₂ + 2 * c₂ < t₂ - 2 * c₂ + 1 by linarith) (by linarith)
    ((hγ.injOn_Ioo z).mono (Ioo_subset_Ioo_right (by linarith))) (i2.trans him₂.symm)
  have hs : s₁ = s₂ := by
    rw [ex, ea₁, eb₁, ← apply_ite φ] at d₁
    rw [ez, ea₂, eb₂, ← apply_ite φ] at d₂
    have e₁ := congrArg (fun v : E3 => v 1) (H.chart.injective d₁)
    have e₂ := congrArg (fun v : E3 => v 1) (H.chart.injective d₂)
    rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or s₂ with rfl | rfl <;>
      first
        | rfl
        | (rcases hσ with rfl | rfl <;> simp [bandSideEnd] at e₁ e₂ <;> linarith)
  refine ⟨s₁, fun {h} h0 hc {k₁ k₂ k} w₁ w₂ w' => ?_⟩
  obtain ⟨Λ, hΛ, heΛ⟩ := H.chart.exists_log h0 hc
  obtain ⟨θ₁, hθ₁, e₁, p₁⟩ := w₁
  obtain ⟨θ₂, hθ₂, e₂, p₂⟩ := w₂
  obtain ⟨θ, hθ, e, p⟩ := w'
  have outer : ∀ {δ : ℝ → E3} {η : ℝ → ℂ} {l : ℤ}, IsSimpleLoop δ → Continuous η →
      (∀ t, Complex.exp (η t) = h (δ t)) → (∀ t, η (t + 1) = η t + l * (2 * π * Complex.I)) →
      ∀ {a b : ℝ}, b - 1 ≤ a → (∀ t ∈ Icc (b - 1) a, δ t ∈ φ '' bandSquare) →
        logExcess Λ δ η a b = l * (2 * π * Complex.I) := by
    intro δ η l hδ hη heη hl a b hab hin
    have z := logExcess_eq_zero (h := h) hδ.continuous hη heη hΛ heΛ hab hin
    have hb := hl (b - 1)
    have hb' := hδ.periodic (b - 1)
    rw [sub_add_cancel] at hb hb'
    unfold logExcess at z ⊢
    rw [hb, hb']
    linear_combination -z
  have gap : ∀ {a b : ℝ}, a ≤ b → (∀ t ∈ Icc a b, γ t ∈ φ '' bandSquare) →
      logExcess Λ γ θ a b = 0 := fun hab hin =>
    logExcess_eq_zero (h := h) hγ.continuous hθ e hΛ heΛ hab hin
  have z₁ := gap hyz.le fun t ht => (hA t ht).imp fun q hq => ⟨hq.1, hq.2.1⟩
  have z₂ := gap hwx.le fun t ht => (hB t ht).imp fun q hq => ⟨hq.1, hq.2.1⟩
  have tot : logExcess Λ γ θ x y + logExcess Λ γ θ z w = k * (2 * π * Complex.I) := by
    simp only [logExcess, hγ.periodic x, p x] at z₁ z₂ ⊢
    linear_combination -z₁ - z₂
  rw [E₁ hθ hθ₁ e e₁, E₂ hθ hθ₂ e e₂, ← hs, outer H.loop₁.simple hθ₁ e₁ p₁ (by linarith) hin₁,
    outer H.loop₂.simple hθ₂ e₂ p₂ (by linarith) hin₂] at tot
  refine Int.cast_injective (α := ℂ)
    (mul_right_cancel₀ (b := 2 * π * Complex.I) (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) ?_)
  push_cast
  linear_combination -tot

namespace SpatialFramedLink.CrossingSite

variable {L B : SpatialFramedLink} {i j : Fin L.numComponents} {p : ℝ × ℝ} {r ε κ : ℝ}
  {e : Fin L.numComponents ≃ Fin B.numComponents}

/-- The framing number of a slide at a site, for a band inside it, is the sum of the two framing
numbers and twice the linking number. -/
theorem linkingMatrix_self_of_isBandedAlong (hs : L.CrossingSite i j p r) (hκ : 0 < κ)
    (hr : 2 * κ + ε ≤ r)
    (h : L.IsBandedAlong B e i j ε (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ)) :
    B.linkingMatrix (e i) (e i) =
      L.linkingMatrix i i + L.linkingMatrix j j + 2 * L.linkingMatrix i j := by
  have hε : 0 < ε := h.2.1.1
  have hmid : ∀ q ∈ bandCube, BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ q ∈ range (B.curve (e i)) →
      q 1 ≠ 0 := fun q hq hm => (h.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hm, hq⟩).1
  have hup : ∀ y, |y| ≤ 2 → L.curve i (hs.upper - ε + κ * y) =
      BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ (bandSideEnd (-1) y) := fun y hy => by
    obtain ⟨y0, y1⟩ := abs_le.1 hy
    rw [show hs.upper - ε + κ * y = hs.upper + (κ * y - ε) by ring,
      (hs.upper_eq _ (abs_le.2 ⟨by nlinarith, by nlinarith⟩)).1,
      BandAxes.crossingBand_upper _ _ (by simp [bandSideEnd])]
    ext k
    fin_cases k <;> simp [bandSideEnd] <;> ring
  have hlow : ∀ y, |y| ≤ 2 → L.pushOff j ε (hs.lower + κ * y) =
      BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ (bandSideEnd 1 (-y)) := fun y hy => by
    obtain ⟨y0, y1⟩ := abs_le.1 hy
    obtain ⟨hc, hf⟩ := hs.lower_eq (κ * y) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
    rw [pushOff, hc, hf, BandAxes.crossingBand_lower _ _ (by simp [bandSideEnd])]
    ext k
    fin_cases k <;> simp [bandSideEnd] <;> ring
  obtain ⟨s, hab⟩ := h.isBandSum.exists_addsWindings_self hmid (t₁ := hs.upper - ε)
    (t₂ := hs.lower) hκ hκ hup hlow
  have := (linkingMatrix_of_addsWindings h hab).2.2
  simpa [Int.units_mul_self] using this

/-- For all small offsets and band sizes the framing number of a slide at a site is the sum of
the two framing numbers and twice the linking number. -/
theorem eventually_linkingMatrix_self (hs : L.CrossingSite i j p r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ (B : SpatialFramedLink)
      (e : Fin L.numComponents ≃ Fin B.numComponents),
      L.IsBandedAlong B e i j ε (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ) →
        B.linkingMatrix (e i) (e i) =
          L.linkingMatrix i i + L.linkingMatrix j j + 2 * L.linkingMatrix i j := by
  filter_upwards [Ioo_mem_nhdsGT (half_pos hs.pos)] with ε hε
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r / 4 by linarith [hs.pos])] with κ hκ B e h
  exact hs.linkingMatrix_self_of_isBandedAlong hκ.1 (by linarith [hκ.2, hε.2]) h

end SpatialFramedLink.CrossingSite

end Canon

end
