/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.CutParam
import Canon.Lemmas.Skein.ComponentCount

/-!
# Changing a gated family inside a small set

A family of bands obtained from a gated family by a change inside a set `B` of the arena, over
the disc of radius `5/8`, is gated: with the same window data if the bands keep their
parameters outside `B`, with new window data if every lengthwise piece of the old bands outside
`B` is a lengthwise piece of the new bands with the same orientation.

## Main results

* `Skein.RelKauffmanCylinder.IsGated.of_eq_off`: the same parameters outside `B`.
* `Skein.RelKauffmanCylinder.IsGated.exists_of_windows_off`: windows outside `B`.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}


/-- The outer strips, for the strip parameter between `-1/8` and `9/8`, stay at the distance at
least `5/8` from the axis. -/
theorem IsOuterStrips.le_sq_add_sq (hσ : IsOuterStrips θ w σ) (l : Fin n) {x t : ℝ}
    (hx : -(1 / 8) ≤ x) (hx' : x ≤ 9 / 8) (ht : |t| ≤ 1) :
    (5 / 8) ^ 2 ≤ σ l (x, t) 0 ^ 2 + σ l (x, t) 1 ^ 2 := by
  rcases le_or_gt x (1 / 4) with h1 | h1
  · rw [hσ.start l x t h1, collar_sq_add_sq]
    nlinarith
  · rcases lt_or_ge x (3 / 4) with h2 | h2
    · have h := hσ.outside l x t h1 h2 ht
      linarith
    · rw [hσ.finish l x t h2, collar_sq_add_sq]
      nlinarith

/-- Two points of `ℝ³` with the same vertical projection lie at the same distance from the
axis. -/
theorem sq_add_sq_eq_of_vertProj_eq {p q : E3} (h : vertProj p = vertProj q) :
    p 0 ^ 2 + p 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  have h0 : p 0 = q 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simpa [vertProj] using this
  have h1 : p 1 = q 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simpa [vertProj] using this
  rw [h0, h1]

/-- In a gated family the windows and the collar pieces miss every set over the open disc of
radius `5/8`. -/
theorem IsGated.window_notMem (hσ : IsOuterStrips θ w σ) {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3}
    {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) {B : Set E3}
    (hB : ∀ p ∈ B, p 0 ^ 2 + p 1 ^ 2 < (5 / 8) ^ 2) (l : Fin n) {x t : ℝ}
    (hx : -(1 / 16) ≤ x) (hx' : x ≤ 17 / 16) (ht : |t| ≤ 1) :
    Ψ (iW l) (tW l + cW l * x, eW l * t) ∉ B := by
  intro hmem
  have h := hB _ hmem
  by_cases h01 : 0 ≤ x ∧ x ≤ 1
  · rw [hg.window l x t h01.1 h01.2 ht] at h
    exact absurd h (not_lt.2 (hσ.le_sq_add_sq l (by linarith) (by linarith) ht))
  · have hx2 : (-(1 / 16) ≤ x ∧ x ≤ 0) ∨ (1 ≤ x ∧ x ≤ 17 / 16) := by
      rcases lt_or_ge x 0 with hneg | hpos
      · exact Or.inl ⟨hx, hneg.le⟩
      · exact Or.inr ⟨le_of_not_gt fun h => h01 ⟨hpos, h.le⟩, hx'⟩
    obtain ⟨π, hπ0, hπ1, hc⟩ := hg.collar l x hx2
    rw [hc t ht] at h
    have hπt : |π * t| ≤ 1 := by
      rw [abs_mul, abs_of_pos hπ0]
      nlinarith [abs_nonneg t]
    exact absurd h (not_lt.2 (hσ.le_sq_add_sq l (by linarith) (by linarith) hπt))

/-- In a gated family the cores of the windows, the collar pieces and the transit pieces stay at
the distance at least `5/8` from the axis. -/
theorem IsGated.le_core_sq_add_sq (hσ : IsOuterStrips θ w σ) {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3}
    {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n)
    {x : ℝ} (hx : -(1 / 8) ≤ x) (hx' : x ≤ 9 / 8) :
    (5 / 8) ^ 2 ≤ Ψ (iW l) (tW l + cW l * x, 0) 0 ^ 2 + Ψ (iW l) (tW l + cW l * x, 0) 1 ^ 2 := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hs := hσ.le_sq_add_sq l hx hx' h0
  by_cases h01 : 0 ≤ x ∧ x ≤ 1
  · have h := hg.window l x 0 h01.1 h01.2 h0
    rw [mul_zero] at h
    rw [h]
    exact hs
  · by_cases hc : (-(1 / 16) ≤ x ∧ x ≤ 0) ∨ (1 ≤ x ∧ x ≤ 17 / 16)
    · obtain ⟨π, -, -, h⟩ := hg.collar l x hc
      have h' := h 0 h0
      rw [mul_zero, mul_zero] at h'
      rw [h']
      exact hs
    · have ht : (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) := by
        rcases lt_or_ge x 0 with hneg | hpos
        · exact Or.inl ⟨hx, le_of_not_gt fun h => hc (Or.inl ⟨h.le, hneg.le⟩)⟩
        · have h1 : 1 < x := lt_of_not_ge fun h => h01 ⟨hpos, h⟩
          exact Or.inr ⟨le_of_not_gt fun h => hc (Or.inr ⟨h1.le, h.le⟩), hx'⟩
      rw [sq_add_sq_eq_of_vertProj_eq (hg.transit l x ht)]
      exact hs

/-- **A change inside a small set, with the same parameters.**  Let `Ψ` be gated by the
outer strips `σ` and let `B` be a set in the arena over the open disc of radius `5/8`.  If the
bands `Ψ'` agree with `Ψ` at every parameter whose point of `Ψ` lies outside `B`, sweep out
nothing outside `B` but points of `Ψ`, and have cores with the same vertical projections, then
`Ψ'` is gated with the same window data.

The points of the strips and of the collar pieces have radius at least `11/16`, so they are not
in `B` and `Ψ'` is `Ψ` there; a point of `Ψ'` outside the windows is in `B`, hence in the arena,
or it is a point of `Ψ` outside `B`, where `Ψ'` and `Ψ` agree, so by the injectivity of `Ψ'` it
has the same parameter up to the period. -/
theorem IsGated.of_eq_off (hσ : IsOuterStrips θ w σ) {k : ℕ} {Ψ Ψ' : Fin k → ℝ × ℝ → E3}
    {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW)
    (hΨ' : IsBandFamily 𝓘(ℝ, E3) Ψ')
    {B : Set E3} (hB : ∀ p ∈ B, p ∈ arena ∧ p 0 ^ 2 + p 1 ^ 2 < (5 / 8) ^ 2)
    (hoff : ∀ i s t, |t| ≤ 1 → Ψ i (s, t) ∉ B → Ψ' i (s, t) = Ψ i (s, t))
    (hsub : bandSet Ψ' ⊆ bandSet Ψ ∪ B)
    (hproj : ∀ i s, vertProj (Ψ' i (s, 0)) = vertProj (Ψ i (s, 0))) :
    IsGated σ Ψ' iW tW cW eW := by
  have he : ∀ l t, |t| ≤ 1 → |eW l * t| ≤ 1 := fun l t ht => by
    rw [abs_mul, (hg.sign l).2, one_mul]
    exact ht
  have hwin : ∀ l x t, -(1 / 16) ≤ x → x ≤ 17 / 16 → |t| ≤ 1 →
      Ψ' (iW l) (tW l + cW l * x, eW l * t) = Ψ (iW l) (tW l + cW l * x, eW l * t) :=
    fun l x t hx hx' ht => hoff _ _ _ (he l t ht)
      (hg.window_notMem hσ (fun p hp => (hB p hp).2) l hx hx' ht)
  refine ⟨hΨ', hg.sign, fun l x t hx0 hx1 ht => ?_, fun l x hx => ?_, fun l x hx => ?_,
    fun i s t ht hnw => ?_, fun i s hnw => ?_⟩
  · rw [hwin l x t (by linarith) (by linarith) ht]
    exact hg.window l x t hx0 hx1 ht
  · obtain ⟨π, hπ0, hπ1, h⟩ := hg.collar l x hx
    refine ⟨π, hπ0, hπ1, fun t ht => ?_⟩
    rw [hwin l x t (by rcases hx with h | h <;> linarith [h.1, h.2])
      (by rcases hx with h | h <;> linarith [h.1, h.2]) ht]
    exact h t ht
  · rw [hproj]
    exact hg.transit l x hx
  · rcases hsub ⟨i, s, t, ht, rfl⟩ with ⟨i', s', t', ht', h⟩ | hb
    · by_cases hb : Ψ i' (s', t') ∈ B
      · rw [← h]
        exact (hB _ hb).1
      · have h2 : Ψ' i' (s', t') = Ψ' i (s, t) := (hoff i' s' t' ht' hb).trans h
        obtain ⟨rfl, rfl, m, rfl⟩ := hΨ'.2.2.2.1 i' i s' t' s t ht' ht h2
        rw [← h, ← hg.band.apply_add_int i' s' t' m]
        exact hg.inner _ _ _ ht' hnw
    · exact (hB _ hb).1
  · rw [sq_add_sq_eq_of_vertProj_eq (hproj i s)]
    exact hg.core i s hnw

/-- **A change inside a small set, with new parameters.**  Let `Ψ` be gated by the
outer strips `σ` and let `B` be a set in the arena over the open disc of radius `5/8` which
meets the bands of `Ψ` in full cross-sections.  Let `Ψ'` be a family of bands which sweeps out
nothing outside `B` but points of `Ψ`, such that every lengthwise full-width piece of a band of
`Ψ` outside `B` is a lengthwise piece of a band of `Ψ'`, with the same orientation of the band.
Then `Ψ'` is gated, for some window data.

The extended window `x ∈ [-1/8, 9/8]` of the strip `l` is a piece of `Ψ` outside `B` (its cores
have radius at least `5/8`, and `B` meets the bands in full cross-sections); the piece of `Ψ'`
which it is gives the new window data `tW' l = a + w' * tW l`, `cW' l = w' * cW l`,
`eW' l = e * eW l`.  A point of `Ψ'` outside `B` is a point of `Ψ` whose whole cross-section
lies outside `B`, and that cross-section is a cross-section of `Ψ'`; so by the injectivity of
`Ψ'` a point of a core of `Ψ'` outside `B` is a point of a core of `Ψ`, and if the parameter of
`Ψ` lay in a window of `Ψ`, the parameter of `Ψ'` would lie in the new window. -/
theorem IsGated.exists_of_windows_off (hσ : IsOuterStrips θ w σ) {k k' : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {Ψ' : Fin k' → ℝ × ℝ → E3} {iW : Fin n → Fin k}
    {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) (hΨ' : IsBandFamily 𝓘(ℝ, E3) Ψ')
    {B : Set E3} (hB : ∀ p ∈ B, p ∈ arena ∧ p 0 ^ 2 + p 1 ^ 2 < (5 / 8) ^ 2)
    (hsat : ∀ i s t t', |t| ≤ 1 → |t'| ≤ 1 → Ψ i (s, t) ∈ B → Ψ i (s, t') ∈ B)
    (hwin : ∀ (i : Fin k) (α β : ℝ), α ≤ β →
      (∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, Ψ i (s, t) ∉ B) →
      ∃ (i' : Fin k') (a w' e : ℝ), 0 < w' * e ∧ |e| = 1 ∧
        ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, Ψ' i' (a + w' * s, e * t) = Ψ i (s, t))
    (hsub : bandSet Ψ' ⊆ bandSet Ψ ∪ B) :
    ∃ (iW' : Fin n → Fin k') (tW' cW' eW' : Fin n → ℝ), IsGated σ Ψ' iW' tW' cW' eW' := by
  have he : ∀ l t, |t| ≤ 1 → |eW l * t| ≤ 1 := fun l t ht => by
    rw [abs_mul, (hg.sign l).2, one_mul]
    exact ht
  have he2 : ∀ l, eW l * eW l = 1 := fun l => by
    rcases (abs_eq (zero_le_one' ℝ)).1 (hg.sign l).2 with h | h <;> rw [h] <;> norm_num
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hne : ∀ l, cW l ≠ 0 := fun l h => by
    have h1 := (hg.sign l).1
    rw [h, zero_mul] at h1
    exact lt_irrefl _ h1
  -- the extended windows are pieces of the old bands outside `B`
  have hout : ∀ l x, -(1 / 8) ≤ x → x ≤ 9 / 8 → ∀ t ∈ Icc (-1 : ℝ) 1,
      Ψ (iW l) (tW l + cW l * x, t) ∉ B := by
    intro l x hx hx' t ht hmem
    have h1 := (hB _ (hsat (iW l) _ t 0 (abs_le.2 ht) h0 hmem)).2
    exact absurd h1 (not_lt.2 (hg.le_core_sq_add_sq hσ l hx hx'))
  have key : ∀ l, ∃ (i' : Fin k') (a w' e : ℝ), 0 < w' * e ∧ |e| = 1 ∧
      ∀ x, -(1 / 8) ≤ x → x ≤ 9 / 8 → ∀ t, |t| ≤ 1 →
        Ψ' i' (a + w' * (tW l + cW l * x), e * t) = Ψ (iW l) (tW l + cW l * x, t) := by
    intro l
    have hpar : ∀ s : ℝ, s = tW l + cW l * ((s - tW l) / cW l) := fun s => by
      field_simp [hne l]
      ring
    rcases lt_or_gt_of_ne (hne l) with hc | hc
    · obtain ⟨i', a, w', e, h1, h2, h3⟩ := hwin (iW l) (tW l + cW l * (9 / 8))
        (tW l + cW l * (-(1 / 8))) (by nlinarith) (fun s hs t ht => by
          rw [hpar s]
          refine hout l _ ?_ ?_ t ht
          · rw [le_div_iff_of_neg hc]
            linarith [hs.2]
          · rw [div_le_iff_of_neg hc]
            linarith [hs.1])
      exact ⟨i', a, w', e, h1, h2, fun x hx hx' t ht =>
        h3 _ ⟨by nlinarith, by nlinarith⟩ t (abs_le.1 ht)⟩
    · obtain ⟨i', a, w', e, h1, h2, h3⟩ := hwin (iW l) (tW l + cW l * (-(1 / 8)))
        (tW l + cW l * (9 / 8)) (by nlinarith) (fun s hs t ht => by
          rw [hpar s]
          refine hout l _ ?_ ?_ t ht
          · rw [le_div_iff₀ hc]
            linarith [hs.1]
          · rw [div_le_iff₀ hc]
            linarith [hs.2])
      exact ⟨i', a, w', e, h1, h2, fun x hx hx' t ht =>
        h3 _ ⟨by nlinarith, by nlinarith⟩ t (abs_le.1 ht)⟩
  choose iW' a w' e h1 h2 h3 using key
  have hwin' : ∀ l x t, -(1 / 8) ≤ x → x ≤ 9 / 8 → |t| ≤ 1 →
      Ψ' (iW' l) (a l + w' l * tW l + w' l * cW l * x, e l * eW l * t) =
        Ψ (iW l) (tW l + cW l * x, eW l * t) := by
    intro l x t hx hx' ht
    have h := h3 l x hx hx' (eW l * t) (he l t ht)
    have e1 : a l + w' l * tW l + w' l * cW l * x = a l + w' l * (tW l + cW l * x) := by ring
    rw [e1, mul_assoc]
    exact h
  have he' : ∀ l t, |t| ≤ 1 → |e l * eW l * t| ≤ 1 := fun l t ht => by
    rw [abs_mul, abs_mul, h2 l, (hg.sign l).2, one_mul, one_mul]
    exact ht
  refine ⟨iW', fun l => a l + w' l * tW l, fun l => w' l * cW l, fun l => e l * eW l, hΨ',
    fun l => ⟨?_, ?_⟩, fun l x t hx0 hx1 ht => ?_, fun l x hx => ?_, fun l x hx => ?_,
    fun i' s' t' ht' hnw => ?_, fun i' s' hnw => ?_⟩
  · have h := mul_pos (h1 l) (hg.sign l).1
    have e1 : w' l * cW l * (e l * eW l) = w' l * e l * (cW l * eW l) := by ring
    rw [e1]
    exact h
  · rw [abs_mul, h2 l, (hg.sign l).2, one_mul]
  · rw [hwin' l x t (by linarith) (by linarith) ht]
    exact hg.window l x t hx0 hx1 ht
  · obtain ⟨π, hπ0, hπ1, h⟩ := hg.collar l x hx
    refine ⟨π, hπ0, hπ1, fun t ht => ?_⟩
    rw [hwin' l x t (by rcases hx with h | h <;> linarith [h.1, h.2])
      (by rcases hx with h | h <;> linarith [h.1, h.2]) ht]
    exact h t ht
  · have h := hwin' l x 0 (by rcases hx with h | h <;> linarith [h.1, h.2])
      (by rcases hx with h | h <;> linarith [h.1, h.2]) h0
    rw [mul_zero, mul_zero] at h
    rw [h]
    exact hg.transit l x hx
  · rcases hsub ⟨i', s', t', ht', rfl⟩ with ⟨i, s, t, ht, h⟩ | hb
    · by_cases hw : InWindow iW tW cW 0 1 i s
      · exfalso
        obtain ⟨l, m, x, rfl, hx0, hx1, rfl⟩ := hw
        have h5 := hwin' l x (eW l * t) (by linarith) (by linarith) (he l t ht)
        rw [← mul_assoc (eW l), he2 l, one_mul] at h5
        rw [hg.band.apply_add_int] at h
        obtain ⟨hi, -, m', hm'⟩ := hΨ'.2.2.2.1 _ _ _ _ _ _ (he' l _ (he l t ht)) ht' (h5.trans h)
        exact hnw ⟨l, m', x, hi, hx0, hx1, hm'⟩
      · rw [← h]
        exact hg.inner i s t ht hw
    · exact (hB _ hb).1
  · rcases hsub ⟨i', s', 0, h0, rfl⟩ with ⟨i, s, t, ht, h⟩ | hb
    · by_cases hb : Ψ i (s, t) ∈ B
      · rw [← h]
        exact (hB _ hb).2
      · have hcs : ∀ s₁ ∈ Icc s s, ∀ t₁ ∈ Icc (-1 : ℝ) 1, Ψ i (s₁, t₁) ∉ B := by
          intro s₁ hs₁ t₁ ht₁ hmem
          obtain rfl : s₁ = s := le_antisymm hs₁.2 hs₁.1
          exact hb (hsat i s₁ t₁ t (abs_le.2 ht₁) ht hmem)
        obtain ⟨i'', a₁, w₁, e₁, -, he₁, h7⟩ := hwin i s s le_rfl hcs
        have h8 := (h7 s ⟨le_rfl, le_rfl⟩ t (abs_le.1 ht)).trans h
        have het : |e₁ * t| ≤ 1 := by
          rw [abs_mul, he₁, one_mul]
          exact ht
        obtain ⟨-, ht0, -⟩ := hΨ'.2.2.2.1 _ _ _ _ _ _ het h0 h8
        have t0 : t = 0 := by
          rcases mul_eq_zero.1 ht0 with h | h
          · rw [h, abs_zero] at he₁
            exact absurd he₁ zero_ne_one
          · exact h
        subst t0
        by_cases hw : InWindow iW tW cW (-(1 / 8)) (9 / 8) i s
        · exfalso
          obtain ⟨l, m, x, rfl, hx0, hx1, rfl⟩ := hw
          have h5 := hwin' l x 0 hx0 hx1 h0
          rw [mul_zero, mul_zero] at h5
          rw [hg.band.apply_add_int] at h
          obtain ⟨hi, -, m', hm'⟩ := hΨ'.2.2.2.1 _ _ _ _ _ _ h0 h0 (h5.trans h)
          exact hnw ⟨l, m', x, hi, hx0, hx1, hm'⟩
        · rw [← h]
          exact hg.core i s hw
    · exact (hB _ hb).2

end RelKauffmanCylinder

end Skein
