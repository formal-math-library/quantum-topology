/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.CrossingCut

/-!
# Windows of a band outside a crossing

A family of bands with a crossing is cut, outside the box of the crossing, into the bands which
miss the box and two strips (`Skein.KauffmanSphere.IsCrossingCut`).  A lengthwise window of a
band of the family whose core misses the box lies in one piece of the cut: its band misses the
box altogether, or the window lies on one of the two strips, between its ends.

## Main results

* `Skein.KauffmanSphere.IsCrossingCut.exists_of_window`: a window of a band whose core misses
  the box lies on a band away from the crossing or on one strip of the cut.
* `Skein.KauffmanSphere.IsCrossingCut.faceDown_of_mul_neg`: a band which carries a strip of the
  cut against the orientation of the strip passes the crossing with its face down.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A window outside the box lies in one piece of the cut.**  Let a family of bands `b` be cut,
outside the box of a crossing, into the bands `bZ`, which are bands of `b`, and the two strips
`Λ k`, which are lengthwise pieces `Λ k (x, u) = b (ι k) (a k + w k x, e k u)` of bands of `b`.
If the core of the band `b i` misses the box for all lengthwise parameters in `[α, β]`, then
`b i` is one of the bands `bZ`, or there are a strip `Λ k` on the band `b i` and an integer `N`
such that `(s - a k - N) / w k` lies strictly between the ends of the strip for all `s` in
`[α, β]`. -/
theorem IsCrossingCut.exists_of_window {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {φ : E3 → V} {m : ℕ} {bZ : Fin m → ℝ × ℝ → V}
    {Λ : Fin 2 → ℝ × ℝ → V} {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}
    (hcut : IsCrossingCut φ bZ Λ len lS lE dS dE)
    (hset : bandSet b \ φ '' crossBox =
      bandSet bZ ∪ ⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1))
    (hZ : ∀ j, ∃ i, bZ j = b i) {ι : Fin 2 → Fin n} {a w e : Fin 2 → ℝ}
    (hw : ∀ k, w k ≠ 0) (he : ∀ k, |e k| = 1)
    (hΛ : ∀ k q, Λ k q = b (ι k) (a k + w k * q.1, e k * q.2))
    {i : Fin n} {α β : ℝ} (hαβ : α ≤ β)
    (hwin : ∀ s ∈ Icc α β, b i (s, 0) ∉ φ '' crossBox) :
    (∃ j, bZ j = b i) ∨ ∃ (k : Fin 2) (N : ℤ), ι k = i ∧
      ∀ s ∈ Icc α β, (s - a k - N) / w k ∈ Ioo 0 (len k) := by
  obtain ⟨-, hper, -, hinj, -⟩ := hb
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  by_cases hex : ∃ j, bZ j = b i
  · exact Or.inl hex
  refine Or.inr ?_
  -- the parameters of the band `b i` which lie on the strip `Λ k`, `N` turns further
  set U : Fin 2 → ℤ → Set ℝ := fun k N => {s | (s - a k - N) / w k ∈ Ioo 0 (len k)} with hU
  have hUo : ∀ k N, IsOpen (U k N) := fun k N =>
    isOpen_Ioo.preimage (by fun_prop)
  -- a parameter on a strip gives a point of the core of the strip
  have hpt : ∀ (k : Fin 2) (N : ℤ) (s : ℝ), ι k = i →
      Λ k ((s - a k - N) / w k, 0) = b i (s, 0) := by
    intro k N s hk
    rw [hΛ k, hk, mul_zero, mul_div_cancel₀ _ (hw k)]
    have h1 := apply_add_int_of_periodic (hper i) N (s - N) 0
    rw [sub_add_cancel] at h1
    rw [h1]
    congr 2
    ring
  -- every parameter of the window lies on a strip
  have hcov : ∀ s ∈ Icc α β, ∃ k N, ι k = i ∧ s ∈ U k N := by
    intro s hs
    have hmem : b i (s, 0) ∈ bandSet b \ φ '' crossBox := ⟨⟨i, s, 0, h0, rfl⟩, hwin s hs⟩
    rw [hset] at hmem
    rcases hmem with ⟨j, s', t', ht', hj⟩ | hmem
    · exfalso
      obtain ⟨i', hi'⟩ := hZ j
      rw [hi'] at hj
      obtain ⟨rfl, -, -⟩ := hinj i' i s' t' s 0 ht' h0 hj
      exact hex ⟨j, hi'⟩
    · rw [mem_iUnion] at hmem
      obtain ⟨k, ⟨x, u⟩, ⟨hx, hu⟩, hxu⟩ := hmem
      have hxu' : b (ι k) (a k + w k * x, e k * u) = b i (s, 0) := (hΛ k (x, u)).symm.trans hxu
      have hu1 : |e k * u| ≤ 1 := by
        rw [abs_mul, he k, one_mul]
        exact abs_le.2 hu
      obtain ⟨hk, -, N, hN⟩ := hinj (ι k) i _ _ s 0 hu1 h0 hxu'
      refine ⟨k, N, hk, ?_⟩
      show (s - a k - N) / w k ∈ Ioo 0 (len k)
      have hxe : (s - a k - N) / w k = x := by
        rw [hN]
        field_simp [hw k]
        ring
      rw [hxe]
      exact hx
  -- the strips and the turns are told apart by the parameter
  have hdisj : ∀ k N k' N' s, ι k = i → ι k' = i → s ∈ U k N → s ∈ U k' N' →
      k = k' ∧ N = N' := by
    intro k N k' N' s hk hk' hs hs'
    have hs1 : (s - a k - N) / w k ∈ Ioo 0 (len k) := hs
    have hs2 : (s - a k' - N') / w k' ∈ Ioo 0 (len k') := hs'
    obtain ⟨rfl, hxx, -⟩ := hcut.inj k k' _ _ 0 0 hs1.1.le hs1.2.le hs2.1.le hs2.2.le h0 h0
      ((hpt k N s hk).trans (hpt k' N' s hk').symm)
    refine ⟨rfl, ?_⟩
    have h1 : (N : ℝ) = N' := by
      field_simp [hw k] at hxx
      linarith
    exact_mod_cast h1
  obtain ⟨k₀, N₀, hk₀, hα⟩ := hcov α (left_mem_Icc.2 hαβ)
  refine ⟨k₀, N₀, hk₀, ?_⟩
  -- the window is connected
  set v : Set ℝ := ⋃ (p : Fin 2 × ℤ) (_ : ι p.1 = i ∧ p ≠ (k₀, N₀)), U p.1 p.2 with hv
  have hvo : IsOpen v := isOpen_iUnion fun p => isOpen_iUnion fun _ => hUo _ _
  have huv : Disjoint (U k₀ N₀) v := by
    refine Set.disjoint_left.2 fun s hs hsv => ?_
    simp only [hv, mem_iUnion] at hsv
    obtain ⟨p, ⟨hp1, hp2⟩, hsp⟩ := hsv
    obtain ⟨h1, h2⟩ := hdisj k₀ N₀ p.1 p.2 s hk₀ hp1 hs hsp
    exact hp2 (Prod.ext h1.symm h2.symm)
  have hsub : Icc α β ⊆ U k₀ N₀ ∪ v := by
    intro s hs
    obtain ⟨k, N, hk, hsU⟩ := hcov s hs
    by_cases hp : (k, N) = (k₀, N₀)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact Or.inl hsU
    · exact Or.inr (mem_iUnion.2 ⟨(k, N), mem_iUnion.2 ⟨⟨hk, hp⟩, hsU⟩⟩)
  exact isPreconnected_Icc.subset_left_of_subset_union (hUo k₀ N₀) hvo huv hsub
    ⟨α, left_mem_Icc.2 hαβ, hα⟩

/-- Outside the hill, the flat strip along a direction of the axes is a piece of the upper band
of the standard crossing, or of its lower band, run through forwards or backwards. -/
theorem exists_flatEnd_eq_strip (d : Fin 4) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ((∀ r t : ℝ, 1 ≤ r → flatEnd (axis d) r t = overStrip (σ * r, σ * t)) ∨
        ∀ r t : ℝ, 1 ≤ r → flatEnd (axis d) r t = underStrip (σ * r, -σ * t)) := by
  have hh : ∀ r : ℝ, 1 ≤ r → hill r = 0 ∧ hill (-r) = 0 := fun r hr =>
    ⟨hill_of_one_le (by rwa [abs_of_nonneg (by linarith)]),
      hill_of_one_le (by rwa [abs_neg, abs_of_nonneg (by linarith)])⟩
  fin_cases d
  · refine ⟨1, Or.inl rfl, Or.inl fun r t hr => ext3 ?_ ?_ ?_⟩ <;>
      simp [flatEnd, axis, overStrip, (hh r hr).1]
  · refine ⟨1, Or.inl rfl, Or.inr fun r t hr => ext3 ?_ ?_ ?_⟩ <;>
      simp [flatEnd, axis, underStrip, (hh r hr).1]
    ring
  · refine ⟨-1, Or.inr rfl, Or.inl fun r t hr => ext3 ?_ ?_ ?_⟩ <;>
      simp [flatEnd, axis, overStrip, (hh r hr).2]
    ring
  · refine ⟨-1, Or.inr rfl, Or.inr fun r t hr => ext3 ?_ ?_ ?_⟩ <;>
      simp [flatEnd, axis, underStrip, (hh r hr).2]

/-- **The face of a band on a strip of a cut.**  Let a strip `Λ k` of a cut of a crossing of a
family of bands be a lengthwise piece of the band `b i`, run through with speed `w` and
transverse sign `e`.  If `w e` is negative, the band `b i` passes the crossing with its face
down: the strip leaves the box as a flat strip which is positively oriented in the plane of the
chart. -/
theorem IsCrossingCut.faceDown_of_mul_neg {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {φ : E3 → V} {m : ℕ} {bZ : Fin m → ℝ × ℝ → V}
    {Λ : Fin 2 → ℝ × ℝ → V} {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}
    (hcut : IsCrossingCut φ bZ Λ len lS lE dS dE)
    (hover : IsCrossStrip b φ overStrip) (hunder : IsCrossStrip b φ underStrip)
    {k : Fin 2} {i : Fin n} {a w e : ℝ} (he : |e| = 1)
    (hΛ : ∀ q, Λ k q = b i (a + w * q.1, e * q.2)) (hneg : w * e < 0) :
    FaceDown b φ i := by
  obtain ⟨i₁, t₁, c₁, e₁, hc₁, he₁, ho⟩ := hover
  obtain ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hu⟩ := hunder
  have hl := hcut.lS_pos k
  obtain ⟨σ, hσ, hflat⟩ := exists_flatEnd_eq_strip (dS k)
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the beginning of the strip, read with a parameter in `[-3, 3]`
  have hx : ∀ y ∈ Icc (-3 : ℝ) 3, |lS k / 6 * y| ≤ lS k / 2 ∧ 1 ≤ 5 / 2 + lS k / 6 * y / lS k ∧
      σ * (5 / 2 + lS k / 6 * y / lS k) ∈ Icc (-3 : ℝ) 3 := by
    intro y hy
    have h1 : lS k / 6 * y / lS k = y / 6 := by field_simp
    have h2 : |y| ≤ 3 := abs_le.2 hy
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith
    · rw [h1]
      linarith [hy.1]
    · rw [h1, mem_Icc, ← abs_le, abs_mul, hσa, one_mul, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]
  have hstart : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (a + w * lS k / 6 * y, e * s) =
        φ (flatEnd (axis (dS k)) (5 / 2 + lS k / 6 * y / lS k) s) := by
    intro y hy s hs
    rw [← hcut.start k (lS k / 6 * y) s (hx y hy).1 (abs_le.2 hs), hΛ]
    congr 2
    ring
  rcases hflat with hflat | hflat
  · -- the strip leaves the box along the upper band
    have hs' : ∀ s ∈ Icc (-1 : ℝ) 1, σ * s ∈ Icc (-1 : ℝ) 1 := fun s hs => by
      rw [mem_Icc, ← abs_le, abs_mul, hσa, one_mul]
      exact abs_le.2 hs
    obtain ⟨rfl, hc, hee⟩ := eq_of_strip_eq hb (t := a) (c := w * lS k / 6) (e := e)
      (t' := t₁ + c₁ * σ * (5 / 2)) (c' := c₁ * σ / 6) (e' := e₁ * σ) he
      (by rw [abs_mul, he₁, hσa, one_mul]) fun y hy s hs => by
        rw [hstart y hy s hs, hflat _ _ (hx y hy).2.1, ← ho _ (hx y hy).2.2 _ (hs' s hs)]
        congr 2
        · field_simp
          ring
        · ring
    refine ⟨t₁, c₁, e₁, hc₁, he₁, Or.inl ⟨ho, ?_⟩⟩
    have h1 : c₁ * e₁ = lS k * (w * e) := by
      have h3 : c₁ * σ = w * lS k := by linarith
      have h2 : c₁ = w * lS k * σ := by rw [← h3, mul_assoc, hσσ, mul_one]
      rw [hee, h2]
      ring
    rw [h1]
    exact mul_neg_of_pos_of_neg hl hneg
  · -- the strip leaves the box along the lower band
    have hs' : ∀ s ∈ Icc (-1 : ℝ) 1, -σ * s ∈ Icc (-1 : ℝ) 1 := fun s hs => by
      rw [mem_Icc, ← abs_le, abs_mul, abs_neg, hσa, one_mul]
      exact abs_le.2 hs
    obtain ⟨rfl, hc, hee⟩ := eq_of_strip_eq hb (t := a) (c := w * lS k / 6) (e := e)
      (t' := t₂ + c₂ * σ * (5 / 2)) (c' := c₂ * σ / 6) (e' := e₂ * -σ) he
      (by rw [abs_mul, he₂, abs_neg, hσa, one_mul]) fun y hy s hs => by
        rw [hstart y hy s hs, hflat _ _ (hx y hy).2.1, ← hu _ (hx y hy).2.2 _ (hs' s hs)]
        congr 2
        · field_simp
          ring
        · ring
    refine ⟨t₂, c₂, e₂, hc₂, he₂, Or.inr ⟨hu, ?_⟩⟩
    have h1 : c₂ * e₂ = -(lS k * (w * e)) := by
      have h3 : c₂ * σ = w * lS k := by linarith
      have h2 : c₂ = w * lS k * σ := by rw [← h3, mul_assoc, hσσ, mul_one]
      rw [hee, h2]
      ring
    rw [h1]
    exact neg_pos.2 (mul_neg_of_pos_of_neg hl hneg)

end KauffmanSphere

end Skein
