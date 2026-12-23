/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BallColumn
import Canon.Lemmas.Skein.Kauffman.Tilt
import Canon.Lemmas.Skein.Kauffman.SlideStandard
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Embedding

/-!
# Standard position of a Kauffman quadruple of Euclidean 3-space

Four framed links of `ℝ³` forming a Kauffman quadruple differ inside an oriented coordinate ball,
where they are the four standard pictures of a crossing and its smoothings.  Here the quadruple
is moved, by one slide of `ℝ³` applied to all four links, to a position in which the coordinate
ball is the identity chart and the first link projects regularly onto a plane diagram with the
crossing of the standard picture at the origin.  The slide is composed of

* the slide carrying the chart to the identity (`Skein.BallStandard.exists_isSlide_comp_eq`);
* a slide fixing the standard pictures and clearing the vertical column over the standard ball
  (`Skein.BallStandard.exists_isSlide_column`);
* a tilt, which makes the projection regular and fixes the standard pictures
  (`Skein.KauffmanSphere.exists_isProjectionOf_tilt`).

The slide only depends on the chart and on the bands of the first link; what it does to the
four links is read off by `Skein.KauffmanSphere.isStandardCrossing_of_isSlide`.

## Main results

* `Skein.KauffmanSphere.exists_tilt_regular`: a family of bands which is the standard crossing
  in the standard ball and has a free column is made to project regularly by a tilt.
* `Skein.KauffmanSphere.exists_isSlide_standard`: the slide to standard position of a family of
  bands which is the standard crossing in an oriented coordinate ball.
* `Skein.KauffmanSphere.exists_isStandardCrossing_of_isKauffmanQuadruple`: every Kauffman
  quadruple of `ℝ³` is isotopic, link by link, to one in standard position.
-/

open Set Function Metric
open scoped ContDiff Manifold Topology NNReal

open Diagram Knot.RegularProjection Skein.BallStandard

noncomputable section

namespace Skein

namespace KauffmanSphere

/-! ### Moving the pictures -/

theorem abs_apply_two_le_of_mem_crossingTangle {x : E3} (hx : x ∈ crossingTangle) :
    |x 2| ≤ 1 := by
  rcases hx with ⟨-, h2⟩ | ⟨-, h2⟩
  · rw [h2, abs_of_nonneg (hill_nonneg _)]
    exact hill_le_one _
  · rw [h2, abs_neg, abs_of_nonneg (hill_nonneg _)]
    exact hill_le_one _

theorem abs_apply_two_le_of_mem_oppositeCrossingTangle {x : E3}
    (hx : x ∈ oppositeCrossingTangle) : |x 2| ≤ 1 := by
  rcases hx with ⟨-, h2⟩ | ⟨-, h2⟩
  · rw [h2, abs_neg, abs_of_nonneg (hill_nonneg _)]
    exact hill_le_one _
  · rw [h2, abs_of_nonneg (hill_nonneg _)]
    exact hill_le_one _

/-- A slide which carries a coordinate ball to the identity chart carries a set which is a
picture in the ball to a set which is this picture in the standard ball. -/
theorem image_inter_of_chart {J φ : E3 → E3} (hJ : Injective J)
    (hJφ : ∀ x ∈ standardBall, J (φ x) = x) {S T : Set E3}
    (h : S ∩ φ '' standardBall = φ '' (T ∩ standardBall)) :
    J '' S ∩ standardBall = T ∩ standardBall := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxφ : x = φ (J x) := hJ (hJφ _ hy).symm
    have hmem : x ∈ S ∩ φ '' standardBall := ⟨hx, by rw [hxφ]; exact mem_image_of_mem φ hy⟩
    rw [h] at hmem
    obtain ⟨p, hp, rfl⟩ := hmem
    rw [hJφ p hp.2]
    exact hp
  · rintro ⟨hyT, hyB⟩
    have hmem : φ y ∈ S ∩ φ '' standardBall := by
      rw [h]
      exact mem_image_of_mem φ ⟨hyT, hyB⟩
    exact ⟨⟨φ y, hmem.1, hJφ y hyB⟩, hyB⟩

/-- A map which fixes a picture `T` in a box `B` and keeps the complement of `B` outside a
smaller box `B'` carries a set which is `T` in `B` to a set which is `T` in `B'`. -/
theorem image_inter_of_fix {Z : E3 → E3} {S T B B' : Set E3} (hB : B' ⊆ B)
    (hfix : ∀ x ∈ T ∩ B, Z x = x) (hout : ∀ x, x ∉ B → Z x ∉ B') (h : S ∩ B = T ∩ B) :
    Z '' S ∩ B' = T ∩ B' := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxB : x ∈ B := by
      by_contra hcon
      exact hout x hcon hy
    have hmem : x ∈ T ∩ B := by
      rw [← h]
      exact ⟨hx, hxB⟩
    rw [hfix x hmem] at hy ⊢
    exact ⟨hmem.1, hy⟩
  · rintro ⟨hyT, hyB⟩
    have hmem : y ∈ S ∩ B := by
      rw [h]
      exact ⟨hyT, hB hyB⟩
    exact ⟨⟨y, hmem.1, hfix y ⟨hyT, hB hyB⟩⟩, hyB⟩

/-! ### The cores inside the ball -/

/-- A band whose window is a strip `σ` of a standard picture has, near a parameter of the
window, the core of the strip as core. -/
theorem eventually_eq_strip {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) {σ : ℝ × ℝ → E3} {i₁ : Fin n} {t₁ c₁ e₁ : ℝ}
    (hc₁ : c₁ ≠ 0)
    (hstrip : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b i₁ (t₁ + c₁ * t, e₁ * s) = σ (t, s))
    {θ t : ℝ} {k : ℤ} (ht : |t| < 3) (hθ : t₁ + c₁ * t = θ / (2 * Real.pi) + k) :
    ∃ a β : ℝ, a ≠ 0 ∧ ∀ᶠ θ' in 𝓝 θ, b i₁ (θ' / (2 * Real.pi), 0) = σ (a * θ' + β, 0) := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨(2 * Real.pi * c₁)⁻¹, (k - t₁) / c₁, inv_ne_zero (mul_ne_zero hpi hc₁), ?_⟩
  have hid : ∀ θ' : ℝ, t₁ + c₁ * ((2 * Real.pi * c₁)⁻¹ * θ' + (k - t₁) / c₁) =
      θ' / (2 * Real.pi) + k := by
    intro θ'
    field_simp
    ring
  have hat : (2 * Real.pi * c₁)⁻¹ * θ + (k - t₁) / c₁ = t := by
    have h1 := hid θ
    rw [← hθ] at h1
    have h2 : c₁ * ((2 * Real.pi * c₁)⁻¹ * θ + (k - t₁) / c₁) = c₁ * t := by linarith
    exact mul_left_cancel₀ hc₁ h2
  have hcont : Continuous fun θ' : ℝ => |(2 * Real.pi * c₁)⁻¹ * θ' + (k - t₁) / c₁| := by
    fun_prop
  have hev : ∀ᶠ θ' in 𝓝 θ, |(2 * Real.pi * c₁)⁻¹ * θ' + (k - t₁) / c₁| < 3 :=
    hcont.continuousAt.eventually (gt_mem_nhds (by
      show |(2 * Real.pi * c₁)⁻¹ * θ + (k - t₁) / c₁| < 3
      rw [hat]
      exact ht))
  have hperk : ∀ (s : ℝ) (j : ℤ), b i₁ (s + j, 0) = b i₁ (s, 0) := by
    intro s j
    have hp : Function.Periodic (fun s : ℝ => b i₁ (s, 0)) 1 := fun s => hper i₁ s 0
    have := (hp.int_mul j) s
    simpa using this
  refine hev.mono fun θ' h => ?_
  have h3 := abs_lt.1 h
  rw [← hperk (θ' / (2 * Real.pi)) k, ← hid θ']
  have := hstrip _ ⟨h3.1.le, h3.2.le⟩ 0 ⟨by norm_num, by norm_num⟩
  rw [mul_zero] at this
  exact this

/-- **The cores inside the ball.**  Let `b` be a family of bands of `ℝ³` which is the standard
crossing inside the standard ball, the two bands of the crossing being lengthwise pieces of
bands of `b`.  Near a point of a core of `b` at distance less than `2` from the origin, this
core is the core of one of the two bands of the crossing, with an affine change of the
parameter. -/
theorem core_eventually_eq {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    {i₁ : Fin n} {t₁ c₁ e₁ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1)
    (hov : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * t, e₁ * s) = overStrip (t, s))
    {i₂ : Fin n} {t₂ c₂ e₂ : ℝ} (hc₂ : c₂ ≠ 0) (he₂ : |e₂| = 1)
    (hun : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * t, e₂ * s) = underStrip (t, s))
    (hint : bandSet b ∩ standardBall = crossingTangle ∩ standardBall)
    (i : Fin n) (θ : ℝ) (hθ : ‖b i (θ / (2 * Real.pi), 0)‖ < 2) :
    ∃ a β : ℝ, a ≠ 0 ∧
      ((∀ᶠ θ' in 𝓝 θ, b i (θ' / (2 * Real.pi), 0) = overStrip (a * θ' + β, 0)) ∨
        ∀ᶠ θ' in 𝓝 θ, b i (θ' / (2 * Real.pi), 0) = underStrip (a * θ' + β, 0)) := by
  have hb' := isBandFamily_iff_fderiv.1 hb
  set x : E3 := b i (θ / (2 * Real.pi), 0) with hx
  have hxB : x ∈ standardBall := fun k =>
    (abs_coord_le_norm x k).trans (by linarith)
  have hxS : x ∈ bandSet b := ⟨i, θ / (2 * Real.pi), 0, by simp, rfl⟩
  have hmem : x ∈ crossingTangle ∩ standardBall := by
    rw [← hint]
    exact ⟨hxS, hxB⟩
  rw [crossingTangle_inter_standardBall] at hmem
  have hzero : ∀ {e s : ℝ}, |e| = 1 → e * s = 0 → s = 0 := by
    intro e s he hes
    rcases mul_eq_zero.1 hes with h | h
    · rw [h] at he
      simp at he
    · exact h
  rcases hmem with ⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩ | ⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩
  · have heq : b i₁ (t₁ + c₁ * t, e₁ * s) = b i (θ / (2 * Real.pi), 0) := by
      rw [hov t ht s hs, hts]
    have hes : |e₁ * s| ≤ 1 := by
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hs
    obtain ⟨hi, hs0, k, hk⟩ := hb'.2.2.2 i₁ i _ _ _ _ hes (by simp) heq
    subst hi
    have hs0' : s = 0 := hzero he₁ hs0
    subst hs0'
    have htlt : |t| < 3 := by
      have h1 : |x 0| ≤ ‖x‖ := abs_coord_le_norm x 0
      have h0 : x 0 = t := by rw [← hts, overStrip_apply_zero]
      rw [h0] at h1
      exact lt_of_le_of_lt h1 (by linarith)
    obtain ⟨a, β, ha, hev⟩ := eventually_eq_strip hb'.2.1 hc₁ hov (θ := θ) (k := -k) htlt (by
      rw [hk]
      push_cast
      ring)
    exact ⟨a, β, ha, Or.inl hev⟩
  · have heq : b i₂ (t₂ + c₂ * t, e₂ * s) = b i (θ / (2 * Real.pi), 0) := by
      rw [hun t ht s hs, hts]
    have hes : |e₂ * s| ≤ 1 := by
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hs
    obtain ⟨hi, hs0, k, hk⟩ := hb'.2.2.2 i₂ i _ _ _ _ hes (by simp) heq
    subst hi
    have hs0' : s = 0 := hzero he₂ hs0
    subst hs0'
    have htlt : |t| < 3 := by
      have h1 : |x 1| ≤ ‖x‖ := abs_coord_le_norm x 1
      have h0 : x 1 = t := by rw [← hts, underStrip_apply_one]
      rw [h0] at h1
      exact lt_of_le_of_lt h1 (by linarith)
    obtain ⟨a, β, ha, hev⟩ := eventually_eq_strip hb'.2.1 hc₂ hun (θ := θ) (k := -k) htlt (by
      rw [hk]
      push_cast
      ring)
    exact ⟨a, β, ha, Or.inr hev⟩

/-- The heights of the cores of a family of smooth closed bands are bounded. -/
theorem exists_height_bound {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) :
    ∃ M : ℝ, 0 < M ∧ ∀ i s, |b i (s, 0) 2| ≤ M := by
  have hcont : ∀ i, Continuous fun s : ℝ => b i (s, 0) 2 := fun i =>
    (coord 2).continuous.comp ((hb i).continuous.comp (by fun_prop))
  have hex : ∀ i, ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ‖b i (s, 0) 2‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (hcont i).continuousOn
  choose C hC using hex
  refine ⟨1 + ∑ i, |C i|, by positivity, fun i s => ?_⟩
  have hp : Function.Periodic (fun s : ℝ => b i (s, 0) 2) 1 := fun s => by
    show b i (s + 1, 0) 2 = b i (s, 0) 2
    rw [hper]
  obtain ⟨y, hy, hy'⟩ := hp.exists_mem_Ico₀ one_pos s
  have h1 : |b i (s, 0) 2| ≤ C i := by
    have := hC i y ⟨hy.1, hy.2.le⟩
    rw [Real.norm_eq_abs] at this
    rw [show b i (s, 0) 2 = b i (y, 0) 2 from hy']
    exact this
  have h2 : |C i| ≤ ∑ j, |C j| :=
    Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  linarith [le_abs_self (C i)]

theorem norm_sq_eq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp

/-! ### Standard position: the projection -/

/-- The tilt along a short horizontal vector keeps the complement of the standard ball outside
the box of half-side `5/2`. -/
theorem tilt_notMem_crossBox {w : E3} (hw2 : w 2 = 0) (hwk : ∀ k, |w k| ≤ 1 / 10) {x : E3}
    (hx : x ∉ standardBall) : tilt w x ∉ crossBox := by
  intro hWx
  have hx' : ¬ ∀ k, |x k| ≤ 3 := hx
  push Not at hx'
  obtain ⟨k, hk⟩ := hx'
  have h2 : |x 2| ≤ 5 / 2 := by
    have := hWx 2
    rwa [tilt_apply_two hw2] at this
  have h3 := abs_tilt_apply_sub_le w x k
  have h4 : |x 2| * |w k| ≤ 5 / 2 * (1 / 10) :=
    mul_le_mul h2 (hwk k) (abs_nonneg _) (by norm_num)
  have h5 := hWx k
  have h6 := abs_sub_abs_le_abs_sub (x k) (tilt w x k)
  rw [abs_sub_comm] at h6
  linarith

/-- A point of the standard crossing at distance at least `2` from the origin has a horizontal
coordinate of absolute value at least `19/10`. -/
theorem le_max_abs_of_mem_crossingTangle {x : E3} (hT : x ∈ crossingTangle) (hx : 2 ≤ ‖x‖) :
    19 / 10 ≤ max |x 0| |x 1| := by
  have hn := norm_sq_eq x
  have hx0 := norm_nonneg x
  rcases hT with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha := abs_le.1 h1
    have hz : hill (x 0) = 0 := by
      by_contra hne
      have hlt : x 0 * x 0 < 1 := by
        by_contra hge
        exact hne (hill_eq_zero (not_lt.1 hge))
      have hb := hill_nonneg (x 0)
      have hc := hill_le_one (x 0)
      rw [h2] at hn
      nlinarith
    rw [h2, hz] at hn
    refine le_max_of_le_left ?_
    by_contra hcon
    rw [not_le] at hcon
    have := abs_lt.1 hcon
    nlinarith
  · have ha := abs_le.1 h1
    have hz : hill (x 1) = 0 := by
      by_contra hne
      have hlt : x 1 * x 1 < 1 := by
        by_contra hge
        exact hne (hill_eq_zero (not_lt.1 hge))
      have hb := hill_nonneg (x 1)
      have hc := hill_le_one (x 1)
      rw [h2] at hn
      nlinarith
    rw [h2, hz] at hn
    refine le_max_of_le_right ?_
    by_contra hcon
    rw [not_le] at hcon
    have := abs_lt.1 hcon
    nlinarith

/-- A point of the core of a band of the standard crossing at distance at least `19/10` from the
origin has parameter at least `19/10` in absolute value. -/
theorem le_abs_of_le_norm_sq {t : ℝ} {x : E3} (hx : 19 / 10 ≤ ‖x‖)
    (hn : ‖x‖ ^ 2 = t ^ 2 + hill t ^ 2) : 19 / 10 ≤ |t| := by
  have hz : hill t = 0 := by
    by_contra hne
    have hlt : t * t < 1 := by
      by_contra hge
      exact hne (hill_eq_zero (not_lt.1 hge))
    have hb := hill_nonneg t
    have hc := hill_le_one t
    nlinarith
  rw [hz] at hn
  by_contra hcon
  rw [not_le] at hcon
  have := abs_lt.1 hcon
  nlinarith

/-- **The projection is made regular.**  Let `b` be a family of bands of `ℝ³` which is the
standard crossing inside the standard ball, the two bands of the crossing being lengthwise pieces
of bands of `b`, such that every point of a core of `b` lies in the standard ball or off the
column over the square `|x₀|, |x₁| ≤ 3`.  For some short horizontal vector `w` the tilt along `w`
is a slide, the cores of the tilted bands project regularly onto a plane diagram, and the points
of these cores over the square of half-side `5/2` lie in the box of half-side `5/2`. -/
theorem exists_tilt_regular {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (hov : IsCrossStrip b id overStrip) (hun : IsCrossStrip b id underStrip)
    (hint : bandSet b ∩ standardBall = crossingTangle ∩ standardBall)
    (hcol : ∀ i s, b i (s, 0) ∈ standardBall ∨ 3 < |b i (s, 0) 0| ∨ 3 < |b i (s, 0) 1|) :
    ∃ w : E3, w 2 = 0 ∧ (∀ k, |w k| ≤ 1 / 10) ∧ IsSlide (tilt w) ∧
      ∃ (hb' : IsBandFamily 𝓘(ℝ, E3) fun i p => tilt w (b i p)) (D : PlaneDiagram n),
        D.IsProjectionOf (coreLink (fun i p => tilt w (b i p)) hb') ∧
        ∀ i s, |tilt w (b i (s, 0)) 0| ≤ 5 / 2 → |tilt w (b i (s, 0)) 1| ≤ 5 / 2 →
          tilt w (b i (s, 0)) ∈ crossBox := by
  obtain ⟨i₁, t₁, c₁, e₁, hc₁, he₁, hov⟩ := hov
  obtain ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hun⟩ := hun
  have hb' := isBandFamily_iff_fderiv.1 hb
  obtain ⟨M, hM, hMb⟩ := exists_height_bound hb'.1 hb'.2.1
  obtain ⟨C, hC, hslide⟩ := exists_isSlide_tilt
  have hδ : 0 < min (1 / 10) (min (1 / (2 * M)) (C / 2)) :=
    lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨w, hw2, hw0, hw1, hr1, hr2, hr3⟩ := exists_shear_regular (coreLink b hb) hδ
  have hw0b : |w 0| ≤ 1 / (2 * M) :=
    hw0.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw1b : |w 1| ≤ 1 / (2 * M) :=
    hw1.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwn : ‖w‖ ≤ C := by
    have h1 := norm_le_sum_abs w
    have h2 : |w 0| ≤ C / 2 := hw0.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : |w 1| ≤ C / 2 := hw1.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hw2, abs_zero] at h1
    linarith
  have hW := hslide w hwn
  have hwk : ∀ k : Fin 3, |w k| ≤ 1 / 10 := by
    intro k
    fin_cases k
    · exact hw0.le.trans (min_le_left _ _)
    · exact hw1.le.trans (min_le_left _ _)
    · show |w 2| ≤ 1 / 10
      rw [hw2, abs_zero]
      norm_num
  have hb₃ : IsBandFamily 𝓘(ℝ, E3) fun i p => tilt w (b i p) :=
    hb.comp_of_preserves hW.contMDiff hW.2.1 hW.preserves
  -- the tilt moves a horizontal coordinate of a point of a core by at most `1/2`
  have hmove : ∀ i s (k : Fin 3), |w k| ≤ 1 / (2 * M) →
      |b i (s, 0) k| - 1 / 2 ≤ |tilt w (b i (s, 0)) k| := by
    intro i s k hk
    have h3 := abs_tilt_apply_sub_le w (b i (s, 0)) k
    have h4 : |b i (s, 0) 2| * |w k| ≤ M * (1 / (2 * M)) :=
      mul_le_mul (hMb i s) hk (abs_nonneg _) hM.le
    have h5 : M * (1 / (2 * M)) = 1 / 2 := by field_simp
    have h6 := abs_sub_abs_le_abs_sub (b i (s, 0) k) (tilt w (b i (s, 0)) k)
    rw [abs_sub_comm] at h6
    linarith
  have hcore : ∀ i s, b i (s, 0) ∈ standardBall → b i (s, 0) ∈ crossingTangle := by
    intro i s hin
    have hmem : b i (s, 0) ∈ crossingTangle ∩ standardBall := by
      rw [← hint]
      exact ⟨⟨i, s, 0, by simp, rfl⟩, hin⟩
    exact hmem.1
  have hin : ∀ i θ, ‖coreLink b hb i θ‖ < 2 → ∃ a β : ℝ, a ≠ 0 ∧
      ((∀ᶠ θ' in 𝓝 θ, coreLink b hb i θ' = overStrip (a * θ' + β, 0)) ∨
        ∀ᶠ θ' in 𝓝 θ, coreLink b hb i θ' = underStrip (a * θ' + β, 0)) :=
    fun i θ hθ => core_eventually_eq hb hc₁ he₁ hov hc₂ he₂ hun hint i θ hθ
  have hout : ∀ i θ, 19 / 10 ≤ ‖coreLink b hb i θ‖ →
      19 / 10 ≤ max |coreLink (fun i p => tilt w (b i p)) hb₃ i θ 0|
        |coreLink (fun i p => tilt w (b i p)) hb₃ i θ 1| := by
    intro i θ hθ
    have hK' : coreLink (fun i p => tilt w (b i p)) hb₃ i θ = tilt w (coreLink b hb i θ) := rfl
    have hx : coreLink b hb i θ = b i (θ / (2 * Real.pi), 0) := rfl
    rcases hcol i (θ / (2 * Real.pi)) with hball | hfar | hfar
    · have hT := hcore i _ hball
      rw [← hx] at hT
      rw [hK', tilt_of_mem_crossingTangle w hT]
      rcases lt_or_ge ‖coreLink b hb i θ‖ 2 with hlt | hge
      · obtain ⟨a, β, -, hc⟩ := hin i θ hlt
        rcases hc with hc | hc
        · have e : coreLink b hb i θ = overStrip (a * θ + β, 0) := hc.self_of_nhds
          have hn := norm_sq_overStrip (a * θ + β)
          rw [← e] at hn
          have ht := le_abs_of_le_norm_sq hθ hn
          rw [e, overStrip_apply_zero]
          exact le_max_of_le_left ht
        · have e : coreLink b hb i θ = underStrip (a * θ + β, 0) := hc.self_of_nhds
          have hn := norm_sq_underStrip (a * θ + β)
          rw [← e] at hn
          have ht := le_abs_of_le_norm_sq hθ hn
          rw [e, underStrip_apply_one]
          exact le_max_of_le_right ht
      · exact le_max_abs_of_mem_crossingTangle hT hge
    · have := hmove i (θ / (2 * Real.pi)) 0 hw0b
      rw [hK', hx]
      exact le_max_of_le_left (by linarith)
    · have := hmove i (θ / (2 * Real.pi)) 1 hw1b
      rw [hK', hx]
      exact le_max_of_le_right (by linarith)
  obtain ⟨D, hD⟩ := exists_isProjectionOf_tilt (coreLink b hb)
    (coreLink (fun i p => tilt w (b i p)) hb₃) (fun _ _ => rfl) hr1 hr2 hr3 hin hout
  refine ⟨w, hw2, hwk, hW, hb₃, D, hD, fun i s h0 h1 => ?_⟩
  rcases hcol i s with hball | hfar | hfar
  · have hT := hcore i s hball
    rw [tilt_of_mem_crossingTangle w hT] at h0 h1 ⊢
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact (abs_apply_two_le_of_mem_crossingTangle hT).trans (by norm_num)
  · have := hmove i s 0 hw0b
    linarith
  · have := hmove i s 1 hw1b
    linarith

/-! ### Standard position -/

/-- **The slide to standard position.**  Let `b` be a family of bands of `ℝ³` which is the
standard crossing in an oriented coordinate ball `φ`, the two bands of the crossing being
lengthwise pieces of bands of `b`.  Some slide `J` of `ℝ³` undoes the chart on the four standard
pictures in the standard ball, sends the complement of the coordinate ball outside the box of
half-side `5/2` and the points of the cores of `b` outside the coordinate ball off the column
over the shadow square of the box, and makes the projection regular: the cores of the bands
`J ∘ b` project onto a plane diagram. -/
theorem exists_isSlide_standard {φ : E3 → E3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) (hover : IsCrossStrip b φ overStrip)
    (hunder : IsCrossStrip b φ underStrip)
    (hp : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) :
    ∃ J : E3 → E3, IsSlide J ∧
      (∀ p ∈ standardBall,
        p ∈ crossingTangle ∪ oppositeCrossingTangle ∪ zeroSmoothing ∪ inftySmoothing →
          J (φ p) = p) ∧
      (∀ y, y ∉ φ '' standardBall → J y ∉ crossBox) ∧
      (∀ i s, b i (s, 0) ∉ φ '' standardBall →
        5 / 2 < |J (b i (s, 0)) 0| ∨ 5 / 2 < |J (b i (s, 0)) 1|) ∧
      ∀ hb' : IsBandFamily 𝓘(ℝ, E3) fun i p => J (b i p),
        ∃ D : PlaneDiagram n, D.IsProjectionOf (coreLink (fun i p => J (b i p)) hb') := by
  obtain ⟨i₁, t₁, c₁, e₁, hc₁, he₁, hov⟩ := hover
  obtain ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hun⟩ := hunder
  -- the chart becomes the identity
  obtain ⟨J₁, hJ₁, hJφ⟩ := exists_isSlide_comp_eq hφ
  have hJ₁out : ∀ y, y ∉ φ '' standardBall → J₁ y ∉ standardBall := fun y hy hin =>
    hy ⟨J₁ y, hin, hJ₁.2.1 (hJφ _ hin)⟩
  set b₁ : Fin n → ℝ × ℝ → E3 := fun i p => J₁ (b i p) with hb₁def
  have hb₁ : IsBandFamily 𝓘(ℝ, E3) b₁ :=
    hb.comp_of_preserves hJ₁.contMDiff hJ₁.2.1 hJ₁.preserves
  have hov₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b₁ i₁ (t₁ + c₁ * t, e₁ * s) = overStrip (t, s) := fun t ht s hs => by
    show J₁ (b i₁ (t₁ + c₁ * t, e₁ * s)) = _
    rw [hov t ht s hs, hJφ _ (overStrip_mem_standardBall ⟨ht, hs⟩)]
  have hun₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b₁ i₂ (t₂ + c₂ * t, e₂ * s) = underStrip (t, s) := fun t ht s hs => by
    show J₁ (b i₂ (t₂ + c₂ * t, e₂ * s)) = _
    rw [hun t ht s hs, hJφ _ (underStrip_mem_standardBall ⟨ht, hs⟩)]
  have hint₁ : bandSet b₁ ∩ standardBall = crossingTangle ∩ standardBall := by
    rw [hb₁def, bandSet_comp J₁ b]
    exact image_inter_of_chart hJ₁.2.1 hJφ hp
  -- the column over the standard ball is freed
  have hb₁' := isBandFamily_iff_fderiv.1 hb₁
  obtain ⟨Z, hZ, hZfix, hZout, hZcol⟩ := exists_isSlide_column hb₁'.1 hb₁'.2.1
  have hZp : ∀ x ∈ crossingTangle ∩ standardBall, Z x = x := fun x hx =>
    hZfix x (hx.2 0) (hx.2 1) ((abs_apply_two_le_of_mem_crossingTangle hx.1).trans (by norm_num))
  set b₂ : Fin n → ℝ × ℝ → E3 := fun i p => Z (b₁ i p) with hb₂def
  have hb₂ : IsBandFamily 𝓘(ℝ, E3) b₂ :=
    hb₁.comp_of_preserves hZ.contMDiff hZ.2.1 hZ.preserves
  have hint₂ : bandSet b₂ ∩ standardBall = crossingTangle ∩ standardBall := by
    rw [hb₂def, bandSet_comp Z b₁]
    exact image_inter_of_fix (Subset.refl _) hZp hZout hint₁
  have hov₂ : IsCrossStrip b₂ id overStrip := ⟨i₁, t₁, c₁, e₁, hc₁, he₁, fun t ht s hs => by
    show Z (b₁ i₁ (t₁ + c₁ * t, e₁ * s)) = _
    rw [hov₁ t ht s hs]
    exact hZp _ ⟨overStrip_mem_crossingTangle (abs_le.2 hs),
      overStrip_mem_standardBall ⟨ht, hs⟩⟩⟩
  have hun₂ : IsCrossStrip b₂ id underStrip := ⟨i₂, t₂, c₂, e₂, hc₂, he₂, fun t ht s hs => by
    show Z (b₁ i₂ (t₂ + c₂ * t, e₂ * s)) = _
    rw [hun₁ t ht s hs]
    exact hZp _ ⟨underStrip_mem_crossingTangle (abs_le.2 hs),
      underStrip_mem_standardBall ⟨ht, hs⟩⟩⟩
  have hcol₂ : ∀ i s, b₂ i (s, 0) ∈ standardBall ∨ 3 < |b₂ i (s, 0) 0| ∨
      3 < |b₂ i (s, 0) 1| := by
    intro i s
    rcases hZcol i s with hin | hout
    · left
      have hmem : b₁ i (s, 0) ∈ crossingTangle ∩ standardBall := by
        rw [← hint₁]
        exact ⟨⟨i, s, 0, by simp, rfl⟩, hin⟩
      show Z (b₁ i (s, 0)) ∈ standardBall
      rw [hZp _ hmem]
      exact hin
    · exact Or.inr hout
  -- the projection is made regular
  obtain ⟨w, hw2, hwk, hW, hb₃, D, hD, hcol'⟩ := exists_tilt_regular hb₂ hov₂ hun₂ hint₂ hcol₂
  refine ⟨tilt w ∘ Z ∘ J₁, hW.comp (hZ.comp hJ₁), fun p hpB hpT => ?_, fun y hy => ?_,
    fun i s hy => ?_, fun hb' => ⟨D, hD⟩⟩
  · show tilt w (Z (J₁ (φ p))) = p
    rw [hJφ p hpB]
    rcases hpT with ((hT | hT) | hT) | hT
    · rw [hZp p ⟨hT, hpB⟩]
      exact tilt_of_mem_crossingTangle w hT
    · rw [hZfix p (hpB 0) (hpB 1)
        ((abs_apply_two_le_of_mem_oppositeCrossingTangle hT).trans (by norm_num))]
      exact tilt_of_mem_oppositeCrossingTangle w hT
    · rw [hZfix p (hpB 0) (hpB 1) (by rw [hT.1]; norm_num)]
      exact tilt_of_apply_two_eq_zero w hT.1
    · rw [hZfix p (hpB 0) (hpB 1) (by rw [hT.1]; norm_num)]
      exact tilt_of_apply_two_eq_zero w hT.1
  · exact tilt_notMem_crossBox hw2 hwk (hZout _ (hJ₁out y hy))
  · have hout : tilt w (b₂ i (s, 0)) ∉ crossBox :=
      tilt_notMem_crossBox hw2 hwk (hZout _ (hJ₁out _ hy))
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact hout (hcol' i s hcon.1 hcon.2)

/-- **Every Kauffman quadruple of `ℝ³` is isotopic, link by link, to one in standard
position**: the chart of the crossing is the identity (`boxChart 0 1 1`), the image of `L₊` is
swept out by a family of bands in standard position at the crossing, with the same side of the
band up on both strands, and the four links are the four standard pictures inside the box and
agree outside it. -/
theorem exists_isStandardCrossing_of_isKauffmanQuadruple {Lp Lm L0 Li : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsKauffmanQuadruple (Manifold.Orientation.euclidean 3) Lp Lm L0 Li) :
    ∃ (Lp' Lm' L0' Li' : FramedLink 𝓘(ℝ, E3) E3) (n : ℕ) (b : Fin n → ℝ × ℝ → E3)
      (hb : IsBandFamily 𝓘(ℝ, E3) b) (D : PlaneDiagram n) (q₀ : E3) (ε η : ℝ),
      Lp.IsotopicB Lp' ∧ Lm.IsotopicB Lm' ∧ L0.IsotopicB L0' ∧ Li.IsotopicB Li' ∧
      (Lp' : Set E3) = bandSet b ∧ IsStandardCrossing b hb D q₀ ε η ∧
      SameSideUp b (boxChart q₀ ε η) ∧
      (Lm' : Set E3) ∩ boxChart q₀ ε η '' crossBox =
        boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox) ∧
      (L0' : Set E3) ∩ boxChart q₀ ε η '' crossBox =
        boxChart q₀ ε η '' (zeroSmoothing ∩ crossBox) ∧
      (Li' : Set E3) ∩ boxChart q₀ ε η '' crossBox =
        boxChart q₀ ε η '' (inftySmoothing ∩ crossBox) ∧
      bandSet b \ boxChart q₀ ε η '' crossBox = (Lm' : Set E3) \ boxChart q₀ ε η '' crossBox ∧
      bandSet b \ boxChart q₀ ε η '' crossBox = (L0' : Set E3) \ boxChart q₀ ε η '' crossBox ∧
      bandSet b \ boxChart q₀ ε η '' crossBox = (Li' : Set E3) \ boxChart q₀ ε η '' crossBox := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLp, hover, hunder⟩, -, hp, hm, h0, hi, hom, ho0, hoi⟩ := h
  obtain ⟨J, hJ, hfix, hout, hcol, hproj⟩ :=
    exists_isSlide_standard hφ hb hover hunder (by rw [← hLp]; exact hp)
  have hb' := isBandFamily_comp_of_isSlide hJ hb
  obtain ⟨D, hD⟩ := hproj hb'
  exact ⟨Lp.map J, Lm.map J, L0.map J, Li.map J, n, _, hb', D, 0, 1, 1,
    isStandardCrossing_of_isSlide hφ hb hLp hover hunder hp hm h0 hi hom ho0 hoi hJ hfix
      (fun y hy => hout y hy.2) hcol hb' hD⟩

end KauffmanSphere

end Skein
