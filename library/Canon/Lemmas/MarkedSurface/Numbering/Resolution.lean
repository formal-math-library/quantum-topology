/-
Numberings and the resolutions of a crossing.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Models

/-!
# Numberings and the resolutions of a crossing

Let `K₁` and `K₂` be the two resolutions of `K` at a crossing, in a chart in which `K` is the
cross.  Outside the square of the chart the three sets agree, and a numbering of any of them
has there four values `q₁`, `q₂`, `q₃`, `q₄` on the four quadrants, of which neighbours are
different.  Such values extend over the square

* to a numbering of `K` if they exhaust `ZMod 3`: `q₂ = q₄` and `q₁ ≠ q₃`, or `q₁ = q₃` and
  `q₂ ≠ q₄`;
* to a numbering of `K₁` if `q₂ = q₄`, and to one of `K₂` if `q₁ = q₃`,

in each case in one way.  So a numbering of `K` gives one of exactly one of `K₁` and `K₂`, and
the numberings of `K₁` and `K₂` that do not arise have the checkerboard values `q₁ = q₃`,
`q₂ = q₄` and correspond to each other.  Weighted counts of numberings with weights read off
outside the chart therefore satisfy the crossing relation modulo `2`:
`MarkedSurface.sum_numbering_of_isResolution`.
-/

open Topology Filter Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M K : Set S} {χ : S → ZMod 3}

/-- The open square `|re u| + |im u| < c` is convex. -/
theorem convex_setOf_abs_add_abs_lt (c : ℝ) : Convex ℝ {u : ℂ | |u.re| + |u.im| < c} := by
  intro z hz w hw a b ha hb hab
  simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at hz hw ⊢
  have h1 := abs_add_le (a * z.re) (b * w.re)
  have h2 := abs_add_le (a * z.im) (b * w.im)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1 h2
  rcases ha.lt_or_eq with ha' | rfl
  · have h3 := mul_lt_mul_of_pos_left hz ha'
    have h4 := mul_le_mul_of_nonneg_left hw.le hb
    calc |a * z.re + b * w.re| + |a * z.im + b * w.im|
        ≤ a * (|z.re| + |z.im|) + b * (|w.re| + |w.im|) := by linarith
      _ < a * c + b * c := by linarith
      _ = c := by rw [← add_mul, hab, one_mul]
  · rw [zero_add] at hab
    subst hab
    simpa using hw

/-- An open set that contains the closed square `|re u| + |im u| ≤ 1` contains a larger open
square. -/
theorem exists_square_collar {V : Set ℂ} (hV : IsOpen V)
    (hD : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ V) :
    ∃ δ > 0, {u : ℂ | |u.re| + |u.im| < 1 + δ} ⊆ V := by
  obtain ⟨δ, hδ, hthick⟩ := isCompact_square.exists_thickening_subset_open hV hD
  refine ⟨δ, hδ, fun u hu => hthick ?_⟩
  have hu' : |u.re| + |u.im| < 1 + δ := hu
  by_cases h1 : |u.re| + |u.im| ≤ 1
  · exact Metric.self_subset_thickening hδ _ h1
  rw [not_le] at h1
  set N : ℝ := |u.re| + |u.im| with hN
  have hN0 : 0 < N := by linarith
  refine Metric.mem_thickening_iff.2 ⟨(N⁻¹ : ℝ) • u, ?_, ?_⟩
  · change |((N⁻¹ : ℝ) • u).re| + |((N⁻¹ : ℝ) • u).im| ≤ 1
    rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.2 hN0), ← mul_add, ← hN, inv_mul_cancel₀ hN0.ne']
  · have h2 : u - (N⁻¹ : ℝ) • u = ((1 - N⁻¹ : ℝ)) • u := by
      rw [sub_smul, one_smul]
    have h3 : 0 ≤ 1 - N⁻¹ := by
      have := inv_le_one_of_one_le₀ h1.le
      linarith
    rw [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg h3]
    have h4 : ‖u‖ ≤ N := Complex.norm_le_abs_re_add_abs_im u
    calc (1 - N⁻¹) * ‖u‖ ≤ (1 - N⁻¹) * N := mul_le_mul_of_nonneg_left h4 h3
      _ = N - 1 := by field_simp
      _ < δ := by linarith

/-- **Patching a numbering.**  Let `χ` be a numbering of the complement of `X`, let the set `Y`
agree with `X` outside the closed subset `D` of the open set `R`, and let `Ψ` satisfy the
conditions of a numbering of the complement of `Y` on `R` and agree with `χ` on `R` outside
`D`.  Then the function that is `Ψ` on `R` and `χ` elsewhere is a numbering of the complement of
`Y`. -/
theorem isNumberingAt_patch {X Y R D : Set S} {Ψ : S → ZMod 3} [DecidablePred (· ∈ R)]
    (hR : IsOpen R) (hD : IsClosed D) (hXY : X ∩ Dᶜ = Y ∩ Dᶜ)
    (hχ : ∀ z, IsNumberingAt M X χ z) (hΨ : ∀ z ∈ R, IsNumberingAt M Y Ψ z)
    (heq : ∀ z ∈ R, z ∉ D → Ψ z = χ z) (hDR : D ⊆ R) (z : S) :
    IsNumberingAt M Y (fun w => if w ∈ R then Ψ w else χ w) z := by
  by_cases hz : z ∈ R
  · exact (hΨ z hz).congr hR hz rfl fun w hw => if_pos hw
  · refine (hχ z).congr hD.isOpen_compl (fun h => hz (hDR h)) hXY fun w hw => ?_
    by_cases hwR : w ∈ R
    · rw [if_pos hwR, heq w hwR hw]
    · rw [if_neg hwR]

/-- **The values of a numbering around a smoothing.**  Let `K` be the smoothing `smoothing 1` in
a chart `e` whose image contains the open square `|re u| + |im u| < 1 + δ`, without marked
points in the chart.  A numbering of the complement of `K` is in the chart, over that square,
the model function of the smoothing; its three values are those at the points `(t, t)`,
`(-t, t)` and `(-t, -t)` with `t = 1 / 2 + δ / 4`, the middle one is also the value at
`(t, -t)`, and it is different from the two others. -/
theorem exists_smoothing_pattern (e : OpenPartialHomeomorph S ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hWt : {u : ℂ | |u.re| + |u.im| < 1 + δ} ⊆ e.target)
    (hK : ∀ w ∈ e.source, (w ∈ K ↔ e w ∈ smoothing 1)) (hM : ∀ w ∈ e.source, w ∉ M)
    (hχ : ∀ w ∈ e.source, |(e w).re| + |(e w).im| < 1 + δ → IsNumberingAt M K χ w) :
    χ (e.symm ⟨1 / 2 + δ / 4, -(1 / 2 + δ / 4)⟩) = χ (e.symm ⟨-(1 / 2 + δ / 4), 1 / 2 + δ / 4⟩) ∧
      χ (e.symm ⟨1 / 2 + δ / 4, 1 / 2 + δ / 4⟩) ≠ χ (e.symm ⟨-(1 / 2 + δ / 4), 1 / 2 + δ / 4⟩) ∧
      χ (e.symm ⟨-(1 / 2 + δ / 4), -(1 / 2 + δ / 4)⟩) ≠
        χ (e.symm ⟨-(1 / 2 + δ / 4), 1 / 2 + δ / 4⟩) ∧
      ∀ w ∈ e.source, |(e w).re| + |(e w).im| < 1 + δ →
        χ w = smoothModel (χ (e.symm ⟨1 / 2 + δ / 4, 1 / 2 + δ / 4⟩))
          (χ (e.symm ⟨-(1 / 2 + δ / 4), 1 / 2 + δ / 4⟩))
          (χ (e.symm ⟨-(1 / 2 + δ / 4), -(1 / 2 + δ / 4)⟩)) (e w) := by
  set t : ℝ := 1 / 2 + δ / 4 with ht
  have ht0 : 0 < t := by positivity
  set W : Set ℂ := {u : ℂ | |u.re| + |u.im| < 1 + δ} with hW
  have hWo : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have hWc : Convex ℝ W := convex_setOf_abs_add_abs_lt _
  set a := χ (e.symm ⟨t, t⟩) with ha
  set m := χ (e.symm ⟨-t, t⟩) with hm
  set c := χ (e.symm ⟨-t, -t⟩) with hc
  have hsW : ∀ x y : ℝ, |x| = t → |y| = t → (⟨x, y⟩ : ℂ) ∈ W := by
    intro x y hx hy
    change |x| + |y| < 1 + δ
    rw [hx, hy, ht]
    linarith
  have habs : |t| = t := abs_of_pos ht0
  have habs' : |-t| = t := by rw [abs_neg, habs]
  -- the middle region
  set A₀ : Set ℂ := {u : ℂ | |u.re| + |u.im| < 1} with hA₀
  set A₂ : Set ℂ := {u : ℂ | 0 < (-1 : ℝ) * u.re ∧ 0 < (1 : ℝ) * u.im} ∩ W with hA₂
  set A₄ : Set ℂ := {u : ℂ | 0 < (1 : ℝ) * u.re ∧ 0 < (-1 : ℝ) * u.im} ∩ W with hA₄
  have hmid : IsPreconnected ((A₀ ∪ A₂) ∪ A₄) := by
    have h0 : IsPreconnected A₀ := (convex_setOf_abs_add_abs_lt 1).isPreconnected
    have h2 : IsPreconnected A₂ := ((convex_quadrant (-1) 1).inter hWc).isPreconnected
    have h4 : IsPreconnected A₄ := ((convex_quadrant 1 (-1)).inter hWc).isPreconnected
    have hq : |(1 / 4 : ℝ)| + |(1 / 4 : ℝ)| < 1 := by norm_num [abs_of_pos]
    have hq' : |(1 / 4 : ℝ)| + |(1 / 4 : ℝ)| < 1 + δ := by linarith
    have h02 : IsPreconnected (A₀ ∪ A₂) :=
      IsPreconnected.union (⟨-(1 / 4), 1 / 4⟩ : ℂ) (by
        change |(-(1 / 4) : ℝ)| + |(1 / 4 : ℝ)| < 1
        rwa [abs_neg]) ⟨⟨by norm_num, by norm_num⟩, by
          change |(-(1 / 4) : ℝ)| + |(1 / 4 : ℝ)| < 1 + δ
          rwa [abs_neg]⟩ h0 h2
    exact IsPreconnected.union (⟨1 / 4, -(1 / 4)⟩ : ℂ) (Or.inl (by
        change |(1 / 4 : ℝ)| + |(-(1 / 4) : ℝ)| < 1
        rwa [abs_neg])) ⟨⟨by norm_num, by norm_num⟩, by
          change |(1 / 4 : ℝ)| + |(-(1 / 4) : ℝ)| < 1 + δ
          rwa [abs_neg]⟩ h02 h4
  have hmidW : (A₀ ∪ A₂) ∪ A₄ ⊆ W := by
    rintro u ((hu | hu) | hu)
    · have hu' : |u.re| + |u.im| < 1 := hu
      change |u.re| + |u.im| < 1 + δ
      linarith
    · exact hu.2
    · exact hu.2
  have hmidK : ∀ u ∈ (A₀ ∪ A₂) ∪ A₄, u ∉ smoothing 1 := by
    rintro u ((hu | ⟨⟨h1, h2⟩, -⟩) | ⟨⟨h1, h2⟩, -⟩)
    · exact (smoothModel_of_abs_lt (a := a) (m := m) (c := c) hu).1
    · exact (smoothModel_of_mul_neg (a := a) (m := m) (c := c)
        (mul_neg_of_neg_of_pos (by linarith) (by linarith))).1
    · exact (smoothModel_of_mul_neg (a := a) (m := m) (c := c)
        (mul_neg_of_pos_of_neg (by linarith) (by linarith))).1
  have hs2 : (⟨-t, t⟩ : ℂ) ∈ (A₀ ∪ A₂) ∪ A₄ :=
    Or.inl (Or.inr ⟨⟨by simpa using ht0, by simpa using ht0⟩, hsW _ _ habs' habs⟩)
  have hs4 : (⟨t, -t⟩ : ℂ) ∈ (A₀ ∪ A₂) ∪ A₄ :=
    Or.inr ⟨⟨by simpa using ht0, by simpa using ht0⟩, hsW _ _ habs habs'⟩
  have hmidχ : ∀ w ∈ e.source, e w ∈ (A₀ ∪ A₂) ∪ A₄ → χ w = m := by
    intro w hw hwA
    have hst := hWt (hmidW hs2)
    exact eq_of_isNumberingAt_chart e hmid (hmidW.trans hWt) hK hmidK
      (fun y hy hyA => hχ y hy (hmidW hyA)) hw hwA (e.map_target hst) (by rwa [e.right_inv hst])
  -- the two outer regions
  set Cr : Set ℂ := ({u : ℂ | 0 < (1 : ℝ) * u.re ∧ 0 < (1 : ℝ) * u.im} ∩
    {u : ℂ | 1 < (1 : ℝ) * u.re + (1 : ℝ) * u.im}) ∩ W with hCr
  set Cl : Set ℂ := ({u : ℂ | 0 < (-1 : ℝ) * u.re ∧ 0 < (-1 : ℝ) * u.im} ∩
    {u : ℂ | 1 < (-1 : ℝ) * u.re + (-1 : ℝ) * u.im}) ∩ W with hCl
  have hCrχ : ∀ w ∈ e.source, e w ∈ Cr → χ w = a := by
    intro w hw hwA
    have hs : (⟨t, t⟩ : ℂ) ∈ Cr :=
      ⟨⟨⟨by simpa using ht0, by simpa using ht0⟩, by
        change 1 < 1 * t + 1 * t
        rw [ht]
        linarith⟩, hsW _ _ habs habs⟩
    have hst := hWt hs.2
    refine eq_of_isNumberingAt_chart e ((((convex_quadrant 1 1).inter
      (convex_setOf_lt_re_im 1 1 1)).inter hWc).isPreconnected) (inter_subset_right.trans hWt) hK
      ?_ (fun y hy hyA => hχ y hy hyA.2) hw hwA (e.map_target hst) (by rwa [e.right_inv hst])
    rintro u ⟨⟨⟨h1, h2⟩, h3⟩, -⟩
    have h3' : 1 < 1 * u.re + 1 * u.im := h3
    exact (smoothModel_of_pos (a := a) (m := m) (c := c) (by linarith) (by linarith)
      (by linarith)).1
  have hClχ : ∀ w ∈ e.source, e w ∈ Cl → χ w = c := by
    intro w hw hwA
    have hs : (⟨-t, -t⟩ : ℂ) ∈ Cl :=
      ⟨⟨⟨by simpa using ht0, by simpa using ht0⟩, by
        change 1 < -1 * -t + -1 * -t
        rw [ht]
        linarith⟩, hsW _ _ habs' habs'⟩
    have hst := hWt hs.2
    refine eq_of_isNumberingAt_chart e ((((convex_quadrant (-1) (-1)).inter
      (convex_setOf_lt_re_im (-1) (-1) 1)).inter hWc).isPreconnected)
      (inter_subset_right.trans hWt) hK ?_ (fun y hy hyA => hχ y hy hyA.2) hw hwA
      (e.map_target hst) (by rwa [e.right_inv hst])
    rintro u ⟨⟨⟨h1, h2⟩, h3⟩, -⟩
    have h3' : 1 < -1 * u.re + -1 * u.im := h3
    exact (smoothModel_of_neg (a := a) (m := m) (c := c) (by linarith) (by linarith)
      (by linarith)).1
  -- the numbering is the model function
  have hmodel : ∀ w ∈ e.source, |(e w).re| + |(e w).im| < 1 + δ →
      χ w = smoothModel a m c (e w) := by
    intro w hw hwW
    by_cases hu : e w ∈ smoothing 1
    · have h0 : smoothModel a m c (e w) = 0 := by
        unfold smoothModel
        exact if_pos hu
      rw [h0]
      exact (hχ w hw hwW).1 ((hK w hw).2 hu)
    by_cases h1 : |(e w).re| + |(e w).im| < 1
    · rw [(smoothModel_of_abs_lt h1).2]
      exact hmidχ w hw (Or.inl (Or.inl h1))
    by_cases h2 : (e w).re * (e w).im < 0
    · rw [(smoothModel_of_mul_neg h2).2]
      refine hmidχ w hw ?_
      rcases mul_neg_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inr ⟨⟨by linarith, by linarith⟩, hwW⟩
      · exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, hwW⟩)
    rw [not_lt] at h1 h2
    have hre : (e w).re ≠ 0 := fun h => hu (Or.inl ⟨h1, Or.inl h⟩)
    have him : (e w).im ≠ 0 := fun h => hu (Or.inl ⟨h1, Or.inr h⟩)
    have hN : 1 < |(e w).re| + |(e w).im| :=
      lt_of_le_of_ne h1 fun h => hu (Or.inr ⟨h.symm, by linarith⟩)
    have hmul : 0 < (e w).re * (e w).im := lt_of_le_of_ne h2 (mul_ne_zero hre him).symm
    rcases mul_pos_iff.1 hmul with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [abs_of_pos h3, abs_of_pos h4] at hN
      rw [(smoothModel_of_pos h3 h4 hN).2]
      exact hCrχ w hw ⟨⟨⟨by linarith, by linarith⟩, by
        change 1 < 1 * (e w).re + 1 * (e w).im
        linarith⟩, hwW⟩
    · rw [abs_of_neg h3, abs_of_neg h4] at hN
      rw [(smoothModel_of_neg h3 h4 (by linarith)).2]
      exact hClχ w hw ⟨⟨⟨by linarith, by linarith⟩, by
        change 1 < -1 * (e w).re + -1 * (e w).im
        linarith⟩, hwW⟩
  -- the middle value is different from the outer values
  have hadj : ∀ (u₀ : ℂ) (V : Set ℂ), IsOpen V → u₀ ∈ V → u₀ ∈ W → u₀ ∈ smoothing 1 →
      (∀ u ∈ V, u ∉ smoothing 1 → smoothModel a m c u = m) → False := by
    intro u₀ V hV hu₀V hu₀W hu₀c hconst
    have hut := hWt hu₀W
    have hzs : e.symm u₀ ∈ e.source := e.map_target hut
    have hez : e (e.symm u₀) = u₀ := e.right_inv hut
    have hzK : e.symm u₀ ∈ K := (hK _ hzs).2 (by rwa [hez])
    refine (hχ _ hzs (by rw [hez]; exact hu₀W)).not_eventually_const hzK (hM _ hzs) ⟨m, ?_⟩
    have hopen : IsOpen (e.source ∩ e ⁻¹' (V ∩ W)) := e.isOpen_inter_preimage (hV.inter hWo)
    filter_upwards [hopen.mem_nhds ⟨hzs, by rw [mem_preimage, hez]; exact ⟨hu₀V, hu₀W⟩⟩]
      with w hw hwK
    rw [hmodel w hw.1 hw.2.2]
    exact hconst _ hw.2.1 fun h' => hwK ((hK w hw.1).2 h')
  have hδ2 : (1 : ℝ) ≤ 1 + δ / 2 := by linarith
  have hax : |(1 + δ / 2 : ℝ)| + |(0 : ℝ)| < 1 + δ := by
    rw [abs_zero, add_zero, abs_of_pos (by linarith)]
    linarith
  refine ⟨hmidχ _ (e.map_target (hWt (hmidW hs4))) (by rwa [e.right_inv (hWt (hmidW hs4))]),
    fun h => ?_, fun h => ?_, hmodel⟩
  · refine hadj ⟨1 + δ / 2, 0⟩ {u | 0 < u.re} (isOpen_lt continuous_const Complex.continuous_re)
      (show (0 : ℝ) < 1 + δ / 2 by linarith) hax
      (Or.inl ⟨by
        change 1 ≤ |(1 + δ / 2 : ℝ)| + |(0 : ℝ)|
        rw [abs_zero, add_zero, abs_of_pos (by linarith)]
        exact hδ2, Or.inr rfl⟩) fun u hu hus => ?_
    have hu' : 0 < u.re := hu
    unfold smoothModel
    rw [if_neg hus]
    split_ifs
    · rfl
    · exact h
  · refine hadj ⟨-(1 + δ / 2), 0⟩ {u | u.re < 0} (isOpen_lt Complex.continuous_re continuous_const)
      (show -(1 + δ / 2) < (0 : ℝ) by linarith) (by
        change |(-(1 + δ / 2) : ℝ)| + |(0 : ℝ)| < 1 + δ
        rwa [abs_neg])
      (Or.inl ⟨by
        change 1 ≤ |(-(1 + δ / 2) : ℝ)| + |(0 : ℝ)|
        rw [abs_zero, add_zero, abs_neg, abs_of_pos (by linarith)]
        exact hδ2, Or.inr rfl⟩) fun u hu hus => ?_
    have hu' : u.re < 0 := hu
    unfold smoothModel
    rw [if_neg hus]
    split_ifs with h1 h2
    · rfl
    · exact absurd h2 (not_lt.2 hu'.le)
    · exact h

/-- Outside the closed square the model function of the smoothing `smoothing 1` is that of the
cross, if the second and fourth quadrants have the same value. -/
theorem smoothModel_eq_crossModel {q₁ q₂ q₃ q₄ : ZMod 3} {u : ℂ} (hN : 1 < |u.re| + |u.im|)
    (h24 : q₂ = q₄) : smoothModel q₁ q₂ q₃ u = crossModel q₁ q₂ q₃ q₄ u := by
  by_cases hc : u.re = 0 ∨ u.im = 0
  · have h1 : u ∈ smoothing 1 := Or.inl ⟨hN.le, hc⟩
    unfold smoothModel crossModel
    rw [if_pos h1, if_pos hc]
  · rw [not_or] at hc
    rcases lt_or_gt_of_ne hc.1 with hre | hre <;> rcases lt_or_gt_of_ne hc.2 with him | him
    · rw [abs_of_neg hre, abs_of_neg him] at hN
      rw [(smoothModel_of_neg hre him (by linarith)).2, (crossModel_neg_neg hre him).2]
    · rw [(smoothModel_of_mul_neg (mul_neg_of_neg_of_pos hre him)).2, (crossModel_neg_pos hre him).2]
    · rw [(smoothModel_of_mul_neg (mul_neg_of_pos_of_neg hre him)).2, (crossModel_pos_neg hre him).2,
        h24]
    · rw [abs_of_pos hre, abs_of_pos him] at hN
      rw [(smoothModel_of_pos hre him hN).2, (crossModel_pos_pos hre him).2]

/-- Outside the closed square the model function of the smoothing `smoothing 1`, reflected in
the real axis, is the model function of the cross, if the first and third quadrants have the
same value. -/
theorem smoothModel_conj_eq_crossModel {q₁ q₂ q₃ q₄ : ZMod 3} {u : ℂ}
    (hN : 1 < |u.re| + |u.im|) (h13 : q₁ = q₃) :
    smoothModel q₄ q₁ q₂ (starRingEnd ℂ u) = crossModel q₁ q₂ q₃ q₄ u := by
  have hre' : (starRingEnd ℂ u).re = u.re := Complex.conj_re u
  have him' : (starRingEnd ℂ u).im = -u.im := Complex.conj_im u
  by_cases hc : u.re = 0 ∨ u.im = 0
  · have h1 : starRingEnd ℂ u ∈ smoothing 1 :=
      Or.inl ⟨by rw [hre', him', abs_neg]; exact hN.le, by
        change (starRingEnd ℂ u).re = 0 ∨ (starRingEnd ℂ u).im = 0
        rw [hre', him', neg_eq_zero]
        exact hc⟩
    unfold smoothModel crossModel
    rw [if_pos h1, if_pos hc]
  · rw [not_or] at hc
    rcases lt_or_gt_of_ne hc.1 with hre | hre <;> rcases lt_or_gt_of_ne hc.2 with him | him
    · rw [(smoothModel_of_mul_neg (by rw [hre', him']; nlinarith)).2,
        (crossModel_neg_neg hre him).2, h13]
    · rw [abs_of_neg hre, abs_of_pos him] at hN
      rw [(smoothModel_of_neg (by rw [hre']; exact hre) (by rw [him']; linarith)
        (by rw [hre', him']; linarith)).2, (crossModel_neg_pos hre him).2]
    · rw [abs_of_pos hre, abs_of_neg him] at hN
      rw [(smoothModel_of_pos (by rw [hre']; exact hre) (by rw [him']; linarith)
        (by rw [hre', him']; linarith)).2, (crossModel_pos_neg hre him).2]
    · rw [(smoothModel_of_mul_neg (by rw [hre', him']; nlinarith)).2,
        (crossModel_pos_pos hre him).2]

/-- Values around a crossing that fit a numbering of the cross but not one of the first
resolution fit one of the second resolution. -/
theorem pattern_second_of_cross_of_not_first :
    ∀ q₁ q₂ q₃ q₄ : ZMod 3,
      (q₁ ≠ q₂ ∧ q₂ ≠ q₃ ∧ q₃ ≠ q₄ ∧ q₄ ≠ q₁ ∧ ∀ v, v = q₁ ∨ v = q₂ ∨ v = q₃ ∨ v = q₄) →
        ¬ (q₂ = q₄ ∧ q₁ ≠ q₂ ∧ q₃ ≠ q₂) → (q₁ = q₃ ∧ q₄ ≠ q₁ ∧ q₂ ≠ q₁) := by
  decide

/-- Values around a crossing that fit a numbering of the cross and one of the second resolution
do not fit one of the first resolution. -/
theorem pattern_not_first_of_second_of_cross :
    ∀ q₁ q₂ q₃ q₄ : ZMod 3, (q₁ = q₃ ∧ q₄ ≠ q₁ ∧ q₂ ≠ q₁) →
      (q₁ ≠ q₂ ∧ q₂ ≠ q₃ ∧ q₃ ≠ q₄ ∧ q₄ ≠ q₁ ∧ ∀ v, v = q₁ ∨ v = q₂ ∨ v = q₃ ∨ v = q₄) →
        ¬ (q₂ = q₄ ∧ q₁ ≠ q₂ ∧ q₃ ≠ q₂) := by
  decide

/-- Values around a crossing that fit a numbering of the first resolution but not one of the
cross fit one of the second resolution. -/
theorem pattern_second_of_first_of_not_cross :
    ∀ q₁ q₂ q₃ q₄ : ZMod 3, (q₂ = q₄ ∧ q₁ ≠ q₂ ∧ q₃ ≠ q₂) →
      ¬ (q₁ ≠ q₂ ∧ q₂ ≠ q₃ ∧ q₃ ≠ q₄ ∧ q₄ ≠ q₁ ∧ ∀ v, v = q₁ ∨ v = q₂ ∨ v = q₃ ∨ v = q₄) →
        (q₁ = q₃ ∧ q₄ ≠ q₁ ∧ q₂ ≠ q₁) := by
  decide

/-- Values around a crossing that fit a numbering of the second resolution but not one of the
cross fit one of the first resolution. -/
theorem pattern_first_of_second_of_not_cross :
    ∀ q₁ q₂ q₃ q₄ : ZMod 3, (q₁ = q₃ ∧ q₄ ≠ q₁ ∧ q₂ ≠ q₁) →
      ¬ (q₁ ≠ q₂ ∧ q₂ ≠ q₃ ∧ q₃ ≠ q₄ ∧ q₄ ≠ q₁ ∧ ∀ v, v = q₁ ∨ v = q₂ ∨ v = q₃ ∨ v = q₄) →
        (q₂ = q₄ ∧ q₁ ≠ q₂ ∧ q₃ ≠ q₂) := by
  decide

/-- **The crossing relation for counts of numberings.**  Let `K₁` and `K₂` be the two
resolutions of `K` at a crossing, on a Hausdorff surface whose marked points have no planar
chart.  Let the weight `wt` of a function depend only on its values on a set `X₀` of points
without planar chart, among them the base point `b`.  In a commutative monoid in which
`r + r = 0`, the weighted count of the numberings of `K` is the sum of the weighted counts of
the numberings of `K₁` and of `K₂`. -/
theorem sum_numbering_of_isResolution [T2Space S] {K₁ K₂ : Set S} {p : S} {R : Type*}
    [AddCommMonoid R] (h2 : ∀ r : R, r + r = 0) (hres : IsResolution M K p K₁ K₂)
    (hM : ∀ w ∈ M, ∀ e : OpenPartialHomeomorph S ℂ, w ∉ e.source) {X₀ : Set S}
    (hX₀ : ∀ x ∈ X₀, ∀ e : OpenPartialHomeomorph S ℂ, x ∉ e.source) {b : S} (hb : b ∈ X₀)
    (wt : (S → ZMod 3) → R) (hwt : ∀ χ χ' : S → ZMod 3, (∀ x ∈ X₀, χ x = χ' x) → wt χ = wt χ')
    (hf : {χ | IsNumbering M K b χ}.Finite) (hf₁ : {χ | IsNumbering M K₁ b χ}.Finite)
    (hf₂ : {χ | IsNumbering M K₂ b χ}.Finite) :
    ∑ χ ∈ hf.toFinset, wt χ = ∑ χ ∈ hf₁.toFinset, wt χ + ∑ χ ∈ hf₂.toFinset, wt χ := by
  classical
  obtain ⟨e, -, -, hD, -, hKe, hK₁e, hK₂e, hout₁, hout₂⟩ := hres
  obtain ⟨δ, hδ, hWt⟩ := exists_square_collar e.open_target hD
  set W : Set ℂ := {u : ℂ | |u.re| + |u.im| < 1 + δ} with hW
  have hWo : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  set Rg : Set S := e.source ∩ e ⁻¹' W with hRg
  set D' : Set S := e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} with hD'
  have hRo : IsOpen Rg := e.isOpen_inter_preimage hWo
  have hD'c : IsClosed D' :=
    (isCompact_square.image_of_continuousOn (e.continuousOn_symm.mono hD)).isClosed
  have hD'R : D' ⊆ Rg := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨e.map_target (hD hz), ?_⟩
    rw [mem_preimage, e.right_inv (hD hz)]
    have hz' : |z.re| + |z.im| ≤ 1 := hz
    change |z.re| + |z.im| < 1 + δ
    linarith
  have hN : ∀ z ∈ Rg, z ∉ D' → 1 < |(e z).re| + |(e z).im| := by
    intro z hz hzD
    by_contra hle
    exact hzD ⟨e z, not_lt.1 hle, e.left_inv hz.1⟩
  have hKiff := (image_inter_source_eq_iff e).1 hKe
  have hK₁iff : ∀ w ∈ e.source, (w ∈ K₁ ↔ e w ∈ smoothing 1) :=
    (image_inter_source_eq_iff e).1 hK₁e
  have hK₂iff : ∀ w ∈ e.source, (w ∈ K₂ ↔ e w ∈ smoothing (-1)) :=
    (image_inter_source_eq_iff e).1 hK₂e
  set e₂ : OpenPartialHomeomorph S ℂ := e.transHomeomorph Complex.conjCLE.toHomeomorph with he₂
  have hK₂iff' : ∀ w ∈ e₂.source, (w ∈ K₂ ↔ e₂ w ∈ smoothing 1) := fun w hw =>
    (hK₂iff w hw).trans (conj_mem_smoothing_iff (ε := 1) (w := e w)).symm
  have hWt₂ : W ⊆ e₂.target := by
    intro u hu
    refine hWt ?_
    change |(starRingEnd ℂ u).re| + |(starRingEnd ℂ u).im| < 1 + δ
    rw [Complex.conj_re, Complex.conj_im, abs_neg]
    exact hu
  have hMs : ∀ e' : OpenPartialHomeomorph S ℂ, ∀ w ∈ e'.source, w ∉ M :=
    fun e' w hw hwM => hM w hwM e' hw
  have hXR : ∀ x ∈ X₀, x ∉ Rg := fun x hx hxR => hX₀ x hx e hxR.1
  have eqK₁ : K₁ ∩ D'ᶜ = K ∩ D'ᶜ := by
    ext w
    exact ⟨fun h => ⟨(mem_resolution_iff_of_notMem e hKe hK₁e hout₁ h.2).1 h.1, h.2⟩,
      fun h => ⟨(mem_resolution_iff_of_notMem e hKe hK₁e hout₁ h.2).2 h.1, h.2⟩⟩
  have eqK₂ : K₂ ∩ D'ᶜ = K ∩ D'ᶜ := by
    ext w
    exact ⟨fun h => ⟨(mem_resolution_iff_of_notMem e hKe hK₂e hout₂ h.2).1 h.1, h.2⟩,
      fun h => ⟨(mem_resolution_iff_of_notMem e hKe hK₂e hout₂ h.2).2 h.1, h.2⟩⟩
  -- the sample points
  set t : ℝ := 1 / 2 + δ / 4 with ht
  have ht0 : 0 < t := by positivity
  have habs : |t| = t := abs_of_pos ht0
  have habs' : |-t| = t := by rw [abs_neg, habs]
  have hsW : ∀ x y : ℝ, |x| = t → |y| = t → (⟨x, y⟩ : ℂ) ∈ W := by
    intro x y hx hy
    change |x| + |y| < 1 + δ
    rw [hx, hy, ht]
    linarith
  have hsR : ∀ x y : ℝ, |x| = t → |y| = t → e.symm ⟨x, y⟩ ∈ Rg ∧ e.symm ⟨x, y⟩ ∉ D' ∧
      e (e.symm ⟨x, y⟩) = ⟨x, y⟩ := by
    intro x y hx hy
    have hst := hWt (hsW x y hx hy)
    refine ⟨⟨e.map_target hst, by rw [mem_preimage, e.right_inv hst]; exact hsW x y hx hy⟩, ?_,
      e.right_inv hst⟩
    rintro ⟨z, hz, hzs⟩
    have h1 : z = ⟨x, y⟩ := by
      have := congrArg e hzs
      rwa [e.right_inv (hD hz), e.right_inv hst] at this
    have hz' : |z.re| + |z.im| ≤ 1 := hz
    rw [h1] at hz'
    change |x| + |y| ≤ 1 at hz'
    rw [hx, hy, ht] at hz'
    linarith
  set s₁ : S := e.symm ⟨t, t⟩ with hs₁
  set s₂ : S := e.symm ⟨-t, t⟩ with hs₂
  set s₃ : S := e.symm ⟨-t, -t⟩ with hs₃
  set s₄ : S := e.symm ⟨t, -t⟩ with hs₄
  -- the three kinds of patterns and of model functions
  let PK : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → Prop := fun q₁ q₂ q₃ q₄ =>
    q₁ ≠ q₂ ∧ q₂ ≠ q₃ ∧ q₃ ≠ q₄ ∧ q₄ ≠ q₁ ∧ ∀ v, v = q₁ ∨ v = q₂ ∨ v = q₃ ∨ v = q₄
  let P1 : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → Prop := fun q₁ q₂ q₃ q₄ =>
    q₂ = q₄ ∧ q₁ ≠ q₂ ∧ q₃ ≠ q₂
  let P2 : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → Prop := fun q₁ q₂ q₃ q₄ =>
    q₁ = q₃ ∧ q₄ ≠ q₁ ∧ q₂ ≠ q₁
  let ΨK : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → S → ZMod 3 := fun q₁ q₂ q₃ q₄ z =>
    crossModel q₁ q₂ q₃ q₄ (e z)
  let Ψ1 : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → S → ZMod 3 := fun q₁ q₂ q₃ _ z =>
    smoothModel q₁ q₂ q₃ (e z)
  let Ψ2 : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → S → ZMod 3 := fun q₁ q₂ _ q₄ z =>
    smoothModel q₄ q₁ q₂ (starRingEnd ℂ (e z))
  let patch : (ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → S → ZMod 3) → (S → ZMod 3) → S → ZMod 3 :=
    fun Ψ χ w => if w ∈ Rg then Ψ (χ s₁) (χ s₂) (χ s₃) (χ s₄) w else χ w
  -- the model of the cross at the sample points
  have hΨKs : ∀ q₁ q₂ q₃ q₄, ΨK q₁ q₂ q₃ q₄ s₁ = q₁ ∧ ΨK q₁ q₂ q₃ q₄ s₂ = q₂ ∧
      ΨK q₁ q₂ q₃ q₄ s₃ = q₃ ∧ ΨK q₁ q₂ q₃ q₄ s₄ = q₄ := by
    intro q₁ q₂ q₃ q₄
    refine ⟨?_, ?_, ?_, ?_⟩
    · change crossModel q₁ q₂ q₃ q₄ (e s₁) = q₁
      rw [(hsR t t habs habs).2.2]
      exact (crossModel_pos_pos ht0 ht0).2
    · change crossModel q₁ q₂ q₃ q₄ (e s₂) = q₂
      rw [(hsR (-t) t habs' habs).2.2]
      exact (crossModel_neg_pos (show -t < 0 by linarith) ht0).2
    · change crossModel q₁ q₂ q₃ q₄ (e s₃) = q₃
      rw [(hsR (-t) (-t) habs' habs').2.2]
      exact (crossModel_neg_neg (show -t < 0 by linarith) (show -t < 0 by linarith)).2
    · change crossModel q₁ q₂ q₃ q₄ (e s₄) = q₄
      rw [(hsR t (-t) habs habs').2.2]
      exact (crossModel_pos_neg ht0 (show -t < 0 by linarith)).2
  -- validity of the models
  have VK : ∀ q₁ q₂ q₃ q₄, PK q₁ q₂ q₃ q₄ → ∀ z ∈ Rg, IsNumberingAt M K (ΨK q₁ q₂ q₃ q₄) z :=
    fun q₁ q₂ q₃ q₄ h z hz => IsNumberingAt.of_chart e hz.1 hKiff (Eventually.of_forall fun _ => rfl)
      (isNumberingAt_crossModel h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 _)
  have V1 : ∀ q₁ q₂ q₃ q₄, P1 q₁ q₂ q₃ q₄ → ∀ z ∈ Rg, IsNumberingAt M K₁ (Ψ1 q₁ q₂ q₃ q₄) z :=
    fun q₁ q₂ q₃ q₄ h z hz => IsNumberingAt.of_chart e hz.1 hK₁iff
      (Eventually.of_forall fun _ => rfl) (isNumberingAt_smoothModel h.2.1 h.2.2 _)
  have V2 : ∀ q₁ q₂ q₃ q₄, P2 q₁ q₂ q₃ q₄ → ∀ z ∈ Rg, IsNumberingAt M K₂ (Ψ2 q₁ q₂ q₃ q₄) z :=
    fun q₁ q₂ q₃ q₄ h z hz => IsNumberingAt.of_chart e₂ hz.1 hK₂iff'
      (Eventually.of_forall fun _ => rfl) (isNumberingAt_smoothModel h.2.1 h.2.2 _)
  -- agreement outside the square
  have OK : ∀ q₁ q₂ q₃ q₄, PK q₁ q₂ q₃ q₄ → ∀ z ∈ Rg, z ∉ D' →
      ΨK q₁ q₂ q₃ q₄ z = ΨK q₁ q₂ q₃ q₄ z := fun _ _ _ _ _ _ _ _ => rfl
  have O1 : ∀ q₁ q₂ q₃ q₄, P1 q₁ q₂ q₃ q₄ → ∀ z ∈ Rg, z ∉ D' →
      Ψ1 q₁ q₂ q₃ q₄ z = ΨK q₁ q₂ q₃ q₄ z :=
    fun q₁ q₂ q₃ q₄ h z hz hzD => smoothModel_eq_crossModel (hN z hz hzD) h.1
  have O2 : ∀ q₁ q₂ q₃ q₄, P2 q₁ q₂ q₃ q₄ → ∀ z ∈ Rg, z ∉ D' →
      Ψ2 q₁ q₂ q₃ q₄ z = ΨK q₁ q₂ q₃ q₄ z :=
    fun q₁ q₂ q₃ q₄ h z hz hzD => smoothModel_conj_eq_crossModel (hN z hz hzD) h.1
  -- representation of the numberings
  have RK : ∀ χ : S → ZMod 3, (∀ z, IsNumberingAt M K χ z) →
      PK (χ s₁) (χ s₂) (χ s₃) (χ s₄) ∧ ∀ z ∈ Rg, χ z = ΨK (χ s₁) (χ s₂) (χ s₃) (χ s₄) z := by
    intro χ hχ
    obtain ⟨q₁, q₂, q₃, q₄, h12, h23, h34, h41, hall, hmodel⟩ := exists_cross_pattern e hWo
      (convex_setOf_abs_add_abs_lt _) (show (0 : ℂ) ∈ W by
        change |(0 : ℝ)| + |(0 : ℝ)| < 1 + δ
        rw [abs_zero, add_zero]
        linarith) hWt hKiff (hMs e) fun w _ _ => hχ w
    have hs := hΨKs q₁ q₂ q₃ q₄
    have e1 : χ s₁ = q₁ := (hmodel s₁ (hsR t t habs habs).1.1 (hsR t t habs habs).1.2).trans hs.1
    have e2 : χ s₂ = q₂ :=
      (hmodel s₂ (hsR (-t) t habs' habs).1.1 (hsR (-t) t habs' habs).1.2).trans hs.2.1
    have e3 : χ s₃ = q₃ :=
      (hmodel s₃ (hsR (-t) (-t) habs' habs').1.1 (hsR (-t) (-t) habs' habs').1.2).trans hs.2.2.1
    have e4 : χ s₄ = q₄ :=
      (hmodel s₄ (hsR t (-t) habs habs').1.1 (hsR t (-t) habs habs').1.2).trans hs.2.2.2
    rw [e1, e2, e3, e4]
    exact ⟨⟨h12, h23, h34, h41, hall⟩, fun z hz => hmodel z hz.1 hz.2⟩
  have R1 : ∀ χ : S → ZMod 3, (∀ z, IsNumberingAt M K₁ χ z) →
      P1 (χ s₁) (χ s₂) (χ s₃) (χ s₄) ∧ ∀ z ∈ Rg, χ z = Ψ1 (χ s₁) (χ s₂) (χ s₃) (χ s₄) z := by
    intro χ hχ
    obtain ⟨h1, h2, h3, h4⟩ := exists_smoothing_pattern e hδ hWt hK₁iff (hMs e) fun w _ _ => hχ w
    exact ⟨⟨h1.symm, h2, h3⟩, fun z hz => h4 z hz.1 hz.2⟩
  have R2 : ∀ χ : S → ZMod 3, (∀ z, IsNumberingAt M K₂ χ z) →
      P2 (χ s₁) (χ s₂) (χ s₃) (χ s₄) ∧ ∀ z ∈ Rg, χ z = Ψ2 (χ s₁) (χ s₂) (χ s₃) (χ s₄) z := by
    intro χ hχ
    obtain ⟨h1, h2, h3, h4⟩ := exists_smoothing_pattern e₂ hδ hWt₂ hK₂iff' (hMs e₂)
      fun w _ _ => hχ w
    have c1 : e₂.symm ⟨t, -t⟩ = s₁ := by
      change e.symm ⟨t, - -t⟩ = e.symm ⟨t, t⟩
      rw [neg_neg]
    have c2 : e₂.symm ⟨-t, t⟩ = s₃ := rfl
    have c3 : e₂.symm ⟨t, t⟩ = s₄ := rfl
    have c4 : e₂.symm ⟨-t, -t⟩ = s₂ := by
      change e.symm ⟨-t, - -t⟩ = e.symm ⟨-t, t⟩
      rw [neg_neg]
    simp only [← ht, c1, c2, c3, c4] at h1 h2 h3 h4
    refine ⟨⟨h1, by rw [h1]; exact h2, by rw [h1]; exact h3⟩, fun z hz => ?_⟩
    have h5 := h4 z hz.1 (by
      change |(starRingEnd ℂ (e z)).re| + |(starRingEnd ℂ (e z)).im| < 1 + δ
      rw [Complex.conj_re, Complex.conj_im, abs_neg]
      exact hz.2)
    rw [h5, h1]
    rfl
  -- patching a numbering of one of the sets to a numbering of another
  have key : ∀ (X Y : Set S) (ΨX ΨY : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → S → ZMod 3)
      (PX PY : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → Prop), X ∩ D'ᶜ = K ∩ D'ᶜ → Y ∩ D'ᶜ = K ∩ D'ᶜ →
      (∀ q₁ q₂ q₃ q₄, PY q₁ q₂ q₃ q₄ → ∀ z ∈ Rg, IsNumberingAt M Y (ΨY q₁ q₂ q₃ q₄) z) →
      (∀ q₁ q₂ q₃ q₄, PX q₁ q₂ q₃ q₄ → ∀ z ∈ Rg, z ∉ D' →
        ΨX q₁ q₂ q₃ q₄ z = ΨK q₁ q₂ q₃ q₄ z) →
      (∀ q₁ q₂ q₃ q₄, PY q₁ q₂ q₃ q₄ → ∀ z ∈ Rg, z ∉ D' →
        ΨY q₁ q₂ q₃ q₄ z = ΨK q₁ q₂ q₃ q₄ z) →
      (∀ χ : S → ZMod 3, (∀ z, IsNumberingAt M X χ z) →
        PX (χ s₁) (χ s₂) (χ s₃) (χ s₄) ∧ ∀ z ∈ Rg, χ z = ΨX (χ s₁) (χ s₂) (χ s₃) (χ s₄) z) →
      ∀ χ : S → ZMod 3, IsNumbering M X b χ → PY (χ s₁) (χ s₂) (χ s₃) (χ s₄) →
        IsNumbering M Y b (patch ΨY χ) ∧ (patch ΨY χ s₁ = χ s₁ ∧ patch ΨY χ s₂ = χ s₂ ∧
          patch ΨY χ s₃ = χ s₃ ∧ patch ΨY χ s₄ = χ s₄) ∧ patch ΨX (patch ΨY χ) = χ ∧
          ∀ x ∈ X₀, patch ΨY χ x = χ x := by
    intro X Y ΨX ΨY PX PY hX hY VY OX OY RX χ hχ hPY
    obtain ⟨hPX, hrep⟩ := RX χ hχ.2
    have heq : ∀ z ∈ Rg, z ∉ D' → ΨY (χ s₁) (χ s₂) (χ s₃) (χ s₄) z = χ z := fun z hz hzD => by
      rw [OY _ _ _ _ hPY z hz hzD, ← OX _ _ _ _ hPX z hz hzD, ← hrep z hz]
    have hout : ∀ x ∈ X₀, patch ΨY χ x = χ x := fun x hx => if_neg (hXR x hx)
    have hsamp : ∀ x y : ℝ, |x| = t → |y| = t → patch ΨY χ (e.symm ⟨x, y⟩) = χ (e.symm ⟨x, y⟩) :=
      fun x y hx hy => (if_pos (hsR x y hx hy).1).trans (heq _ (hsR x y hx hy).1 (hsR x y hx hy).2.1)
    have h1 := hsamp t t habs habs
    have h2 := hsamp (-t) t habs' habs
    have h3 := hsamp (-t) (-t) habs' habs'
    have h4 := hsamp t (-t) habs habs'
    refine ⟨⟨(hout b hb).trans hχ.1, fun z => ?_⟩, ⟨h1, h2, h3, h4⟩, ?_, hout⟩
    · exact isNumberingAt_patch hRo hD'c (hX.trans hY.symm) hχ.2 (VY _ _ _ _ hPY) heq hD'R z
    · funext w
      change (if w ∈ Rg then ΨX (patch ΨY χ s₁) (patch ΨY χ s₂) (patch ΨY χ s₃) (patch ΨY χ s₄) w
        else patch ΨY χ w) = χ w
      rw [h1, h2, h3, h4]
      by_cases hw : w ∈ Rg
      · rw [if_pos hw, ← hrep w hw]
      · rw [if_neg hw]
        exact if_neg hw
  -- the three correspondences
  have hA : ∑ χ ∈ hf.toFinset with P1 (χ s₁) (χ s₂) (χ s₃) (χ s₄), wt χ =
      ∑ χ ∈ hf₁.toFinset with PK (χ s₁) (χ s₂) (χ s₃) (χ s₄), wt χ := by
    refine Finset.sum_nbij' (patch Ψ1) (patch ΨK) ?_ ?_ ?_ ?_ ?_
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ ⊢
      obtain ⟨g1, g2, -, -⟩ := key K K₁ ΨK Ψ1 PK P1 rfl eqK₁ V1 OK O1 RK χ hχ.1 hχ.2
      refine ⟨g1, ?_⟩
      rw [g2.1, g2.2.1, g2.2.2.1, g2.2.2.2]
      exact (RK χ hχ.1.2).1
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ ⊢
      obtain ⟨g1, g2, -, -⟩ := key K₁ K Ψ1 ΨK P1 PK eqK₁ rfl VK O1 OK R1 χ hχ.1 hχ.2
      refine ⟨g1, ?_⟩
      rw [g2.1, g2.2.1, g2.2.2.1, g2.2.2.2]
      exact (R1 χ hχ.1.2).1
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ
      exact (key K K₁ ΨK Ψ1 PK P1 rfl eqK₁ V1 OK O1 RK χ hχ.1 hχ.2).2.2.1
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ
      exact (key K₁ K Ψ1 ΨK P1 PK eqK₁ rfl VK O1 OK R1 χ hχ.1 hχ.2).2.2.1
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ
      exact hwt _ _ fun x hx =>
        ((key K K₁ ΨK Ψ1 PK P1 rfl eqK₁ V1 OK O1 RK χ hχ.1 hχ.2).2.2.2 x hx).symm
  have hB : ∑ χ ∈ hf.toFinset with ¬ P1 (χ s₁) (χ s₂) (χ s₃) (χ s₄), wt χ =
      ∑ χ ∈ hf₂.toFinset with PK (χ s₁) (χ s₂) (χ s₃) (χ s₄), wt χ := by
    have hP2 : ∀ χ : S → ZMod 3, IsNumbering M K b χ → ¬ P1 (χ s₁) (χ s₂) (χ s₃) (χ s₄) →
        P2 (χ s₁) (χ s₂) (χ s₃) (χ s₄) := fun χ hχ hn =>
      pattern_second_of_cross_of_not_first _ _ _ _ (RK χ hχ.2).1 hn
    refine Finset.sum_nbij' (patch Ψ2) (patch ΨK) ?_ ?_ ?_ ?_ ?_
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ ⊢
      obtain ⟨g1, g2, -, -⟩ :=
        key K K₂ ΨK Ψ2 PK P2 rfl eqK₂ V2 OK O2 RK χ hχ.1 (hP2 χ hχ.1 hχ.2)
      refine ⟨g1, ?_⟩
      rw [g2.1, g2.2.1, g2.2.2.1, g2.2.2.2]
      exact (RK χ hχ.1.2).1
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ ⊢
      obtain ⟨g1, g2, -, -⟩ := key K₂ K Ψ2 ΨK P2 PK eqK₂ rfl VK O2 OK R2 χ hχ.1 hχ.2
      refine ⟨g1, ?_⟩
      rw [g2.1, g2.2.1, g2.2.2.1, g2.2.2.2]
      exact pattern_not_first_of_second_of_cross _ _ _ _ (R2 χ hχ.1.2).1 hχ.2
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ
      exact (key K K₂ ΨK Ψ2 PK P2 rfl eqK₂ V2 OK O2 RK χ hχ.1 (hP2 χ hχ.1 hχ.2)).2.2.1
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ
      exact (key K₂ K Ψ2 ΨK P2 PK eqK₂ rfl VK O2 OK R2 χ hχ.1 hχ.2).2.2.1
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ
      exact hwt _ _ fun x hx =>
        ((key K K₂ ΨK Ψ2 PK P2 rfl eqK₂ V2 OK O2 RK χ hχ.1 (hP2 χ hχ.1 hχ.2)).2.2.2 x hx).symm
  have hC : ∑ χ ∈ hf₁.toFinset with ¬ PK (χ s₁) (χ s₂) (χ s₃) (χ s₄), wt χ =
      ∑ χ ∈ hf₂.toFinset with ¬ PK (χ s₁) (χ s₂) (χ s₃) (χ s₄), wt χ := by
    have h12 : ∀ χ : S → ZMod 3, IsNumbering M K₁ b χ → ¬ PK (χ s₁) (χ s₂) (χ s₃) (χ s₄) →
        P2 (χ s₁) (χ s₂) (χ s₃) (χ s₄) := fun χ hχ hn =>
      pattern_second_of_first_of_not_cross _ _ _ _ (R1 χ hχ.2).1 hn
    have h21 : ∀ χ : S → ZMod 3, IsNumbering M K₂ b χ → ¬ PK (χ s₁) (χ s₂) (χ s₃) (χ s₄) →
        P1 (χ s₁) (χ s₂) (χ s₃) (χ s₄) := fun χ hχ hn =>
      pattern_first_of_second_of_not_cross _ _ _ _ (R2 χ hχ.2).1 hn
    refine Finset.sum_nbij' (patch Ψ2) (patch Ψ1) ?_ ?_ ?_ ?_ ?_
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ ⊢
      obtain ⟨g1, g2, -, -⟩ :=
        key K₁ K₂ Ψ1 Ψ2 P1 P2 eqK₁ eqK₂ V2 O1 O2 R1 χ hχ.1 (h12 χ hχ.1 hχ.2)
      refine ⟨g1, ?_⟩
      rw [g2.1, g2.2.1, g2.2.2.1, g2.2.2.2]
      exact hχ.2
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ ⊢
      obtain ⟨g1, g2, -, -⟩ :=
        key K₂ K₁ Ψ2 Ψ1 P2 P1 eqK₂ eqK₁ V1 O2 O1 R2 χ hχ.1 (h21 χ hχ.1 hχ.2)
      refine ⟨g1, ?_⟩
      rw [g2.1, g2.2.1, g2.2.2.1, g2.2.2.2]
      exact hχ.2
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ
      exact (key K₁ K₂ Ψ1 Ψ2 P1 P2 eqK₁ eqK₂ V2 O1 O2 R1 χ hχ.1 (h12 χ hχ.1 hχ.2)).2.2.1
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ
      exact (key K₂ K₁ Ψ2 Ψ1 P2 P1 eqK₂ eqK₁ V1 O2 O1 R2 χ hχ.1 (h21 χ hχ.1 hχ.2)).2.2.1
    · intro χ hχ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hχ
      exact hwt _ _ fun x hx =>
        ((key K₁ K₂ Ψ1 Ψ2 P1 P2 eqK₁ eqK₂ V2 O1 O2 R1 χ hχ.1 (h12 χ hχ.1 hχ.2)).2.2.2 x hx).symm
  rw [← Finset.sum_filter_add_sum_filter_not hf.toFinset
      (fun χ => P1 (χ s₁) (χ s₂) (χ s₃) (χ s₄)) wt,
    ← Finset.sum_filter_add_sum_filter_not hf₁.toFinset
      (fun χ => PK (χ s₁) (χ s₂) (χ s₃) (χ s₄)) wt,
    ← Finset.sum_filter_add_sum_filter_not hf₂.toFinset
      (fun χ => PK (χ s₁) (χ s₂) (χ s₃) (χ s₄)) wt, hA, hB, hC]
  rw [add_add_add_comm, h2, add_zero]

end MarkedSurface
