/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.StandardCrossing

/-!
# First properties of a crossing in standard position

The affine chart `Skein.KauffmanSphere.boxChart` in coordinates, and what the conditions of
`Skein.KauffmanSphere.IsStandardCrossing` say about the cores of the bands: the two windows of
the cores in the box, the points of the cores over the shadow square of the box, and the crossing
of the projection at the centre of the square.

## Main results

* `Skein.KauffmanSphere.mem_image_crossBox_iff`: the image of the box under the chart.
* `Skein.KauffmanSphere.IsStandardCrossing.exists_windows`: the two cores through the box.
* `Skein.KauffmanSphere.IsStandardCrossing.core_mem_box`: a point of a core in the box lies on
  one of the two standard arcs.
* `Skein.KauffmanSphere.IsStandardCrossing.carrier_inter_column`: over the shadow square the
  cores are the two standard arcs.
* `Skein.KauffmanSphere.IsStandardCrossing.eq_center_of_double`: the only double point of the
  projection of the cores over the shadow square is its centre.
* `Skein.KauffmanSphere.IsStandardCrossing.exists_crossing`: the centre is a crossing of the
  projection, with the strand along the first axis on top.
-/

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {q₀ : E3} {ε η : ℝ}

@[simp]
theorem boxChart_apply_zero (q₀ : E3) (ε η : ℝ) (p : E3) :
    boxChart q₀ ε η p 0 = q₀ 0 + ε * p 0 := by
  simp [boxChart]

@[simp]
theorem boxChart_apply_one (q₀ : E3) (ε η : ℝ) (p : E3) :
    boxChart q₀ ε η p 1 = q₀ 1 + ε * p 1 := by
  simp [boxChart]

@[simp]
theorem boxChart_apply_two (q₀ : E3) (ε η : ℝ) (p : E3) :
    boxChart q₀ ε η p 2 = q₀ 2 + η * p 2 := by
  simp [boxChart]

/-- Two points of `ℝ³` with the same three coordinates are equal. -/
theorem ext3 {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- The affine chart with nonzero scales is injective. -/
theorem boxChart_injective (hε : ε ≠ 0) (hη : η ≠ 0) :
    Function.Injective (boxChart q₀ ε η) := by
  intro p q h
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [boxChart_apply_zero, boxChart_apply_one, boxChart_apply_two, add_right_inj] at h0 h1 h2
  exact ext3 (mul_left_cancel₀ hε h0) (mul_left_cancel₀ hε h1) (mul_left_cancel₀ hη h2)

/-- The image of the box under the affine chart: a box about `q₀`. -/
theorem mem_image_crossBox_iff (hε : 0 < ε) (hη : 0 < η) {q : E3} :
    q ∈ boxChart q₀ ε η '' crossBox ↔
      |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε ∧ |q 2 - q₀ 2| ≤ 5 / 2 * η := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    simp only [boxChart_apply_zero, boxChart_apply_one, boxChart_apply_two, add_sub_cancel_left,
      abs_mul, abs_of_pos hε, abs_of_pos hη]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨!₂[(q 0 - q₀ 0) / ε, (q 1 - q₀ 1) / ε, (q 2 - q₀ 2) / η], ?_, ?_⟩
    · intro k
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, abs_div, abs_of_pos hε]
        rw [div_le_iff₀ hε]
        exact h0
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, abs_div,
          abs_of_pos hε]
        rw [div_le_iff₀ hε]
        exact h1
      · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, abs_div, abs_of_pos hη]
        rw [div_le_iff₀ hη]
        exact h2
    · refine ext3 ?_ ?_ ?_
      · simp only [boxChart_apply_zero, Fin.isValue, Matrix.cons_val_zero]
        field_simp
        ring
      · simp only [boxChart_apply_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp
        ring
      · simp only [boxChart_apply_two, Fin.isValue, Matrix.cons_val]
        field_simp
        ring

/-- The vertical projection of a point of the chart. -/
theorem vertProj_boxChart (q₀ : E3) (ε η : ℝ) (p : E3) :
    vertProj (boxChart q₀ ε η p) = !₂[q₀ 0 + ε * p 0, q₀ 1 + ε * p 1] := by
  simp [vertProj]

/-- The height of the hill is between `0` and `1`. -/
theorem abs_hill_le (x : ℝ) : |hill x| ≤ 1 := by
  rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The hill has height `1` at the origin. -/
theorem hill_zero : hill 0 = 1 := by
  rw [hill]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- The link of the cores of a family of bands, in formulas. -/
theorem coreLink_apply {n : ℕ} (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (i : Fin n) (θ : ℝ) : coreLink b hb i θ = b i (θ / (2 * Real.pi), 0) :=
  rfl

namespace IsStandardCrossing

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n}

/-- The two cores through the box: for `t ∈ [-3, 3]` the core of one band runs through the arc
`(t, 0, hill t)` of the chart and the core of one band through the arc `(0, t, -hill t)`. -/
theorem exists_windows (hs : IsStandardCrossing b hb D q₀ ε η) :
    ∃ (i₁ i₂ : Fin n) (t₁ c₁ t₂ c₂ : ℝ), c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      (∀ t ∈ Set.Icc (-3 : ℝ) 3, b i₁ (t₁ + c₁ * t, 0) = boxChart q₀ ε η !₂[t, 0, hill t]) ∧
      ∀ t ∈ Set.Icc (-3 : ℝ) 3, b i₂ (t₂ + c₂ * t, 0) = boxChart q₀ ε η !₂[0, t, -hill t] := by
  obtain ⟨i₁, t₁, c₁, e₁, hc₁, -, h₁⟩ := hs.cross_over
  obtain ⟨i₂, t₂, c₂, e₂, hc₂, -, h₂⟩ := hs.cross_under
  refine ⟨i₁, i₂, t₁, c₁, t₂, c₂, hc₁, hc₂, fun t ht => ?_, fun t ht => ?_⟩
  · have h := h₁ t ht 0 ⟨by norm_num, by norm_num⟩
    rw [mul_zero] at h
    rw [h, overStrip]
    simp
  · have h := h₂ t ht 0 ⟨by norm_num, by norm_num⟩
    rw [mul_zero] at h
    rw [h, underStrip]
    simp

/-- A point of a core in the box lies on one of the two standard arcs. -/
theorem core_mem_box (hs : IsStandardCrossing b hb D q₀ ε η) {i : Fin n} {s : ℝ}
    (h : b i (s, 0) ∈ boxChart q₀ ε η '' crossBox) :
    ∃ t : ℝ, |t| ≤ 5 / 2 ∧ (b i (s, 0) = boxChart q₀ ε η !₂[t, 0, hill t] ∨
      b i (s, 0) = boxChart q₀ ε η !₂[0, t, -hill t]) := by
  have hmem : b i (s, 0) ∈ bandSet b ∩ boxChart q₀ ε η '' crossBox :=
    ⟨⟨i, s, 0, by simp, rfl⟩, h⟩
  rw [hs.inter] at hmem
  obtain ⟨p, ⟨hp, hbox⟩, hpe⟩ := hmem
  have hinj := hb.2.2.2.1
  have hb0 := hbox 0
  have hb1 := hbox 1
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp0, hp2⟩
  · obtain ⟨i₁, t₁, c₁, e₁, -, he₁, h₁⟩ := hs.cross_over
    have hs' : 4 * p 1 ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hp1
      constructor <;> linarith [hp1.1, hp1.2]
    have ht' : p 0 ∈ Set.Icc (-3 : ℝ) 3 := by
      rw [abs_le] at hb0
      constructor <;> linarith [hb0.1, hb0.2]
    have hstrip : overStrip (p 0, 4 * p 1) = p := by
      refine ext3 ?_ ?_ ?_
      · simp [overStrip]
      · simp [overStrip]
      · simp [overStrip, hp2]
    have h := h₁ (p 0) ht' (4 * p 1) hs'
    rw [hstrip, hpe] at h
    have he : |e₁ * (4 * p 1)| ≤ 1 := by
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hs'
    obtain ⟨-, h0, -⟩ := hinj i₁ i _ _ _ _ he (by simp) h
    have hp10 : p 1 = 0 := by
      have he0 : e₁ ≠ 0 := by
        intro h'
        rw [h', abs_zero] at he₁
        exact zero_ne_one he₁
      rcases mul_eq_zero.1 h0 with h' | h'
      · exact absurd h' he0
      · linarith
    refine ⟨p 0, hb0, Or.inl ?_⟩
    rw [← hpe]
    congr 1
    exact ext3 (by simp) (by simp [hp10]) (by simp [hp2])
  · obtain ⟨i₂, t₂, c₂, e₂, -, he₂, h₂⟩ := hs.cross_under
    have hs' : 4 * p 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [abs_le] at hp0
      constructor <;> linarith [hp0.1, hp0.2]
    have ht' : p 1 ∈ Set.Icc (-3 : ℝ) 3 := by
      rw [abs_le] at hb1
      constructor <;> linarith [hb1.1, hb1.2]
    have hstrip : underStrip (p 1, 4 * p 0) = p := by
      refine ext3 ?_ ?_ ?_
      · simp [underStrip]
      · simp [underStrip]
      · simp [underStrip, hp2]
    have h := h₂ (p 1) ht' (4 * p 0) hs'
    rw [hstrip, hpe] at h
    have he : |e₂ * (4 * p 0)| ≤ 1 := by
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hs'
    obtain ⟨-, h0, -⟩ := hinj i₂ i _ _ _ _ he (by simp) h
    have hp00 : p 0 = 0 := by
      have he0 : e₂ ≠ 0 := by
        intro h'
        rw [h', abs_zero] at he₂
        exact zero_ne_one he₂
      rcases mul_eq_zero.1 h0 with h' | h'
      · exact absurd h' he0
      · linarith
    refine ⟨p 1, hb1, Or.inr ?_⟩
    rw [← hpe]
    congr 1
    exact ext3 (by simp [hp00]) (by simp) (by simp [hp2])

/-- Over the shadow square of the box the cores are the two standard arcs. -/
theorem carrier_inter_column (hs : IsStandardCrossing b hb D q₀ ε η) :
    (coreLink b hb).carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
      boxChart q₀ ε η '' (crossArcs ∩ crossBox) := by
  have hε := hs.pos_fst
  ext q
  constructor
  · rintro ⟨hq, h0, h1⟩
    obtain ⟨i, θ, rfl⟩ : ∃ i θ, coreLink b hb i θ = q := by
      simpa [Knot.Link.carrier] using hq
    rw [coreLink_apply] at h0 h1 ⊢
    obtain ⟨t, ht, h | h⟩ := hs.core_mem_box (hs.column i _ h0 h1)
    · rw [h]
      refine Set.mem_image_of_mem _ ⟨Or.inl ⟨by simp, by simp⟩, fun k => ?_⟩
      fin_cases k
      · simpa using ht
      · simpa using (by norm_num : (0 : ℝ) ≤ 5 / 2)
      · simpa using (abs_hill_le t).trans (by norm_num)
    · rw [h]
      refine Set.mem_image_of_mem _ ⟨Or.inr ⟨by simp, by simp⟩, fun k => ?_⟩
      fin_cases k
      · simpa using (by norm_num : (0 : ℝ) ≤ 5 / 2)
      · simpa using ht
      · simpa using (abs_hill_le t).trans (by norm_num)
  · rintro ⟨p, ⟨hp, hbox⟩, rfl⟩
    obtain ⟨i₁, i₂, t₁, c₁, t₂, c₂, -, -, h₁, h₂⟩ := hs.exists_windows
    have hb0 := hbox 0
    have hb1 := hbox 1
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp0, hp2⟩
    · have ht' : p 0 ∈ Set.Icc (-3 : ℝ) 3 := by
        rw [abs_le] at hb0
        constructor <;> linarith [hb0.1, hb0.2]
      have hp' : p = !₂[p 0, 0, hill (p 0)] := ext3 (by simp) (by simp [hp1]) (by simp [hp2])
      refine ⟨?_, ?_, ?_⟩
      · have hmem : coreLink b hb i₁ (2 * Real.pi * (t₁ + c₁ * p 0)) ∈
            (coreLink b hb).carrier := by
          simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range]
          exact ⟨i₁, _, rfl⟩
        rw [coreLink_apply, mul_div_cancel_left₀ _ hpi, h₁ (p 0) ht', ← hp'] at hmem
        exact hmem
      · simp only [boxChart_apply_zero, add_sub_cancel_left, abs_mul, abs_of_pos hε]
        nlinarith
      · simp only [boxChart_apply_one, add_sub_cancel_left, hp1, mul_zero, abs_zero]
        positivity
    · have ht' : p 1 ∈ Set.Icc (-3 : ℝ) 3 := by
        rw [abs_le] at hb1
        constructor <;> linarith [hb1.1, hb1.2]
      have hp' : p = !₂[0, p 1, -hill (p 1)] := ext3 (by simp [hp0]) (by simp) (by simp [hp2])
      refine ⟨?_, ?_, ?_⟩
      · have hmem : coreLink b hb i₂ (2 * Real.pi * (t₂ + c₂ * p 1)) ∈
            (coreLink b hb).carrier := by
          simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range]
          exact ⟨i₂, _, rfl⟩
        rw [coreLink_apply, mul_div_cancel_left₀ _ hpi, h₂ (p 1) ht', ← hp'] at hmem
        exact hmem
      · simp only [boxChart_apply_zero, add_sub_cancel_left, hp0, mul_zero, abs_zero]
        positivity
      · simp only [boxChart_apply_one, add_sub_cancel_left, abs_mul, abs_of_pos hε]
        nlinarith

/-- The only double point of the projection of the cores over the shadow square of the box is its
centre: if two different points of the cores have the same vertical projection and one of them
lies in the box, then so does the other, and they lie over the centre. -/
theorem eq_center_of_double (hs : IsStandardCrossing b hb D q₀ ε η) {i j : Fin n} {s t : ℝ}
    (hst : vertProj (b i (s, 0)) = vertProj (b j (t, 0))) (hne : b i (s, 0) ≠ b j (t, 0))
    (hin : b i (s, 0) ∈ boxChart q₀ ε η '' crossBox) :
    vertProj (b i (s, 0)) = vertProj q₀ ∧ b j (t, 0) ∈ boxChart q₀ ε η '' crossBox := by
  have hε := hs.pos_fst
  have hη := hs.pos_snd
  have h0 : b i (s, 0) 0 = b j (t, 0) 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hst
    simpa [vertProj] using this
  have h1 : b i (s, 0) 1 = b j (t, 0) 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hst
    simpa [vertProj] using this
  have hin' := (mem_image_crossBox_iff hε hη).1 hin
  have hjn : b j (t, 0) ∈ boxChart q₀ ε η '' crossBox :=
    hs.column j t (h0 ▸ hin'.1) (h1 ▸ hin'.2.1)
  refine ⟨?_, hjn⟩
  obtain ⟨τ, -, hτ | hτ⟩ := hs.core_mem_box hin <;>
    obtain ⟨τ', -, hτ' | hτ'⟩ := hs.core_mem_box hjn
  · exfalso
    rw [hτ, hτ'] at h0
    simp only [boxChart_apply_zero, Fin.isValue, Matrix.cons_val_zero,
      add_right_inj] at h0
    have : τ = τ' := mul_left_cancel₀ hε.ne' h0
    exact hne (by rw [hτ, hτ', this])
  · rw [hτ, hτ'] at h0 h1
    simp only [boxChart_apply_zero, boxChart_apply_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_right_inj, mul_zero] at h0 h1
    have hτ0 : τ = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hε.ne'
      · exact h
    rw [hτ, hτ0, vertProj_boxChart]
    simp [vertProj]
  · rw [hτ, hτ'] at h0 h1
    simp only [boxChart_apply_zero, boxChart_apply_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_right_inj, mul_zero] at h0 h1
    have hτ0 : τ = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hε.ne'
      · exact h
    rw [hτ, hτ0, vertProj_boxChart]
    simp [vertProj]
  · exfalso
    rw [hτ, hτ'] at h1
    simp only [boxChart_apply_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, add_right_inj] at h1
    have : τ = τ' := mul_left_cancel₀ hε.ne' h1
    exact hne (by rw [hτ, hτ', this])

/-- The centre of the shadow square is a crossing of the projection of the cores, and the strand
along the first axis passes over. -/
theorem exists_crossing (hs : IsStandardCrossing b hb D q₀ ε η) :
    ∃ (i₁ i₂ : Fin n) (θ₁ θ₂ : ℝ), D i₁ θ₁ = vertProj q₀ ∧ D i₂ θ₂ = vertProj q₀ ∧
      ¬ SameParam i₁ i₂ θ₁ θ₂ ∧ D.IsOver i₁ θ₁ := by
  have hη := hs.pos_snd
  obtain ⟨i₁, i₂, t₁, c₁, t₂, c₂, -, -, h₁, h₂⟩ := hs.exists_windows
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have z3 : (0 : ℝ) ∈ Set.Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have e₁ : coreLink b hb i₁ (2 * Real.pi * t₁) = boxChart q₀ ε η !₂[0, 0, 1] := by
    have h := h₁ 0 z3
    rw [mul_zero, add_zero, hill_zero] at h
    rw [coreLink_apply, mul_div_cancel_left₀ _ hpi, h]
  have e₂ : coreLink b hb i₂ (2 * Real.pi * t₂) = boxChart q₀ ε η !₂[0, 0, -1] := by
    have h := h₂ 0 z3
    rw [mul_zero, add_zero, hill_zero] at h
    rw [coreLink_apply, mul_div_cancel_left₀ _ hpi, h]
  have d₁ : D i₁ (2 * Real.pi * t₁) = vertProj q₀ := by
    rw [hs.proj.1, e₁, vertProj_boxChart]
    simp [vertProj]
  have d₂ : D i₂ (2 * Real.pi * t₂) = vertProj q₀ := by
    rw [hs.proj.1, e₂, vertProj_boxChart]
    simp [vertProj]
  have hlt : coreLink b hb i₂ (2 * Real.pi * t₂) 2 < coreLink b hb i₁ (2 * Real.pi * t₁) 2 := by
    rw [e₁, e₂]
    simp only [boxChart_apply_two, Fin.isValue, Matrix.cons_val]
    linarith
  have hne : ¬ SameParam i₁ i₂ (2 * Real.pi * t₁) (2 * Real.pi * t₂) := by
    rintro ⟨rfl, k, hk⟩
    have hper : coreLink b hb i₁ (2 * Real.pi * t₁) = coreLink b hb i₁ (2 * Real.pi * t₂) := by
      have e : 2 * Real.pi * t₁ = 2 * Real.pi * t₂ + k * (2 * Real.pi) := by linarith
      rw [e]
      exact ((coreLink b hb).periodic i₁).int_mul k _
    rw [hper] at hlt
    exact lt_irrefl _ hlt
  exact ⟨i₁, i₂, _, _, d₁, d₂, hne, (hs.proj.2 i₁ i₂ _ _ (d₁.trans d₂.symm) hne).2 hlt⟩

/-- The order of the heights of the cores over a double point of the projection after a change
of the crossing: let the cores of a second family of bands `bm` coincide with those of `b`
outside the box and have the opposite height above the centre `q₀` inside.  Then over a double
point of the projection the order of the heights of the cores of `bm` is that of the cores of
`b`, except over the point under `q₀`, where it is reversed. -/
theorem lt_crossingChange_iff (hs : IsStandardCrossing b hb D q₀ ε η) {bm : Fin n → ℝ × ℝ → E3}
    (hbm : IsBandFamily 𝓘(ℝ, E3) bm)
    (houtm : ∀ i s, b i (s, 0) ∉ boxChart q₀ ε η '' crossBox → bm i (s, 0) = b i (s, 0))
    (hinm : ∀ i s, b i (s, 0) ∈ boxChart q₀ ε η '' crossBox →
      bm i (s, 0) 2 - q₀ 2 = -(b i (s, 0) 2 - q₀ 2))
    {i j : Fin n} {s t : ℝ} (hst : D i s = D j t) (hne : ¬ SameParam i j s t) :
    coreLink bm hbm j t 2 < coreLink bm hbm i s 2 ↔
      (coreLink b hb j t 2 < coreLink b hb i s 2 ↔ D i s ≠ vertProj q₀) := by
  have hε := hs.pos_fst
  have hK : coreLink b hb i s ≠ coreLink b hb j t := fun h => hne ((coreLink b hb).injective h)
  have hv : vertProj (coreLink b hb i s) = vertProj (coreLink b hb j t) := by
    rw [← hs.proj.1, ← hs.proj.1]
    exact hst
  have hz : coreLink b hb i s 2 ≠ coreLink b hb j t 2 := fun h =>
    hK (eq_of_vertProj_eq_of_apply_two_eq hv h)
  simp only [coreLink_apply] at hK hv hz ⊢
  by_cases hin : b i (s / (2 * Real.pi), 0) ∈ boxChart q₀ ε η '' crossBox
  · obtain ⟨hcen, hjn⟩ := hs.eq_center_of_double hv hK hin
    have e1 := hinm i _ hin
    have e2 := hinm j _ hjn
    have hD : D i s = vertProj q₀ := by
      rw [hs.proj.1]
      exact hcen
    constructor
    · intro h
      refine ⟨fun h' => ?_, fun h' => absurd hD h'⟩
      exfalso
      linarith
    · intro h
      have h1 : ¬ (b j (t / (2 * Real.pi), 0) 2 < b i (s / (2 * Real.pi), 0) 2) :=
        fun h' => (h.1 h') hD
      have h2 := lt_of_le_of_ne (not_lt.1 h1) hz
      linarith
  · by_cases hjn : b j (t / (2 * Real.pi), 0) ∈ boxChart q₀ ε η '' crossBox
    · exact absurd (hs.eq_center_of_double hv.symm hK.symm hjn).2 hin
    · have hD : D i s ≠ vertProj q₀ := by
        intro h
        rw [hs.proj.1, coreLink_apply] at h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
        simp only [vertProj] at h0 h1
        have h0' : b i (s / (2 * Real.pi), 0) 0 = q₀ 0 := by simpa using h0
        have h1' : b i (s / (2 * Real.pi), 0) 1 = q₀ 1 := by simpa using h1
        refine hin (hs.column i _ ?_ ?_)
        · rw [h0', sub_self, abs_zero]
          positivity
        · rw [h1', sub_self, abs_zero]
          positivity
      rw [houtm i _ hin, houtm j _ hjn]
      exact ⟨fun h => ⟨fun _ => hD, fun _ => h⟩, fun h => h.2 hD⟩

end IsStandardCrossing

end KauffmanSphere

end Skein
