/-
The heights over a diagram of a triangulated surface can be made those of the standard crossing
of ribbons at a crossing of the diagram, without changing the isotopy class of the tangle.
-/
import Canon.Lemmas.QuantumTrace.Unique.CrossingChart
import Canon.Lemmas.QuantumTrace.Unique.DiagramIsotopy
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingBall

/-!
# The standard heights at a crossing of a diagram

Let the closed curves `y i` and the arcs `x j` form a diagram over a triangulated surface
(`Skein.IsTangleDiagram`), with admissible heights (`Skein.IsDiagramParam`), and let `κ` be a
chart at a crossing of the diagram (`Skein.IsCrossingChart`) in which the branch through the
first axis passes over the branch through the second axis.  This file changes the heights over
the two branches, inside the chart, to those of the standard crossing of ribbons
(`Skein.IsHillAt`): the new heights are admissible, and the stated tangle over the diagram stays
in its isotopy class, since the two branches at every crossing and the ends on every edge keep
their order (`Skein.isotopicB_faceDiagramTangle`).

## Main statements

* `Skein.IsCrossingChart.four_mul_abs_lt`: the two pieces of the curves in a chart at a
  crossing are shorter than half a period.
* `Skein.IsCrossingChart.not_sameParam`: the two axes of a chart at a crossing meet at the
  crossing only.
* `Skein.IsCrossingChart.eq_of_sameParam₁`, `Skein.IsCrossingChart.eq_of_sameParam₂`: the only
  crossing of the diagram on the two axes of a chart at a crossing is that crossing.
* `Skein.IsCrossingChart.exists_isHillAt`: heights which are those of the standard crossing of
  ribbons in the chart, admissible, with an isotopic stated tangle, and equal to the given
  heights outside the chart.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ}
  {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {κ : ℝ × ℝ → Fin 3 → ℝ}
  {k₁ k₂ : Fin n ⊕ Fin m} {τ₁ τ₂ c₁ c₂ : ℝ}

/-- Two times of curves of a diagram which are the same point of the curves as one parameter are
the same time of the same curve. -/
theorem eq_of_sameParam {k k' k₀ : Fin n ⊕ Fin m} {τ τ' s : ℝ} (hτ : τ ∈ diagramDom n m k)
    (hτ' : τ' ∈ diagramDom n m k') (h : KRel.SameParam k k₀ τ s)
    (h' : KRel.SameParam k' k₀ τ' s) : (k, τ) = (k', τ') := by
  obtain ⟨hk, h⟩ := h
  obtain ⟨hk', h'⟩ := h'
  obtain rfl : k = k' := hk.trans hk'.symm
  refine Prod.ext rfl ?_
  rcases k with i | j
  · have hz : ∃ z : ℤ, s = τ + z := by
      rcases h with rfl | ⟨-, z, rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨z, rfl⟩
    have hz' : ∃ z : ℤ, s = τ' + z := by
      rcases h' with rfl | ⟨-, z, rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := hz
    obtain ⟨z', hz'⟩ := hz'
    have h1 : τ ∈ Ico (0 : ℝ) 1 := hτ
    have h2 : τ' ∈ Ico (0 : ℝ) 1 := hτ'
    have h3 : ((z' - z : ℤ) : ℝ) < 1 := by
      push_cast
      linarith [h1.2, h2.1]
    have h4 : (-1 : ℝ) < ((z' - z : ℤ) : ℝ) := by
      push_cast
      linarith [h1.1, h2.2]
    have h5 : z' - z = 0 := by
      have h3' : z' - z < 1 := by exact_mod_cast h3
      have h4' : -1 < z' - z := by exact_mod_cast h4
      omega
    have h6 : ((z' - z : ℤ) : ℝ) = 0 := by
      rw [h5]
      simp
    push_cast at h6
    change τ = τ'
    linarith
  · have e1 : τ = s := by
      rcases h with h | ⟨hk, -⟩
      · exact h
      · simp at hk
    have e2 : τ' = s := by
      rcases h' with h' | ⟨hk, -⟩
      · exact h'
      · simp at hk
    exact e1.trans e2.symm

/-- A piece of an arc at the distance at most `4 |c₀|` from a time `τ₀`, which does not reach
the ends of the arc, consists of times of `(0, 1)`. -/
theorem add_mul_mem_Ioo_of_window {τ₀ c₀ u : ℝ}
    (hw : 0 < τ₀ - 4 * |c₀| ∧ τ₀ + 4 * |c₀| < 1) (hu : u ∈ Icc (-4 : ℝ) 4) :
    τ₀ + c₀ * u ∈ Ioo (0 : ℝ) 1 := by
  have h1 : |c₀ * u| ≤ 4 * |c₀| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hu) (abs_nonneg _)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- A time `t` of the curve `k₀` of a diagram at a distance less than `4 |c₀|` from a translate
of the time `τ₀` by an integer is the same point of the curve as a parameter `τ₀ + c₀ u` with
`u` in `[-4, 4]`, when the piece of these parameters does not reach the ends of an arc. -/
theorem exists_sameParam_of_abs_sub_lt {k₀ : Fin n ⊕ Fin m} {τ₀ c₀ t : ℝ} (hc : c₀ ≠ 0)
    (hw : k₀.isRight → 0 < τ₀ - 4 * |c₀| ∧ τ₀ + 4 * |c₀| < 1)
    (ht : k₀.isRight → t ∈ Icc (0 : ℝ) 1) {z : ℤ} (h : |t - τ₀ - z| < 4 * |c₀|) :
    ∃ u ∈ Icc (-4 : ℝ) 4, KRel.SameParam k₀ k₀ t (τ₀ + c₀ * u) := by
  have hc' : 0 < |c₀| := abs_pos.2 hc
  have he : τ₀ + c₀ * ((t - τ₀ - z) / c₀) = t - z := by
    field_simp
    ring
  refine ⟨(t - τ₀ - z) / c₀, ?_, rfl, ?_⟩
  · refine abs_le.1 ?_
    rw [abs_div, div_le_iff₀ hc']
    exact h.le
  · rw [he]
    rcases k₀ with i | j
    · exact Or.inr ⟨rfl, -z, by push_cast; ring⟩
    · left
      obtain ⟨h1, h2⟩ := hw rfl
      obtain ⟨h3, h4⟩ := ht rfl
      obtain ⟨h5, h6⟩ := abs_lt.1 h
      have h7 : (z : ℝ) < 1 := by linarith
      have h8 : (-1 : ℝ) < z := by linarith
      have h9 : z = 0 := by
        have h7' : z < 1 := by exact_mod_cast h7
        have h8' : -1 < z := by exact_mod_cast h8
        omega
      simp [h9]

namespace IsCrossingChart

/-- The second speed of a chart at a crossing does not vanish. -/
theorem speed_ne' (hχ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂) : c₂ ≠ 0 := by
  rcases hχ.speed with h | h <;> rw [h]
  · exact hχ.speed_ne
  · exact neg_ne_zero.2 hχ.speed_ne

/-- The two speeds of a chart at a crossing have the same absolute value. -/
theorem abs_speed (hχ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂) : |c₂| = |c₁| := by
  rcases hχ.speed with h | h <;> rw [h]
  exact abs_neg c₁

/-- **The pieces of the curves in a chart at a crossing are short.**  The piece of the first
branch in a chart at a crossing of a diagram, which is the piece of the times at the distance at
most `4 |c₁|` from the time of the crossing, is shorter than half a period: the chart is
injective on its first axis, and a closed curve has the period `1`. -/
theorem four_mul_abs_lt (hd : IsTangleDiagram lam g y f x)
    (hχ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂) : 4 * |c₁| < 1 / 2 := by
  rcases k₁ with i | j
  · by_contra hcon
    rw [not_lt] at hcon
    have hc' : 0 < |c₁| := abs_pos.2 hχ.speed_ne
    have hinv : 0 < 1 / |c₁| := one_div_pos.2 hc'
    have hinv' : 1 / |c₁| ≤ 8 := by
      rw [div_le_iff₀ hc']
      linarith
    have h0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
    have hu₀ : (-4 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
    have hu₁ : -4 + 1 / |c₁| ∈ Icc (-4 : ℝ) 4 := ⟨by linarith, by linarith⟩
    have hper : Function.Periodic (y i) 1 := (hd.isFaceLoop i).periodic
    have he : κ (-4, 0) = κ (-4 + 1 / |c₁|, 0) := by
      rw [hχ.axis₁ _ hu₀, hχ.axis₁ _ hu₁]
      change y i (τ₁ + c₁ * -4) = y i (τ₁ + c₁ * (-4 + 1 / |c₁|))
      rcases abs_cases c₁ with ⟨h, -⟩ | ⟨h, -⟩
      · have e : τ₁ + c₁ * (-4 + 1 / |c₁|) = τ₁ + c₁ * -4 + 1 := by
          rw [h]
          have hne : c₁ ≠ 0 := hχ.speed_ne
          field_simp
          ring
        rw [e, hper]
      · have e : τ₁ + c₁ * -4 = τ₁ + c₁ * (-4 + 1 / |c₁|) + 1 := by
          rw [h]
          have hne : c₁ ≠ 0 := hχ.speed_ne
          field_simp
          ring
        rw [e, hper]
    have h1 := congrArg Prod.fst (hχ.injOn ⟨hu₀, h0⟩ ⟨hu₁, h0⟩ he)
    simp only at h1
    linarith
  · obtain ⟨h1, h2⟩ := hχ.window₁ rfl
    linarith

/-- **The axes of a chart at a crossing meet at the crossing only.**  A parameter of the piece
of the first branch in a chart at a crossing of a diagram and a parameter of the piece of the
second branch are never the same point of one curve. -/
theorem not_sameParam (hd : IsTangleDiagram lam g y f x)
    (hχ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂) {u v : ℝ} (hu : u ∈ Icc (-4 : ℝ) 4)
    (hv : v ∈ Icc (-4 : ℝ) 4) : ¬ KRel.SameParam k₁ k₂ (τ₁ + c₁ * u) (τ₂ + c₂ * v) := by
  intro hs
  have h0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have he : κ (u, 0) = κ (0, v) := by
    rw [hχ.axis₁ u hu, hχ.axis₂ v hv]
    exact hd.diagramCurve_eq_of_sameParam hs
  have h1 := hχ.injOn ⟨hu, h0⟩ ⟨h0, hv⟩ he
  obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := ⟨congrArg Prod.fst h1, (congrArg Prod.snd h1).symm⟩
  rw [mul_zero, add_zero, mul_zero, add_zero] at hs
  exact hχ.ne (eq_of_sameParam hχ.mem₁ hχ.mem₂ hs KRel.SameParam.rfl)

/-- **The crossings on the first axis of a chart at a crossing.**  If a time `τ` of the curve
`k` of a diagram is a point of the piece of the first branch in a chart at the crossing of the
curve `k₁` at the time `τ₁` with the curve `k₂` at the time `τ₂`, and the diagram passes a
second time through this point, at the time `τ'` of the curve `k'`, then `(k, τ)` is
`(k₁, τ₁)` and `(k', τ')` is `(k₂, τ₂)`. -/
theorem eq_of_sameParam₁ (hd : IsTangleDiagram lam g y f x)
    (hχ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂) {k k' : Fin n ⊕ Fin m} {τ τ' u : ℝ}
    (hτ : τ ∈ diagramDom n m k) (hτ' : τ' ∈ diagramDom n m k') (hne : (k, τ) ≠ (k', τ'))
    (hx : diagramCurve y x k τ = diagramCurve y x k' τ') (hu : u ∈ Icc (-4 : ℝ) 4)
    (hs : KRel.SameParam k k₁ τ (τ₁ + c₁ * u)) : (k, τ) = (k₁, τ₁) ∧ (k', τ') = (k₂, τ₂) := by
  have h0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have he : diagramCurve y x k' τ' = κ (u, 0) := by
    rw [← hx, hχ.axis₁ u hu]
    exact hd.diagramCurve_eq_of_sameParam hs
  rcases hχ.column k' τ' hτ' u hu 0 h0 he with ⟨-, hs'⟩ | ⟨rfl, hs'⟩
  · exact absurd (eq_of_sameParam hτ hτ' hs hs') hne
  · rw [mul_zero, add_zero] at hs hs'
    exact ⟨eq_of_sameParam hτ hχ.mem₁ hs KRel.SameParam.rfl,
      eq_of_sameParam hτ' hχ.mem₂ hs' KRel.SameParam.rfl⟩

/-- **The crossings on the second axis of a chart at a crossing.**  If a time `τ` of the curve
`k` of a diagram is a point of the piece of the second branch in a chart at the crossing of the
curve `k₁` at the time `τ₁` with the curve `k₂` at the time `τ₂`, and the diagram passes a
second time through this point, at the time `τ'` of the curve `k'`, then `(k, τ)` is
`(k₂, τ₂)` and `(k', τ')` is `(k₁, τ₁)`. -/
theorem eq_of_sameParam₂ (hd : IsTangleDiagram lam g y f x)
    (hχ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂) {k k' : Fin n ⊕ Fin m} {τ τ' v : ℝ}
    (hτ : τ ∈ diagramDom n m k) (hτ' : τ' ∈ diagramDom n m k') (hne : (k, τ) ≠ (k', τ'))
    (hx : diagramCurve y x k τ = diagramCurve y x k' τ') (hv : v ∈ Icc (-4 : ℝ) 4)
    (hs : KRel.SameParam k k₂ τ (τ₂ + c₂ * v)) : (k, τ) = (k₂, τ₂) ∧ (k', τ') = (k₁, τ₁) := by
  have h0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have he : diagramCurve y x k' τ' = κ (0, v) := by
    rw [← hx, hχ.axis₂ v hv]
    exact hd.diagramCurve_eq_of_sameParam hs
  rcases hχ.column k' τ' hτ' 0 h0 v hv he with ⟨rfl, hs'⟩ | ⟨-, hs'⟩
  · rw [mul_zero, add_zero] at hs hs'
    exact ⟨eq_of_sameParam hτ hχ.mem₂ hs KRel.SameParam.rfl,
      eq_of_sameParam hτ' hχ.mem₁ hs' KRel.SameParam.rfl⟩
  · exact absurd (eq_of_sameParam hτ hτ' hs hs') hne

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **The standard heights at a crossing.**  Let `lam` be a smooth ideal triangulation of a
surface all of whose edges are boundary edges, and let `κ` be a chart at the crossing of the
curve `k₁` at the time `τ₁` with the curve `k₂` at the time `τ₂` of a diagram with heights
`ηc`, `ηa` admissible with the half-width `r`, the first branch passing over the second.  For
every height `h₀`, half-width `0 < r' ≤ r` and scale `ρ > r'` there are heights `ηc'`, `ηa'`,
admissible with the half-width `r'`, which are those of the standard crossing of ribbons scaled
by `ρ` about the height `h₀` in the chart, whose stated tangles are isotopic to those of the
given heights, and which are the given heights at the times that are no points of the two
pieces of the branches in the chart. -/
theorem exists_isHillAt (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ} {r : ℝ}
    (hp : IsDiagramParam lam g y f x ηc ηa r) (hχ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    (hover : diagramHeight ηc ηa k₂ τ₂ < diagramHeight ηc ηa k₁ τ₁) (h₀ : ℝ) {ρ r' : ℝ}
    (hr' : 0 < r') (hrr : r' ≤ r) (hρ : r' < ρ) :
    ∃ (ηc' : Fin n → ℝ → ℝ) (ηa' : Fin m → ℝ → ℝ)
      (hp' : IsDiagramParam lam g y f x ηc' ηa' r'),
      (∀ σ, (faceDiagramTangle hp σ).IsotopicB (faceDiagramTangle hp' σ)) ∧
        IsHillAt ηc' ηa' k₁ k₂ τ₁ τ₂ c₁ c₂ h₀ ρ ∧
        ∀ (k : Fin n ⊕ Fin m) (τ : ℝ), τ ∈ diagramDom n m k →
          (∀ u ∈ Icc (-4 : ℝ) 4, ¬ KRel.SameParam k k₁ τ (τ₁ + c₁ * u)) →
          (∀ v ∈ Icc (-4 : ℝ) 4, ¬ KRel.SameParam k k₂ τ (τ₂ + c₂ * v)) →
          diagramHeight ηc' ηa' k τ = diagramHeight ηc ηa k τ := by
  classical
  have hc₁ : c₁ ≠ 0 := hχ.speed_ne
  have hc₂ : c₂ ≠ 0 := hχ.speed_ne'
  have hl₁ : 4 * |c₁| < 1 / 2 := hχ.four_mul_abs_lt hd
  have hl₂ : 4 * |c₂| < 1 / 2 := by
    rw [hχ.abs_speed]
    exact hl₁
  have hpos₁ : 0 < 4 * |c₁| := mul_pos (by norm_num) (abs_pos.2 hc₁)
  have hpos₂ : 0 < 4 * |c₂| := mul_pos (by norm_num) (abs_pos.2 hc₂)
  have h0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have h34 : ∀ {u : ℝ}, u ∈ Icc (-3 : ℝ) 3 → u ∈ Icc (-4 : ℝ) 4 := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  -- a plateau and the hill, at the scale of the chart
  obtain ⟨ζ, hζ, hζ0, hζ1⟩ : ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ t, 7 / 8 ≤ |t| → ζ t = 0) ∧
      ∀ t, |t| ≤ 3 / 4 → ζ t = 1 := by
    refine ⟨fun t => Real.smoothTransition ((49 - 64 * (t * t)) / 13),
      Real.smoothTransition.contDiff.comp (by fun_prop), fun t ht => ?_, fun t ht => ?_⟩
    · refine Real.smoothTransition.zero_of_nonpos ?_
      have h1 : (7 / 8 : ℝ) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (by norm_num) ht 2
      nlinarith
    · refine Real.smoothTransition.one_of_one_le ?_
      have h1 : t ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) ht 2
      nlinarith
  have hξ : ContDiff ℝ ∞ fun t : ℝ => hill (4 * t) := contDiff_hill.comp (by fun_prop)
  have hξ0 : ∀ t : ℝ, 1 / 4 ≤ |t| → hill (4 * t) = 0 := fun t ht =>
    hill_of_one_le (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith)
  -- the values of the plateau and of the hill on a piece run at the speed `c`
  have hval : ∀ {c u : ℝ}, c ≠ 0 → u ∈ Icc (-3 : ℝ) 3 →
      |c * u| ≤ 4 * |c| ∧ ζ (c * u / (4 * |c|)) = 1 ∧ hill (4 * (c * u / (4 * |c|))) = hill u := by
    intro c u hc hu
    have hc' : 0 < |c| := abs_pos.2 hc
    have hu' : |u| ≤ 3 := abs_le.2 hu
    refine ⟨?_, hζ1 _ ?_, ?_⟩
    · rw [abs_mul]
      nlinarith
    · rw [abs_div, abs_mul, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        div_le_iff₀ (by positivity)]
      nlinarith
    · rcases abs_cases c with ⟨hh, -⟩ | ⟨hh, -⟩
      · rw [hh]
        congr 1
        field_simp
      · rw [hh, ← hill_neg u]
        congr 1
        field_simp
  obtain ⟨β₁, hβ₁, hβ₁p, hβ₁1, hβ₁0, -⟩ := KCF.exists_contDiff_periodic_one_bump hζ
    (r := 7 / 8) (by norm_num) hζ0 τ₁ hpos₁ hl₁
  obtain ⟨χ₁, hχ₁, hχ₁p, hχ₁1, hχ₁0, -⟩ := KCF.exists_contDiff_periodic_one_bump hξ
    (r := 1 / 4) (by norm_num) hξ0 τ₁ hpos₁ hl₁
  obtain ⟨β₂, hβ₂, hβ₂p, hβ₂1, hβ₂0, -⟩ := KCF.exists_contDiff_periodic_one_bump hζ
    (r := 7 / 8) (by norm_num) hζ0 τ₂ hpos₂ hl₂
  obtain ⟨χ₂, hχ₂, hχ₂p, hχ₂1, hχ₂0, -⟩ := KCF.exists_contDiff_periodic_one_bump hξ
    (r := 1 / 4) (by norm_num) hξ0 τ₂ hpos₂ hl₂
  -- the plateaus and the hills vanish at the times that are no points of the two pieces
  have hz₁ : ∀ t : ℝ, (k₁.isRight → t ∈ Icc (0 : ℝ) 1) →
      (∀ u ∈ Icc (-4 : ℝ) 4, ¬ KRel.SameParam k₁ k₁ t (τ₁ + c₁ * u)) → β₁ t = 0 ∧ χ₁ t = 0 := by
    intro t ht hn
    have hfar : ∀ z : ℤ, 4 * |c₁| ≤ |t - τ₁ - z| := fun z => by
      by_contra hlt
      obtain ⟨u, hu, hs⟩ := exists_sameParam_of_abs_sub_lt hc₁ hχ.window₁ ht (not_le.1 hlt)
      exact hn u hu hs
    exact ⟨hβ₁0 t hfar, hχ₁0 t hfar⟩
  have hz₂ : ∀ t : ℝ, (k₂.isRight → t ∈ Icc (0 : ℝ) 1) →
      (∀ v ∈ Icc (-4 : ℝ) 4, ¬ KRel.SameParam k₂ k₂ t (τ₂ + c₂ * v)) → β₂ t = 0 ∧ χ₂ t = 0 := by
    intro t ht hn
    have hfar : ∀ z : ℤ, 4 * |c₂| ≤ |t - τ₂ - z| := fun z => by
      by_contra hlt
      obtain ⟨v, hv, hs⟩ := exists_sameParam_of_abs_sub_lt hc₂ hχ.window₂ ht (not_le.1 hlt)
      exact hn v hv hs
    exact ⟨hβ₂0 t hfar, hχ₂0 t hfar⟩
  -- the new heights
  obtain ⟨H, hH⟩ : ∃ H : Fin n ⊕ Fin m → ℝ → ℝ, H = diagramHeight ηc ηa := ⟨_, rfl⟩
  have hHs : ∀ k, ContDiff ℝ ∞ (H k) := by
    rw [hH]
    rintro (i | j)
    · exact hp.1 i
    · exact hp.2.2.1 j
  obtain ⟨G, hG⟩ : ∃ G : Fin n ⊕ Fin m → ℝ → ℝ, ∀ k t, G k t =
      H k t + (if k = k₁ then β₁ t * (h₀ - H k t) + ρ * χ₁ t else 0) +
        (if k = k₂ then β₂ t * (h₀ - H k t) - ρ * χ₂ t else 0) := ⟨_, fun _ _ => rfl⟩
  have hGH : diagramHeight (fun i => G (Sum.inl i)) (fun j => G (Sum.inr j)) = G := by
    funext k
    cases k <;> rfl
  have hGs : ∀ k, ContDiff ℝ ∞ (G k) := by
    intro k
    have e : G k = fun t => H k t + (if k = k₁ then β₁ t * (h₀ - H k t) + ρ * χ₁ t else 0) +
        (if k = k₂ then β₂ t * (h₀ - H k t) - ρ * χ₂ t else 0) := funext (hG k)
    rw [e]
    refine ((hHs k).add ?_).add ?_
    · split_ifs
      · exact (hβ₁.mul (contDiff_const.sub (hHs k))).add (contDiff_const.mul hχ₁)
      · exact contDiff_const
    · split_ifs
      · exact (hβ₂.mul (contDiff_const.sub (hHs k))).sub (contDiff_const.mul hχ₂)
      · exact contDiff_const
  have hGp : ∀ i τ, G (Sum.inl i) (τ + 1) = G (Sum.inl i) τ := by
    intro i τ
    have e : H (Sum.inl i) (τ + 1) = H (Sum.inl i) τ := by
      rw [hH]
      exact hp.2.1 i τ
    rw [hG, hG, hβ₁p τ, hχ₁p τ, hβ₂p τ, hχ₂p τ, e]
  -- the heights of the standard crossing on the two pieces
  have key₁ : ∀ u ∈ Icc (-3 : ℝ) 3, G k₁ (τ₁ + c₁ * u) = h₀ + ρ * hill u := by
    intro u hu
    obtain ⟨e1, e2, e3⟩ := hval hc₁ hu
    have eβ : β₁ (τ₁ + c₁ * u) = 1 := by rw [hβ₁1 _ e1, e2]
    have eχ : χ₁ (τ₁ + c₁ * u) = hill u := by rw [hχ₁1 _ e1, e3]
    have e0 : k₁ = k₂ → β₂ (τ₁ + c₁ * u) = 0 ∧ χ₂ (τ₁ + c₁ * u) = 0 := by
      intro hk
      refine hz₂ _ (fun hr => ?_) fun v hv hs => ?_
      · rw [← hk] at hr
        exact Ioo_subset_Icc_self (add_mul_mem_Ioo_of_window (hχ.window₁ hr) (h34 hu))
      · refine hχ.not_sameParam hd (h34 hu) hv ?_
        rw [hk]
        exact hs
    rw [hG, if_pos rfl, eβ, eχ]
    split_ifs with hk
    · rw [(e0 hk).1, (e0 hk).2]
      ring
    · ring
  have key₂ : ∀ u ∈ Icc (-3 : ℝ) 3, G k₂ (τ₂ + c₂ * u) = h₀ - ρ * hill u := by
    intro u hu
    obtain ⟨e1, e2, e3⟩ := hval hc₂ hu
    have eβ : β₂ (τ₂ + c₂ * u) = 1 := by rw [hβ₂1 _ e1, e2]
    have eχ : χ₂ (τ₂ + c₂ * u) = hill u := by rw [hχ₂1 _ e1, e3]
    have e0 : k₂ = k₁ → β₁ (τ₂ + c₂ * u) = 0 ∧ χ₁ (τ₂ + c₂ * u) = 0 := by
      intro hk
      refine hz₁ _ (fun hr => ?_) fun v hv hs => ?_
      · rw [← hk] at hr
        exact Ioo_subset_Icc_self (add_mul_mem_Ioo_of_window (hχ.window₂ hr) (h34 hu))
      · refine hχ.not_sameParam hd hv (h34 hu) ?_
        rw [hk]
        exact hs.symm
    rw [hG, if_pos rfl, eβ, eχ]
    split_ifs with hk
    · rw [(e0 hk).1, (e0 hk).2]
      ring
    · ring
  have hG₁ : G k₁ τ₁ = h₀ + ρ := by
    have := key₁ 0 h0
    rwa [mul_zero, add_zero, hill_zero, mul_one] at this
  have hG₂ : G k₂ τ₂ = h₀ - ρ := by
    have := key₂ 0 h0
    rwa [mul_zero, add_zero, hill_zero, mul_one] at this
  -- the heights change on the two pieces only
  have hsame : ∀ (k : Fin n ⊕ Fin m) (τ : ℝ), τ ∈ diagramDom n m k →
      (∀ u ∈ Icc (-4 : ℝ) 4, ¬ KRel.SameParam k k₁ τ (τ₁ + c₁ * u)) →
      (∀ v ∈ Icc (-4 : ℝ) 4, ¬ KRel.SameParam k k₂ τ (τ₂ + c₂ * v)) → G k τ = H k τ := by
    intro k τ hτ hn₁ hn₂
    have hdom : k.isRight → τ ∈ Icc (0 : ℝ) 1 := fun hr => by
      obtain ⟨j, rfl⟩ := Sum.isRight_iff.1 hr
      exact hτ
    rw [hG]
    have e1 : (if k = k₁ then β₁ τ * (h₀ - H k τ) + ρ * χ₁ τ else 0) = 0 := by
      split_ifs with hk
      · subst hk
        obtain ⟨a, b⟩ := hz₁ τ hdom hn₁
        rw [a, b]
        ring
      · rfl
    have e2 : (if k = k₂ then β₂ τ * (h₀ - H k τ) - ρ * χ₂ τ else 0) = 0 := by
      split_ifs with hk
      · subst hk
        obtain ⟨a, b⟩ := hz₂ τ hdom hn₂
        rw [a, b]
        ring
      · rfl
    rw [e1, e2, add_zero, add_zero]
  -- a crossing keeps its two heights, or it is the crossing of the chart
  have hpair : ∀ (k k' : Fin n ⊕ Fin m) (τ τ' : ℝ), τ ∈ diagramDom n m k →
      τ' ∈ diagramDom n m k' → (k, τ) ≠ (k', τ') →
      diagramCurve y x k τ = diagramCurve y x k' τ' →
      (G k τ = H k τ ∧ G k' τ' = H k' τ') ∨ ((k, τ) = (k₁, τ₁) ∧ (k', τ') = (k₂, τ₂)) ∨
        ((k, τ) = (k₂, τ₂) ∧ (k', τ') = (k₁, τ₁)) := by
    intro k k' τ τ' hτ hτ' hne hx
    by_cases hn₁ : ∀ u ∈ Icc (-4 : ℝ) 4, ¬ KRel.SameParam k k₁ τ (τ₁ + c₁ * u)
    swap
    · push Not at hn₁
      obtain ⟨u, hu, hs⟩ := hn₁
      exact Or.inr (Or.inl (hχ.eq_of_sameParam₁ hd hτ hτ' hne hx hu hs))
    by_cases hn₂ : ∀ v ∈ Icc (-4 : ℝ) 4, ¬ KRel.SameParam k k₂ τ (τ₂ + c₂ * v)
    swap
    · push Not at hn₂
      obtain ⟨v, hv, hs⟩ := hn₂
      exact Or.inr (Or.inr (hχ.eq_of_sameParam₂ hd hτ hτ' hne hx hv hs))
    by_cases hn₁' : ∀ u ∈ Icc (-4 : ℝ) 4, ¬ KRel.SameParam k' k₁ τ' (τ₁ + c₁ * u)
    swap
    · push Not at hn₁'
      obtain ⟨u, hu, hs⟩ := hn₁'
      obtain ⟨a, b⟩ := hχ.eq_of_sameParam₁ hd hτ' hτ hne.symm hx.symm hu hs
      exact Or.inr (Or.inr ⟨b, a⟩)
    by_cases hn₂' : ∀ v ∈ Icc (-4 : ℝ) 4, ¬ KRel.SameParam k' k₂ τ' (τ₂ + c₂ * v)
    swap
    · push Not at hn₂'
      obtain ⟨v, hv, hs⟩ := hn₂'
      obtain ⟨a, b⟩ := hχ.eq_of_sameParam₂ hd hτ' hτ hne.symm hx.symm hv hs
      exact Or.inr (Or.inl ⟨b, a⟩)
    exact Or.inl ⟨hsame k τ hτ hn₁ hn₂, hsame k' τ' hτ' hn₁' hn₂'⟩
  -- the heights of the ends do not change
  have hend : ∀ p : Fin m × Bool, arcEndHeight (fun j => G (Sum.inr j)) p = arcEndHeight ηa p := by
    intro p
    have hmem : endParam p.2 ∈ diagramDom n m (Sum.inr p.1) := by
      change endParam p.2 ∈ Icc (0 : ℝ) 1
      cases p.2 <;> simp [endParam]
    have hout : ∀ {k₀ : Fin n ⊕ Fin m} {τ₀ c₀ : ℝ},
        (k₀.isRight → 0 < τ₀ - 4 * |c₀| ∧ τ₀ + 4 * |c₀| < 1) → ∀ u ∈ Icc (-4 : ℝ) 4,
        ¬ KRel.SameParam (Sum.inr p.1) k₀ (endParam p.2) (τ₀ + c₀ * u) := by
      rintro k₀ τ₀ c₀ hw u hu ⟨rfl, hs⟩
      have hI := add_mul_mem_Ioo_of_window (hw rfl) hu
      rcases hs with hs | ⟨hl, -⟩
      · rw [← hs] at hI
        rcases endParam_mem p.2 with h1 | h1
        · rw [h1] at hI
          exact lt_irrefl _ hI.1
        · rw [h1] at hI
          exact lt_irrefl _ hI.2
      · simp at hl
    have := hsame (Sum.inr p.1) (endParam p.2) hmem (hout hχ.window₁) (hout hχ.window₂)
    rw [hH] at this
    exact this
  -- the new heights are admissible
  have hsep₁₂ : 2 * r' < |G k₁ τ₁ - G k₂ τ₂| := by
    rw [hG₁, hG₂, show h₀ + ρ - (h₀ - ρ) = 2 * ρ by ring, abs_of_pos (by linarith)]
    linarith
  have hp' : IsDiagramParam lam g y f x (fun i => G (Sum.inl i)) (fun j => G (Sum.inr j)) r' := by
    refine hd.isDiagramParam h hside (fun i => hGs _) hGp (fun j => hGs _) hr'
      (fun k k' τ τ' hτ hτ' hne hf hx => ?_) fun p q e hpq hpe hqe => ?_
    · rw [hGH]
      rcases hpair k k' τ τ' hτ hτ' hne hx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b, hH]
        exact lt_of_le_of_lt (by linarith)
          (hp.two_mul_lt_abs_diagramHeight_sub hτ hτ' hne hf hx)
      · rw [Prod.mk.injEq] at a b
        rw [a.1, a.2, b.1, b.2]
        exact hsep₁₂
      · rw [Prod.mk.injEq] at a b
        rw [a.1, a.2, b.1, b.2, abs_sub_comm]
        exact hsep₁₂
    · rw [hend, hend]
      exact lt_of_le_of_lt (by linarith)
        (hp.two_mul_lt_abs_arcEndHeight_sub hside hd hpq hpe hqe)
  refine ⟨fun i => G (Sum.inl i), fun j => G (Sum.inr j), hp', fun σ => ?_, ?_, ?_⟩
  · refine isotopicB_faceDiagramTangle h hside hd hp hp'
      (fun k k' τ τ' hτ hτ' hne hf hx => ?_) (fun p q e _ _ => ?_) σ
    · rw [hGH]
      rcases hpair k k' τ τ' hτ hτ' hne hx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b, hH]
      · rw [Prod.mk.injEq] at a b
        rw [a.1, a.2, b.1, b.2, hG₁, hG₂]
        exact ⟨fun hlt => absurd hover (not_lt.2 hlt.le), fun hlt => by linarith⟩
      · rw [Prod.mk.injEq] at a b
        rw [a.1, a.2, b.1, b.2, hG₁, hG₂]
        exact ⟨fun _ => by linarith, fun _ => hover⟩
    · rw [hend, hend]
  · intro u hu
    rw [hGH]
    exact ⟨key₁ u hu, key₂ u hu⟩
  · rw [hGH, ← hH]
    exact hsame

end IsCrossingChart

end Skein
