import Canon.Topology.Knot.RibbonTangle.Core
import Mathlib.Topology.ContinuousMap.Weierstrass

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A continuous positive function on a compact space is bounded below by a positive number. -/
theorem exists_pos_le_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m : X → ℝ} (hm : Continuous m) (hpos : ∀ x, 0 < m x) : ∃ η : ℝ, 0 < η ∧ ∀ x, η ≤ m x := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn ⟨hX.some, mem_univ _⟩ hm.continuousOn
    exact ⟨m x₀, hpos x₀, fun x => hx₀ (mem_univ x)⟩
  · exact ⟨1, one_pos, fun x => (hX ⟨x⟩).elim⟩

/-- A real polynomial, read as a function, is smooth. -/
theorem contDiff_polynomial_eval (q : Polynomial ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun h => q.eval h := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : ℝ => a * x ^ n :=
      contDiff_const.mul (contDiff_id.pow n)
    simpa only [Polynomial.eval_monomial] using h1

/-- Two placed tangles separated by a continuous curve are separated by a smooth one (a
polynomial in the height). -/
theorem exists_smooth_separator {T₁ T₂ : RibbonTangle Lab} {f₁ f₂ : ℝ × ℝ → ℝ} {g : C(ℝ, ℝ)}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h₁ : ∀ x, f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2) < g (T₁.toFun x).2.2)
    (h₂ : ∀ x, g (T₂.toFun x).2.2 < f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2)) :
    ∃ g' : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g' ∧
      (∀ x, f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2) < g' (T₁.toFun x).2.2) ∧
      ∀ x, g' (T₂.toFun x).2.2 < f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2) := by
  have hc₁ : Continuous fun x => g (T₁.toFun x).2.2 - f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2) := by
    have ht := T₁.toFun.continuous
    exact (g.continuous.comp (continuous_snd.comp (continuous_snd.comp ht))).sub
      (hf₁.comp ((continuous_fst.comp ht).prodMk (continuous_snd.comp (continuous_snd.comp ht))))
  have hc₂ : Continuous fun x => f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2) - g (T₂.toFun x).2.2 := by
    have ht := T₂.toFun.continuous
    exact (hf₂.comp ((continuous_fst.comp ht).prodMk
      (continuous_snd.comp (continuous_snd.comp ht)))).sub
      (g.continuous.comp (continuous_snd.comp (continuous_snd.comp ht)))
  obtain ⟨η₁, hη₁, hm₁⟩ := exists_pos_le_of_compactSpace hc₁ fun x => sub_pos.2 (h₁ x)
  obtain ⟨η₂, hη₂, hm₂⟩ := exists_pos_le_of_compactSpace hc₂ fun x => sub_pos.2 (h₂ x)
  set η := min η₁ η₂ with hηdef
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g g.continuous.continuousOn
    (η / 2) (by positivity)
  refine ⟨fun h => p.eval h, contDiff_polynomial_eval p, fun x => ?_, fun x => ?_⟩
  · have hmem := T₁.mem_Icc x
    have hx := abs_lt.1 (hp _ hmem)
    have := hm₁ x
    have := min_le_left η₁ η₂
    show f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2) < p.eval (T₁.toFun x).2.2
    linarith
  · have hmem := T₂.mem_Icc x
    have hx := abs_lt.1 (hp _ hmem)
    have := hm₂ x
    have := min_le_right η₁ η₂
    show p.eval (T₂.toFun x).2.2 < f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2)
    linarith

end TangleStacking
