/-
Smooth paths of block configurations and diagrams of moving points, the tools that produce the
ribbon diagrams of vertical and braided ribbons over the square (Cooke, Excision of skein
categories and factorisation homology, Definition 1.5 and Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.Block
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Relation

/-!
# Paths of blocks and diagrams of moving points

This file has three parts: smooth paths of block configurations and their homotopies,
configurations of rectangular blocks, and the ribbon diagram swept out by finitely many framed
points that move in the square without collisions.
-/

/-!
## Paths of block configurations and their homotopies

The structure morphisms of the category of ribbon graphs over the square (associator, unitors,
braiding, twist) are traced out by smooth paths of block configurations; their coherence laws
come from homotopies between such paths. This file defines paths, straight paths,
concatenation and homotopy, and proves that two paths with the same ends inside a class of
configurations that retracts onto a convex class are homotopic.
-/

open scoped ContDiff

namespace RibbonGraphB

/-- The smooth transition function takes the value `1 / 2` at `1 / 2`. -/
theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hpos : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [Real.smoothTransition, h]
  field_simp
  ring

/-- The smooth step between `a` and `b` takes the value `1 / 2` at the midpoint. -/
theorem smoothStep_midpoint {a b : ℝ} (hab : a < b) : smoothStep a b ((a + b) / 2) = 1 / 2 := by
  have h : ((a + b) / 2 - a) / (b - a) = 1 / 2 := by
    have hne : b - a ≠ 0 := by linarith
    field_simp
    ring
  rw [smoothStep, h, smoothTransition_half]

/-- The smooth transition function has derivative `2` at `1 / 2`. -/
theorem hasDerivAt_smoothTransition_half : HasDerivAt Real.smoothTransition 2 (1 / 2) := by
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hne' : (1 : ℝ) - 1 / 2 ≠ 0 := by norm_num
  have hG : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹))
      (Real.exp (-(1 / 2 : ℝ)⁻¹) * (- -(((1 / 2 : ℝ)) ^ 2)⁻¹)) (1 / 2) :=
    ((hasDerivAt_inv hne).neg).exp
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
  have hH : HasDerivAt (fun x : ℝ => Real.exp (-(1 - x)⁻¹))
      (Real.exp (-((1 : ℝ) - 1 / 2)⁻¹) * (- (-(((1 : ℝ) - 1 / 2) ^ 2)⁻¹ * -1))) (1 / 2) :=
    (((hasDerivAt_inv hne').comp (1 / 2 : ℝ) hsub).neg).exp
  have hev : Real.smoothTransition =ᶠ[nhds (1 / 2 : ℝ)]
      fun x => Real.exp (-x⁻¹) / (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with x hx
    have h1 : ¬ x ≤ 0 := not_le.2 hx.1
    have h2 : ¬ 1 - x ≤ 0 := not_le.2 (by linarith [hx.2])
    simp only [Real.smoothTransition, expNegInvGlue, h1, h2, if_false]
  have hpos : 0 < Real.exp (-(1 / 2 : ℝ)⁻¹) := Real.exp_pos _
  have hden : Real.exp (-(1 / 2 : ℝ)⁻¹) + Real.exp (-((1 : ℝ) - 1 / 2)⁻¹) ≠ 0 := by
    have : 0 < Real.exp (-((1 : ℝ) - 1 / 2)⁻¹) := Real.exp_pos _
    linarith
  have hd := hG.div (hG.add hH) hden
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [Pi.add_apply, e]
  generalize Real.exp (-(1 / 2 : ℝ)⁻¹) = E at hpos
  have hE0 : E ≠ 0 := hpos.ne'
  field_simp
  ring

/-- The derivative of the smooth step between `a` and `b` at the midpoint is `2 / (b - a)`. -/
theorem deriv_smoothStep_midpoint {a b : ℝ} (hab : a < b) :
    deriv (smoothStep a b) ((a + b) / 2) = 2 / (b - a) := by
  have hne : b - a ≠ 0 := by linarith
  have h : ((a + b) / 2 - a) / (b - a) = 1 / 2 := by
    field_simp
    ring
  have hin : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) ((a + b) / 2) := by
    simpa using ((hasDerivAt_id ((a + b) / 2)).sub_const a).div_const (b - a)
  have hcomp : HasDerivAt (smoothStep a b) (2 * (1 / (b - a))) ((a + b) / 2) := by
    have h2 : HasDerivAt Real.smoothTransition 2 (((a + b) / 2 - a) / (b - a)) := by
      rw [h]
      exact hasDerivAt_smoothTransition_half
    exact h2.comp ((a + b) / 2) hin
  rw [hcomp.deriv]
  ring

/-- The derivative of the smooth step between `a` and `b` is positive at the midpoint. -/
theorem deriv_smoothStep_midpoint_pos {a b : ℝ} (hab : a < b) :
    0 < deriv (smoothStep a b) ((a + b) / 2) := by
  rw [deriv_smoothStep_midpoint hab]
  have : 0 < b - a := by linarith
  positivity

/-- The smooth step between `a` and `b` has the derivative `2 / (b - a)` at the midpoint. -/
theorem hasDerivAt_smoothStep_midpoint {a b : ℝ} (hab : a < b) :
    HasDerivAt (smoothStep a b) (2 / (b - a)) ((a + b) / 2) := by
  have h := ((contDiff_smoothStep a b).differentiable (by simp) ((a + b) / 2)).hasDerivAt
  rwa [deriv_smoothStep_midpoint hab] at h

/-- The glueing function `expNegInvGlue` is strictly increasing on the half line of numbers
that are not negative. -/
theorem expNegInvGlue_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    expNegInvGlue x < expNegInvGlue y := by
  have hy : 0 < y := lt_of_le_of_lt hx hxy
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, expNegInvGlue.zero_of_nonpos le_rfl]
    exact expNegInvGlue.pos_of_pos hy
  · simp only [expNegInvGlue, not_le.2 h0, not_le.2 hy, if_false]
    apply Real.exp_lt_exp.2
    have : y⁻¹ < x⁻¹ := inv_strictAnti₀ h0 hxy
    linarith

/-- The smooth transition function is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_smoothTransition : StrictMonoOn Real.smoothTransition (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have h1 : expNegInvGlue x < expNegInvGlue y := expNegInvGlue_lt hx.1 hxy
  have h2 : expNegInvGlue (1 - y) ≤ expNegInvGlue (1 - x) := by
    rcases hy.2.eq_or_lt with h | h
    · rw [h, sub_self, expNegInvGlue.zero_of_nonpos le_rfl]
      exact expNegInvGlue.nonneg _
    · exact (expNegInvGlue_lt (by linarith) (by linarith)).le
  have h3 : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (by linarith [hy.2])
  have h4 := expNegInvGlue.nonneg x
  have h5 := expNegInvGlue.nonneg (1 - y)
  have hdx := Real.smoothTransition.pos_denom x
  have hdy := Real.smoothTransition.pos_denom y
  unfold Real.smoothTransition
  rw [div_lt_div_iff₀ hdx hdy]
  nlinarith

/-- The smooth step between `a` and `b` is strictly increasing on `[a, b]`. -/
theorem strictMonoOn_smoothStep {a b : ℝ} (hab : a < b) :
    StrictMonoOn (smoothStep a b) (Set.Icc a b) := by
  intro x hx y hy hxy
  have hba : 0 < b - a := by linarith
  unfold smoothStep
  apply strictMonoOn_smoothTransition
  · exact ⟨div_nonneg (by linarith [hx.1]) hba.le, (div_le_one hba).2 (by linarith [hx.2])⟩
  · exact ⟨div_nonneg (by linarith [hy.1]) hba.le, (div_le_one hba).2 (by linarith [hy.2])⟩
  · exact div_lt_div_of_pos_right (by linarith) hba

/-- The derivative of the smooth transition function is positive on the open interval
`(0, 1)`. -/
theorem deriv_smoothTransition_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv Real.smoothTransition x := by
  have hne : x ≠ 0 := hx.1.ne'
  have hne' : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  have hG : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹))
      (Real.exp (-x⁻¹) * (- -(x ^ 2)⁻¹)) x :=
    ((hasDerivAt_inv hne).neg).exp
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hH : HasDerivAt (fun x : ℝ => Real.exp (-(1 - x)⁻¹))
      (Real.exp (-((1 : ℝ) - x)⁻¹) * (- (-(((1 : ℝ) - x) ^ 2)⁻¹ * -1))) x :=
    (((hasDerivAt_inv hne').comp x hsub).neg).exp
  have hev : Real.smoothTransition =ᶠ[nhds x]
      fun x => Real.exp (-x⁻¹) / (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have h1 : ¬ y ≤ 0 := not_le.2 hy.1
    have h2 : ¬ 1 - y ≤ 0 := not_le.2 (by linarith [hy.2])
    simp only [Real.smoothTransition, expNegInvGlue, h1, h2, if_false]
  have hE : 0 < Real.exp (-x⁻¹) := Real.exp_pos _
  have hF : 0 < Real.exp (-((1 : ℝ) - x)⁻¹) := Real.exp_pos _
  have hden : Real.exp (-x⁻¹) + Real.exp (-((1 : ℝ) - x)⁻¹) ≠ 0 := by linarith
  have hd := hG.div (hG.add hH) hden
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  have hx2 : 0 < (x ^ 2)⁻¹ := inv_pos.2 (pow_pos hx.1 2)
  have hy2 : 0 < (((1 : ℝ) - x) ^ 2)⁻¹ := inv_pos.2 (pow_pos (by linarith [hx.2]) 2)
  simp only [Pi.add_apply]
  apply div_pos _ (pow_pos (by linarith) 2)
  generalize Real.exp (-x⁻¹) = E at hE
  generalize Real.exp (-((1 : ℝ) - x)⁻¹) = F at hF
  generalize (x ^ 2)⁻¹ = A at hx2
  generalize (((1 : ℝ) - x) ^ 2)⁻¹ = B at hy2
  nlinarith [mul_pos (mul_pos hE hF) hx2, mul_pos (mul_pos hE hF) hy2]

/-- The derivative of the smooth step between `a` and `b` is positive on the open interval
`(a, b)`. -/
theorem deriv_smoothStep_pos {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Ioo a b) :
    0 < deriv (smoothStep a b) t := by
  have hba : 0 < b - a := by linarith
  have hin : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) t := by
    simpa using ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have hmem : (t - a) / (b - a) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [ht.1]) hba, (div_lt_one hba).2 (by linarith [ht.2])⟩
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((t - a) / (b - a)))
      ((t - a) / (b - a)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (smoothStep a b)
      (deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a))) t := h2.comp t hin
  rw [hcomp.deriv]
  exact mul_pos (deriv_smoothTransition_pos hmem) (by positivity)

/-- The velocity of a vector that turns at the middle of the time interval. If the length `c` is
`1 / 2` near the time `1 / 2`, the vector of length `c t` and of angle
`v * smoothStep (4 / 9) (5 / 9) t` has, at the time `1 / 2`, the velocity
`(-(9 * v * sin (v / 2)), 9 * v * cos (v / 2))`. -/
theorem hasDerivAt_turn_half {c : ℝ → ℝ} (hc : c =ᶠ[nhds (1 / 2)] fun _ => 1 / 2) (v : ℝ) :
    HasDerivAt (fun t => (c t * Real.cos (v * smoothStep (4 / 9) (5 / 9) t),
      c t * Real.sin (v * smoothStep (4 / 9) (5 / 9) t)))
      (-(9 * v * Real.sin (v / 2)), 9 * v * Real.cos (v / 2)) (1 / 2) := by
  have hs : HasDerivAt (smoothStep (4 / 9) (5 / 9)) 18 (1 / 2) := by
    have h := hasDerivAt_smoothStep_midpoint (a := 4 / 9) (b := 5 / 9) (by norm_num)
    norm_num at h
    exact h
  have hv : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 := by
    have h := smoothStep_midpoint (a := 4 / 9) (b := 5 / 9) (by norm_num)
    norm_num at h
    exact h
  have hφ : HasDerivAt (fun t => v * smoothStep (4 / 9) (5 / 9) t) (v * 18) (1 / 2) :=
    hs.const_mul v
  have h1 : HasDerivAt (fun t => 1 / 2 * Real.cos (v * smoothStep (4 / 9) (5 / 9) t))
      (1 / 2 * (-Real.sin (v * smoothStep (4 / 9) (5 / 9) (1 / 2)) * (v * 18))) (1 / 2) :=
    hφ.cos.const_mul (1 / 2)
  have h2 : HasDerivAt (fun t => 1 / 2 * Real.sin (v * smoothStep (4 / 9) (5 / 9) t))
      (1 / 2 * (Real.cos (v * smoothStep (4 / 9) (5 / 9) (1 / 2)) * (v * 18))) (1 / 2) :=
    hφ.sin.const_mul (1 / 2)
  have h3 := h1.prodMk h2
  have hev : (fun t => (c t * Real.cos (v * smoothStep (4 / 9) (5 / 9) t),
      c t * Real.sin (v * smoothStep (4 / 9) (5 / 9) t))) =ᶠ[nhds (1 / 2)]
      fun t => (1 / 2 * Real.cos (v * smoothStep (4 / 9) (5 / 9) t),
        1 / 2 * Real.sin (v * smoothStep (4 / 9) (5 / 9) t)) := by
    filter_upwards [hc] with t ht
    rw [ht]
  refine (h3.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hv]
  have e : v * (1 / 2) = v / 2 := by ring
  rw [e]
  refine Prod.ext ?_ ?_
  · show 1 / 2 * (-Real.sin (v / 2) * (v * 18)) = -(9 * v * Real.sin (v / 2))
    ring
  · show 1 / 2 * (Real.cos (v / 2) * (v * 18)) = 9 * v * Real.cos (v / 2)
    ring

namespace Block

variable {ι : Type*} [Fintype ι]

/-- A path of block configurations: a smooth family of block configurations, parametrised by
the real line, which is constant near time `0` and before, and near time `1` and after. -/
structure IsPath (P : ℝ → ι → Block) : Prop where
  contDiff : ContDiff ℝ ∞ P
  isConfig : ∀ t, IsConfig (P t)
  const_near : ∃ δ > 0, (∀ t ≤ δ, P t = P 0) ∧ ∀ t, 1 - δ ≤ t → P t = P 1

/-- One step of homotopy between two paths of block configurations: a jointly smooth
two-parameter family of block configurations from the first path to the second which agrees
with the first path near both ends of the time interval. -/
def HomotopyStep (P P' : ℝ → ι → Block) : Prop :=
  ∃ H : ℝ → ℝ → ι → Block, ContDiff ℝ ∞ (fun z : ℝ × ℝ => H z.1 z.2) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, IsConfig (H u t)) ∧
    (∃ δ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, (t ≤ δ ∨ 1 - δ ≤ t) → H u t = P t) ∧
    (∀ t, H 0 t = P t) ∧ ∀ t, H 1 t = P' t

/-- Two paths of block configurations are homotopic when they are joined by finitely many
homotopy steps, taken in either direction. -/
def Homotopic (P P' : ℝ → ι → Block) : Prop :=
  Relation.EqvGen HomotopyStep P P'

/-- Homotopy of paths of block configurations is reflexive. -/
theorem Homotopic.refl (P : ℝ → ι → Block) : Homotopic P P :=
  Relation.EqvGen.refl P

/-- Homotopy of paths of block configurations is symmetric. -/
theorem Homotopic.symm {P P' : ℝ → ι → Block} (h : Homotopic P P') : Homotopic P' P :=
  Relation.EqvGen.symm _ _ h

/-- Homotopy of paths of block configurations is transitive. -/
theorem Homotopic.trans {P P' P'' : ℝ → ι → Block} (h : Homotopic P P')
    (h' : Homotopic P' P'') : Homotopic P P'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Reparametrisation: if `P` is a smooth family of block configurations and `μ`, `μ'` are
smooth changes of the time parameter that agree near both ends of the time interval, then
`P ∘ μ` and `P ∘ μ'` are joined by one homotopy step. -/
theorem homotopyStep_reparam {P : ℝ → ι → Block}
    (hP : ContDiff ℝ ∞ P) (hv : ∀ t, IsConfig (P t)) {μ μ' : ℝ → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hμ' : ContDiff ℝ ∞ μ') {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, (t ≤ δ ∨ 1 - δ ≤ t) → μ t = μ' t) :
    HomotopyStep (fun t => P (μ t)) (fun t => P (μ' t)) := by
  refine ⟨fun u t => P ((1 - u) * μ t + u * μ' t), ?_, ?_, ⟨δ, hδ, ?_⟩, ?_, ?_⟩
  · apply hP.comp
    have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => μ z.2) := hμ.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => μ' z.2) := hμ'.comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).mul h1).add (contDiff_fst.mul h2)
  · intro u _ t
    exact hv _
  · intro u _ t ht
    have : (1 - u) * μ t + u * μ' t = μ t := by rw [← h t ht]; ring
    simp only [this]
  · intro t; simp
  · intro t; simp

/-- Straight-line homotopy: two smooth families of block configurations that agree near both
ends of the time interval, and all of whose pointwise convex combinations are block
configurations, are joined by one homotopy step. -/
theorem homotopyStep_of_segment {P P' : ℝ → ι → Block}
    (hP : ContDiff ℝ ∞ P) (hP' : ContDiff ℝ ∞ P')
    (hv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, IsConfig ((1 - u) • P t + u • P' t))
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ t, (t ≤ δ ∨ 1 - δ ≤ t) → P t = P' t) :
    HomotopyStep P P' := by
  refine ⟨fun u t => (1 - u) • P t + u • P' t, ?_, hv, ⟨δ, hδ, ?_⟩, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => P z.2) := hP.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => P' z.2) := hP'.comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).smul h1).add (contDiff_fst.smul h2)
  · intro u _ t ht
    show (1 - u) • P t + u • P' t = P t
    rw [← h t ht, ← add_smul]
    simp
  · intro t; simp
  · intro t; simp

/-- Retraction onto a convex class: let `K` be a class of block configurations and `ρ` a
smooth one-parameter family of maps of families of blocks, starting at the identity,
preserving `K` for parameters in `[0, 1]`, and carrying `K` at parameter `1` into a subclass
`K₁` of `K` closed under convex combinations. Then two smooth paths inside `K` that agree near
both ends of the time interval are homotopic. -/
theorem homotopic_of_retraction {K K₁ : Set (ι → Block)} (hK : ∀ c ∈ K, IsConfig c)
    (ρ : ℝ → (ι → Block) → ι → Block)
    (hρ : ContDiff ℝ ∞ (fun z : ℝ × (ι → Block) => ρ z.1 z.2)) (hρ0 : ∀ c, ρ 0 c = c)
    (hρK : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c ∈ K, ρ s c ∈ K) (hρ1 : ∀ c ∈ K, ρ 1 c ∈ K₁)
    (hK₁ : ∀ c ∈ K₁, ∀ c' ∈ K₁, ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) • c + u • c' ∈ K₁)
    (hK₁K : K₁ ⊆ K) {P P' : ℝ → ι → Block} (hP : ContDiff ℝ ∞ P) (hP' : ContDiff ℝ ∞ P')
    (hPK : ∀ t, P t ∈ K) (hP'K : ∀ t, P' t ∈ K) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, (t ≤ δ ∨ 1 - δ ≤ t) → P t = P' t) : Homotopic P P' := by
  -- the cut-off: `0` near the ends, `1` wherever the two paths may differ
  set χ : ℝ → ℝ := fun t =>
    smoothStep (δ / 3) (2 * δ / 3) t * (1 - smoothStep (1 - 2 * δ / 3) (1 - δ / 3) t) with hχ
  have h1 : δ / 3 < 2 * δ / 3 := by linarith
  have h2 : 1 - 2 * δ / 3 < 1 - δ / 3 := by linarith
  have hχs : ContDiff ℝ ∞ χ :=
    (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))
  have hχ0 : ∀ t, (t ≤ δ / 3 ∨ 1 - δ / 3 ≤ t) → χ t = 0 := by
    intro t ht
    rcases ht with ht | ht
    · simp [hχ, smoothStep_of_le h1 ht]
    · simp [hχ, smoothStep_of_ge h2 ht]
  have hχ1 : ∀ t, ¬ (t ≤ δ ∨ 1 - δ ≤ t) → χ t = 1 := by
    intro t ht
    rw [not_or, not_le, not_le] at ht
    have e1 : smoothStep (δ / 3) (2 * δ / 3) t = 1 := smoothStep_of_ge h1 (by linarith)
    have e2 : smoothStep (1 - 2 * δ / 3) (1 - δ / 3) t = 0 := smoothStep_of_le h2 (by linarith)
    simp [hχ, e1, e2]
  have hχI : ∀ t, χ t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    have a1 := smoothStep_nonneg (δ / 3) (2 * δ / 3) t
    have a2 := smoothStep_le_one (δ / 3) (2 * δ / 3) t
    have a3 := smoothStep_nonneg (1 - 2 * δ / 3) (1 - δ / 3) t
    have a4 := smoothStep_le_one (1 - 2 * δ / 3) (1 - δ / 3) t
    refine ⟨mul_nonneg a1 (by linarith), ?_⟩
    calc χ t ≤ 1 * 1 := mul_le_mul a2 (by linarith) (by linarith) (by norm_num)
      _ = 1 := by norm_num
  -- first leg: push a path into the convex class away from the ends
  have leg : ∀ Q : ℝ → ι → Block, ContDiff ℝ ∞ Q → (∀ t, Q t ∈ K) →
      HomotopyStep Q (fun t => ρ (χ t) (Q t)) := by
    intro Q hQ hQK
    refine ⟨fun u t => ρ (u * χ t) (Q t), ?_, ?_, ⟨δ / 3, by linarith, ?_⟩, ?_, ?_⟩
    · have e1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.1 * χ z.2, Q z.2)) :=
        (contDiff_fst.mul (hχs.comp contDiff_snd)).prodMk (hQ.comp contDiff_snd)
      exact hρ.comp e1
    · intro u hu t
      refine hK _ (hρK _ ⟨mul_nonneg hu.1 (hχI t).1, ?_⟩ _ (hQK t))
      calc u * χ t ≤ 1 * 1 := mul_le_mul hu.2 (hχI t).2 (hχI t).1 (by norm_num)
        _ = 1 := by norm_num
    · intro u _ t ht
      have : χ t = 0 := hχ0 t (by rcases ht with ht | ht <;> [left; right] <;> linarith)
      simp [this, hρ0]
    · intro t; simp [hρ0]
    · intro t; simp
  have hρs : ∀ Q : ℝ → ι → Block, ContDiff ℝ ∞ Q → ContDiff ℝ ∞ (fun t => ρ (χ t) (Q t)) :=
    fun Q hQ => hρ.comp (hχs.prodMk hQ)
  -- middle leg: straight line inside the convex class
  have mid : HomotopyStep (fun t => ρ (χ t) (P t)) (fun t => ρ (χ t) (P' t)) := by
    refine homotopyStep_of_segment (hρs P hP) (hρs P' hP') ?_ hδ ?_
    · intro u hu t
      by_cases ht : t ≤ δ ∨ 1 - δ ≤ t
      · rw [← h t ht, ← add_smul]
        simp only [sub_add_cancel, one_smul]
        exact hK _ (hρK _ (hχI t) _ (hPK t))
      · rw [hχ1 t ht]
        exact hK _ (hK₁K (hK₁ _ (hρ1 _ (hPK t)) _ (hρ1 _ (hP'K t)) u hu))
    · intro t ht
      simp only [h t ht]
  exact (Relation.EqvGen.rel _ _ (leg P hP hPK)).trans _ _ _
    ((Relation.EqvGen.rel _ _ mid).trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (leg P' hP' hP'K))))

/-- Two smooth paths inside a class of block configurations closed under convex combinations
that agree near both ends of the time interval are homotopic. -/
theorem homotopic_of_convex {K : Set (ι → Block)} (hK : ∀ c ∈ K, IsConfig c)
    (hK₁ : ∀ c ∈ K, ∀ c' ∈ K, ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) • c + u • c' ∈ K)
    {P P' : ℝ → ι → Block} (hP : ContDiff ℝ ∞ P) (hP' : ContDiff ℝ ∞ P')
    (hPK : ∀ t, P t ∈ K) (hP'K : ∀ t, P' t ∈ K) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, (t ≤ δ ∨ 1 - δ ≤ t) → P t = P' t) : Homotopic P P' :=
  Relation.EqvGen.rel _ _ (homotopyStep_of_segment hP hP'
    (fun u hu t => hK _ (hK₁ _ (hPK t) _ (hP'K t) u hu)) hδ h)

/-- A path of block configurations is joined to itself by the homotopy step that does not
move. -/
theorem homotopyStep_refl {P : ℝ → ι → Block} (hP : IsPath P) : HomotopyStep P P :=
  ⟨fun _ t => P t, hP.contDiff.comp contDiff_snd, fun _ _ t => hP.isConfig t,
    ⟨1, one_pos, fun _ _ _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- A homotopy step keeps the start of a path. -/
theorem HomotopyStep.start_eq {P P' : ℝ → ι → Block} (h : HomotopyStep P P') : P' 0 = P 0 := by
  obtain ⟨H, -, -, ⟨δ, hδ, he⟩, -, h1⟩ := h
  rw [← h1 0, he 1 ⟨zero_le_one, le_rfl⟩ 0 (Or.inl hδ.le)]

/-- A homotopy step keeps the end of a path. -/
theorem HomotopyStep.finish_eq {P P' : ℝ → ι → Block} (h : HomotopyStep P P') :
    P' 1 = P 1 := by
  obtain ⟨H, -, -, ⟨δ, hδ, he⟩, -, h1⟩ := h
  rw [← h1 1, he 1 ⟨zero_le_one, le_rfl⟩ 1 (Or.inr (by linarith))]

/-- A homotopy step from a path of block configurations ends at a path of block
configurations. -/
theorem HomotopyStep.isPath_right {P P' : ℝ → ι → Block} (h : HomotopyStep P P')
    (hP : IsPath P) : IsPath P' := by
  obtain ⟨H, hH, hc, ⟨δ, hδ, he⟩, -, h1⟩ := h
  obtain ⟨δ₁, hδ₁, hP0, hP1⟩ := hP.const_near
  have e : P' = H 1 := funext fun t => (h1 t).symm
  have hPP' : ∀ t, (t ≤ δ ∨ 1 - δ ≤ t) → P' t = P t := fun t ht => by
    rw [← h1 t]
    exact he 1 ⟨zero_le_one, le_rfl⟩ t ht
  refine ⟨?_, fun t => ?_, ⟨min δ δ₁, lt_min hδ hδ₁, ?_, ?_⟩⟩
  · rw [e]
    exact hH.comp (contDiff_const.prodMk contDiff_id)
  · rw [← h1 t]
    exact hc 1 ⟨zero_le_one, le_rfl⟩ t
  · intro t ht
    rw [hPP' t (Or.inl (ht.trans (min_le_left _ _))), hPP' 0 (Or.inl hδ.le),
      hP0 t (ht.trans (min_le_right _ _))]
  · intro t ht
    rw [hPP' t (Or.inr (by linarith [min_le_left δ δ₁])), hPP' 1 (Or.inr (by linarith)),
      hP1 t (by linarith [min_le_right δ δ₁])]

/-- A homotopy step that ends at a path of block configurations starts from a path of block
configurations. -/
theorem HomotopyStep.isPath_left {P P' : ℝ → ι → Block} (h : HomotopyStep P P')
    (hP' : IsPath P') : IsPath P := by
  obtain ⟨H, hH, hc, ⟨δ, hδ, he⟩, h0, h1⟩ := h
  obtain ⟨δ₁, hδ₁, hP0, hP1⟩ := hP'.const_near
  have e : P = H 0 := funext fun t => (h0 t).symm
  have hPP' : ∀ t, (t ≤ δ ∨ 1 - δ ≤ t) → P t = P' t := fun t ht => by
    rw [← h1 t]
    exact (he 1 ⟨zero_le_one, le_rfl⟩ t ht).symm
  refine ⟨?_, fun t => ?_, ⟨min δ δ₁, lt_min hδ hδ₁, ?_, ?_⟩⟩
  · rw [e]
    exact hH.comp (contDiff_const.prodMk contDiff_id)
  · rw [← h0 t]
    exact hc 0 ⟨le_rfl, zero_le_one⟩ t
  · intro t ht
    rw [hPP' t (Or.inl (ht.trans (min_le_left _ _))), hPP' 0 (Or.inl hδ.le),
      hP0 t (ht.trans (min_le_right _ _))]
  · intro t ht
    rw [hPP' t (Or.inr (by linarith [min_le_left δ δ₁])), hPP' 1 (Or.inr (by linarith)),
      hP1 t (by linarith [min_le_right δ δ₁])]

/-- Homotopic families of blocks are paths of block configurations together, and they have the
same start and the same end. -/
theorem Homotopic.isPath_iff_and_ends {P P' : ℝ → ι → Block} (h : Homotopic P P') :
    (IsPath P ↔ IsPath P') ∧ P' 0 = P 0 ∧ P' 1 = P 1 := by
  induction h with
  | rel P P' h => exact ⟨⟨h.isPath_right, h.isPath_left⟩, h.start_eq, h.finish_eq⟩
  | refl P => exact ⟨Iff.rfl, rfl, rfl⟩
  | symm P P' _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans P Q R _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, ih2.2.1.trans ih1.2.1, ih2.2.2.trans ih1.2.2⟩

end Block

end RibbonGraphB

/-!
## Rectangular blocks

Configurations of axis-parallel rectangular blocks, which carry the tensor product, the
associator, the unitors and the braiding of ribbon graphs over the square. Rectangular blocks
that are separated in one coordinate direction form a block configuration, and this stays true
along segments between two families that are separated in the same way.
-/

open Set

namespace RibbonGraphB

namespace Block

/-- A block is an axis-parallel rectangle inside the closed unit square: its linear part is
diagonal with positive entries and the image of the unit square lies in the unit square. -/
def IsRect (m : Block) : Prop :=
  m.2.1.2 = 0 ∧ m.2.2.1 = 0 ∧ 0 < m.2.1.1 ∧ 0 < m.2.2.2 ∧ 0 ≤ m.1.1 ∧ m.1.1 + m.2.1.1 ≤ 1 ∧
    0 ≤ m.1.2 ∧ m.1.2 + m.2.2.2 ≤ 1

/-- The rectangle `m` lies below the rectangle `m'` in the second coordinate. -/
def YBelow (m m' : Block) : Prop :=
  m.1.2 + m.2.2.2 ≤ m'.1.2

/-- The rectangle `m` lies below the rectangle `m'` in the first coordinate. -/
def XBelow (m m' : Block) : Prop :=
  m.1.1 + m.2.1.1 ≤ m'.1.1

/-- A rectangular block with positive sides inside the unit square is a rectangle. -/
theorem isRect_rect {a w b h : ℝ} (hw : 0 < w) (hh : 0 < h) (ha : 0 ≤ a) (haw : a + w ≤ 1)
    (hb : 0 ≤ b) (hbh : b + h ≤ 1) : IsRect (rect a w b h) :=
  ⟨rfl, rfl, hw, hh, ha, haw, hb, hbh⟩

/-- Convex combinations of rectangles are rectangles. -/
theorem IsRect.combo {m m' : Block} (h : IsRect m) (h' : IsRect m') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsRect ((1 - u) • m + u • m') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := h'
  have hu0 : 0 ≤ u := hu.1
  have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
  have pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - u) * x + u * y := by
    intro x y hx hy
    rcases lt_or_ge 0 u with hlt | hge
    · have := mul_pos hlt hy
      have := mul_nonneg hu1 hx.le
      linarith
    · have hu' : u = 0 := le_antisymm hge hu0
      subst hu'
      simpa using hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1, h1']
  · simp [h2, h2']
  · simpa using pos _ _ h3 h3'
  · simpa using pos _ _ h4 h4'
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [mul_nonneg hu1 h5, mul_nonneg hu0 h5']
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_nonneg hu1 (sub_nonneg.2 h6), mul_nonneg hu0 (sub_nonneg.2 h6')]
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_nonneg hu1 h7, mul_nonneg hu0 h7']
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_nonneg hu1 (sub_nonneg.2 h8), mul_nonneg hu0 (sub_nonneg.2 h8')]

/-- Being below in the second coordinate is kept by convex combinations. -/
theorem YBelow.combo {m n m' n' : Block} (h : YBelow m n) (h' : YBelow m' n') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : YBelow ((1 - u) • m + u • m') ((1 - u) • n + u • n') := by
  have hu0 : 0 ≤ u := hu.1
  have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
  unfold YBelow at *
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [mul_nonneg hu1 (sub_nonneg.2 h), mul_nonneg hu0 (sub_nonneg.2 h')]

/-- Being below in the first coordinate is kept by convex combinations. -/
theorem XBelow.combo {m n m' n' : Block} (h : XBelow m n) (h' : XBelow m' n') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : XBelow ((1 - u) • m + u • m') ((1 - u) • n + u • n') := by
  have hu0 : 0 ≤ u := hu.1
  have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
  unfold XBelow at *
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [mul_nonneg hu1 (sub_nonneg.2 h), mul_nonneg hu0 (sub_nonneg.2 h')]

/-- A rectangle maps the open unit square into itself. -/
theorem IsRect.app_mem {m : Block} (h : IsRect m) {p : ℝ × ℝ} (hp : p ∈ openSquare) :
    m.app p ∈ openSquare := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [openSquare, mem_prod, mem_Ioo] at hp ⊢
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  rw [app_fst, app_snd, h1, h2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [mul_pos p1 h3]
  · nlinarith [mul_pos (sub_pos.2 p2) h3]
  · nlinarith [mul_pos p3 h4]
  · nlinarith [mul_pos (sub_pos.2 p4) h4]

/-- The images of the open unit square under two rectangles, one below the other in the second
coordinate, are disjoint. -/
theorem YBelow.app_ne {m m' : Block} (hm : IsRect m) (hm' : IsRect m') (h : YBelow m m')
    {p q : ℝ × ℝ} (hp : p ∈ openSquare) (hq : q ∈ openSquare) : m.app p ≠ m'.app q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hm'
  simp only [openSquare, mem_prod, mem_Ioo] at hp hq
  intro he
  have e := congrArg Prod.snd he
  rw [app_snd, app_snd, h1, h1'] at e
  unfold YBelow at h
  nlinarith [mul_pos (sub_pos.2 hp.2.2) h4, mul_pos hq.2.1 h4']

/-- The images of the open unit square under two rectangles, one below the other in the first
coordinate, are disjoint. -/
theorem XBelow.app_ne {m m' : Block} (hm : IsRect m) (hm' : IsRect m') (h : XBelow m m')
    {p q : ℝ × ℝ} (hp : p ∈ openSquare) (hq : q ∈ openSquare) : m.app p ≠ m'.app q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hm'
  simp only [openSquare, mem_prod, mem_Ioo] at hp hq
  intro he
  have e := congrArg Prod.fst he
  rw [app_fst, app_fst, h2, h2'] at e
  unfold XBelow at h
  nlinarith [mul_pos (sub_pos.2 hp.1.2) h3, mul_pos hq.1.1 h3']

/-- The way in which two rectangles are separated: the first below the second in the second
coordinate, or the second below the first, or the same in the first coordinate. -/
def Separated (m m' : Block) : Fin 4 → Prop
  | 0 => YBelow m m'
  | 1 => YBelow m' m
  | 2 => XBelow m m'
  | 3 => XBelow m' m

/-- A family of rectangles, any two of which are separated in some way, is a block
configuration. -/
theorem isConfig_of_isRect {κ : Type*} {c : κ → Block} (hr : ∀ j, IsRect (c j))
    (hs : ∀ i j, i ≠ j → ∃ d, Separated (c i) (c j) d) : IsConfig c := by
  refine ⟨fun j => ?_, fun j p hp => (hr j).app_mem hp, fun i j hij p hp q hq => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hr j
    simp only [det, h1, h2]
    nlinarith [mul_pos h3 h4]
  · obtain ⟨d, hd⟩ := hs i j hij
    fin_cases d
    · exact YBelow.app_ne (hr i) (hr j) hd hp hq
    · exact (YBelow.app_ne (hr j) (hr i) hd hq hp).symm
    · exact XBelow.app_ne (hr i) (hr j) hd hp hq
    · exact (XBelow.app_ne (hr j) (hr i) hd hq hp).symm

/-- If two families of rectangles are separated in the same way, pair by pair, then every
convex combination of the two families is a block configuration. -/
theorem isConfig_segment {κ : Type*} {c c' : κ → Block} (hr : ∀ j, IsRect (c j))
    (hr' : ∀ j, IsRect (c' j))
    (hs : ∀ i j, i ≠ j → ∃ d, Separated (c i) (c j) d ∧ Separated (c' i) (c' j) d)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsConfig ((1 - u) • c + u • c') := by
  refine isConfig_of_isRect (fun j => (hr j).combo (hr' j) hu) (fun i j hij => ?_)
  obtain ⟨d, hd, hd'⟩ := hs i j hij
  refine ⟨d, ?_⟩
  fin_cases d
  · exact YBelow.combo hd hd' hu
  · exact YBelow.combo hd hd' hu
  · exact XBelow.combo hd hd' hu
  · exact XBelow.combo hd hd' hu

/-- Two smooth paths of families of rectangles which are separated in the second coordinate, in
the order of the indices, and which agree near both ends of the time interval are homotopic:
the class of such families is closed under convex combinations. -/
theorem homotopic_of_isRect_yBelow {n : ℕ} {P P' : ℝ → Fin n → Block} (hP : ContDiff ℝ ∞ P)
    (hP' : ContDiff ℝ ∞ P') (hr : ∀ t j, IsRect (P t j)) (hr' : ∀ t j, IsRect (P' t j))
    (hy : ∀ t i j, i < j → YBelow (P t i) (P t j))
    (hy' : ∀ t i j, i < j → YBelow (P' t i) (P' t j)) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, (t ≤ δ ∨ 1 - δ ≤ t) → P t = P' t) : Homotopic P P' := by
  refine homotopic_of_convex
    (K := {c | (∀ j, IsRect (c j)) ∧ ∀ i j, i < j → YBelow (c i) (c j)}) ?_ ?_ hP hP'
    (fun t => ⟨hr t, hy t⟩) (fun t => ⟨hr' t, hy' t⟩) hδ h
  · intro c hc
    refine isConfig_of_isRect hc.1 fun i j hij => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨0, hc.2 i j h⟩
    · exact ⟨1, hc.2 j i h⟩
  · intro c hc c' hc' u hu
    exact ⟨fun j => (hc.1 j).combo (hc'.1 j) hu,
      fun i j hij => YBelow.combo (hc.2 i j hij) (hc'.2 i j hij) hu⟩

end Block

end RibbonGraphB

/-!
## Diagrams of moving points

Finitely many framed, coloured, directed points that move smoothly in the open square without
collisions, and that rest near the times `0` and `1`, sweep out a ribbon diagram without
coupons: the ribbon of a point is its world line in the cube. Vertical ribbons, the diagrams of
the associator, the unitors, the braiding and the twist, and all geometric braids are of this
kind.

### Main definitions

* `RibbonGraphB.MovingPoints`: a family of moving framed points.
* `RibbonGraphB.MovingPoints.boundary`: the object formed by the points at a given time.
* `RibbonGraphB.MovingPoints.diagram`: the diagram swept out by the points.
* `RibbonGraphB.MovingPoints.figure`: its figure, described without the diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u}

/-- A family, indexed by `ι`, of framed, coloured, directed points moving in the open square:
positions and framing vectors depend smoothly on the time, framing vectors never vanish, two
points never meet, and all points rest near the times `0` and `1` and outside `[0, 1]`. -/
structure MovingPoints (ι : Type w) (C : Type u) where
  /-- The position of a point at a time. -/
  pos : ι → ℝ → ℝ × ℝ
  /-- The framing vector of a point at a time. -/
  frame : ι → ℝ → ℝ × ℝ
  /-- The colour of a point. -/
  colour : ι → C
  /-- The direction of a point. -/
  dir : ι → Bool
  pos_contDiff : ∀ i, ContDiff ℝ ∞ (pos i)
  frame_contDiff : ∀ i, ContDiff ℝ ∞ (frame i)
  pos_mem : ∀ i t, pos i t ∈ openSquare
  frame_ne_zero : ∀ i t, frame i t ≠ 0
  pos_injective : ∀ i j t, pos i t = pos j t → i = j
  const_near : ∃ δ > 0, ∀ i t, (t ≤ δ → pos i t = pos i 0 ∧ frame i t = frame i 0) ∧
    (1 - δ ≤ t → pos i t = pos i 1 ∧ frame i t = frame i 1)

namespace MovingPoints

variable {ι : Type w}

/-- The object formed by the points of a family of moving points at the time `t`. -/
def boundary [Finite ι] (W : MovingPoints ι C) (t : ℝ) : Boundary C where
  pts := range fun i => (W.pos i t, W.frame i t, W.colour i, W.dir i)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    exact W.pos_mem i t
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    exact W.frame_ne_zero i t
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [W.pos_injective i j t h]

/-- The world line of a moving point: at the height `s` it is at its position at the
time `s`. -/
def curve (W : MovingPoints ι C) (i : ι) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((W.pos i s).1, (W.pos i s).2, s)

/-- The velocity of the world line of a moving point. -/
def velocity (W : MovingPoints ι C) (i : ι) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((deriv (W.pos i) s).1, (deriv (W.pos i) s).2, 1)

/-- The framing vector of a moving point, as a horizontal vector of space. -/
def normal (W : MovingPoints ι C) (i : ι) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((W.frame i s).1, (W.frame i s).2, 0)

/-- The figure swept out by a family of moving points: the world lines of the points for
heights in `[0, 1]`, directed upwards for the direction `+` and downwards for the direction
`-`, framed by the framing vectors of the points, with no coupons. -/
def figure [Category.{v} C] (W : MovingPoints ι C) : Figure C :=
  ({z | ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > 0, ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (W.curve i s, (a * outward (W.dir i)) • W.velocity i s,
      b • W.normal i s + c • W.velocity i s, W.colour i)}, ∅)

/-- The world line of a moving point is smooth. -/
theorem contDiff_curve (W : MovingPoints ι C) (i : ι) : ContDiff ℝ ∞ (W.curve i) :=
  (W.pos_contDiff i).fst.prodMk ((W.pos_contDiff i).snd.prodMk contDiff_id)

/-- The framing of the world line of a moving point is smooth. -/
theorem contDiff_normal (W : MovingPoints ι C) (i : ι) : ContDiff ℝ ∞ (W.normal i) :=
  (W.frame_contDiff i).fst.prodMk ((W.frame_contDiff i).snd.prodMk contDiff_const)

/-- The derivative of the world line of a moving point is its velocity. -/
theorem deriv_curve (W : MovingPoints ι C) (i : ι) (s : ℝ) :
    deriv (W.curve i) s = W.velocity i s := by
  have hd : HasDerivAt (W.pos i) (deriv (W.pos i) s) s :=
    ((W.pos_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s => (W.pos i s).1) (deriv (W.pos i) s).1 s := hd.fst
  have h2 : HasDerivAt (fun s => (W.pos i s).2) (deriv (W.pos i) s).2 s := hd.snd
  exact (h1.prodMk (h2.prodMk (hasDerivAt_id s))).deriv

/-- A family of moving points indexed anew along a bijection of index types. -/
def reindex {κ : Type*} (W : MovingPoints ι C) (e : κ ≃ ι) : MovingPoints κ C where
  pos i := W.pos (e i)
  frame i := W.frame (e i)
  colour i := W.colour (e i)
  dir i := W.dir (e i)
  pos_contDiff i := W.pos_contDiff (e i)
  frame_contDiff i := W.frame_contDiff (e i)
  pos_mem i := W.pos_mem (e i)
  frame_ne_zero i := W.frame_ne_zero (e i)
  pos_injective i j t h := e.injective (W.pos_injective (e i) (e j) t h)
  const_near := by
    obtain ⟨δ, hδ, h⟩ := W.const_near
    exact ⟨δ, hδ, fun i t => h (e i) t⟩

/-- Indexing a family of moving points anew does not change the object that its points form at
a given time. -/
theorem boundary_reindex {κ : Type*} [Finite ι] [Finite κ] (W : MovingPoints ι C) (e : κ ≃ ι)
    (t : ℝ) : ((W.reindex e).boundary t).pts = (W.boundary t).pts := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e.symm i, by simp [reindex]⟩

/-- Indexing a family of moving points anew does not change the figure that it sweeps out. -/
theorem figure_reindex [Category.{v} C] {κ : Type*} (W : MovingPoints ι C) (e : κ ≃ ι) :
    (W.reindex e).figure = W.figure := by
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨e i, s, hs, a, ha, b, hb, c, rfl⟩
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨e.symm i, s, hs, a, ha, b, hb, c, ?_⟩
    simp [reindex, curve, velocity, normal]

end MovingPoints

/-- The object with a single point: the point at the position `p`, framed by the first
coordinate direction, coloured by `X` and directed by `d`. -/
def Boundary.point (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C) (d : Bool) : Boundary C where
  pts := {(p, (1, 0), X, d)}
  finite := Set.finite_singleton _
  mem_openSquare := by
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    rw [ha]
    exact hp
  framing_ne_zero := by
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    rw [ha]
    simp
  position_injective := by
    intro a ha b hb _
    rw [Set.mem_singleton_iff] at ha hb
    rw [ha, hb]

/-- Two objects with the same points are equal. -/
theorem Boundary.eq_of_pts_eq {A B : Boundary C} (h : A.pts = B.pts) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- The ribbon graph of `n` ribbons with given directions, with no coupon and no annulus. -/
def strands (n : ℕ) (dir : Fin n → Bool) : RibbonGraphB where
  ribbons := n
  coupons := 0
  dir := dir
  annular := fun _ => false
  legs := fun c _ => c.elim0
  legs_nodup := fun c => c.elim0
  legs_disjoint := fun c => c.elim0
  annular_not_leg := fun _ _ c => c.elim0

/-- Every base of a ribbon graph without coupons and annuli is free. -/
theorem strands_isFree (n : ℕ) (dir : Fin n → Bool) (b : Fin n × Bool) :
    (strands n dir).IsFree b :=
  ⟨rfl, fun c => c.elim0⟩

namespace MovingPoints

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The diagram swept out by a family of `n` moving points: its ribbons are the world lines of
the points, from the object formed by the points at the time `0` to the object formed by them
at the time `1`, and it has no coupons. -/
def diagram {n : ℕ} (W : MovingPoints (Fin n) C) : Diagram (W.boundary 0) (W.boundary 1) where
  graph := strands n W.dir
  colouring := { ribbon := W.colour, coupon := fun c => c.elim0 }
  strand := W.curve
  framing := W.normal
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top
    · obtain ⟨i, rfl⟩ := ha
      exact ⟨(i, false), strands_isFree _ _ _, by simp [curve, level]⟩
    · obtain ⟨i, rfl⟩ := ha
      exact ⟨(i, true), strands_isFree _ _ _, by simp [curve, level]⟩
  plaque_upward := fun c => c.elim0
  strand_contDiff := W.contDiff_curve
  framing_contDiff := W.contDiff_normal
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro (r : Fin n) s _
    rw [LinearIndependent.pair_iff]
    intro a b h
    rw [W.deriv_curve] at h
    have h3 : a = 0 := by
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      simpa [velocity, normal] using this
    subst h3
    refine ⟨rfl, ?_⟩
    by_contra hb
    apply W.frame_ne_zero r s
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    simp only [zero_smul, zero_add, normal, Prod.smul_mk, smul_eq_mul, Prod.fst_zero,
      Prod.snd_zero, mul_eq_zero, hb, false_or] at h1 h2
    exact Prod.ext h1 h2
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun r h => by cases h
  strand_injective := by
    intro r r' s s' _ _ h
    have h3 : s = s' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    subst h3
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    exact ⟨W.pos_injective r r' s (Prod.ext h1 h2), Or.inl rfl⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro r s hs hfree
    have h0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    exact ⟨W.pos_mem r s, lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    obtain ⟨δ, hδ, hc⟩ := W.const_near
    cases e
    · refine ⟨false, _, ⟨r, rfl⟩, rfl, by simp [RibbonGraphB.upward, strands], ?_, ?_, ?_⟩
      · simp [curve, level]
      · simp [normal, level]
      · have : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), s < δ :=
          nhdsWithin_le_nhds (Iio_mem_nhds hδ)
        simp only [level, Bool.false_eq_true, if_false]
        filter_upwards [this] with s hs
        have := (hc r s).1 (le_of_lt hs)
        simp [curve, normal, this.1, this.2]
    · refine ⟨true, _, ⟨r, rfl⟩, rfl, by simp [RibbonGraphB.upward, strands], ?_, ?_, ?_⟩
      · simp [curve, level]
      · simp [normal, level]
      · have : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (1 : ℝ), 1 - δ < s :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
        simp only [level, if_true]
        filter_upwards [this] with s hs
        have := (hc r s).2 (le_of_lt hs)
        simp [curve, normal, this.1, this.2]

/-- The figure of the diagram swept out by a family of moving points is the figure swept out
by the points. -/
theorem figure_diagram {n : ℕ} (W : MovingPoints (Fin n) C) : W.diagram.figure = W.figure := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨(r : Fin n), s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      show (W.curve r s, (a * outward (W.dir r)) • deriv (W.curve r) s,
        b • W.normal r s + c • deriv (W.curve r) s, W.colour r) = _
      rw [W.deriv_curve]
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      show _ = (W.curve r s, (a * outward (W.dir r)) • deriv (W.curve r) s,
        b • W.normal r s + c • deriv (W.curve r) s, W.colour r)
      rw [W.deriv_curve]
  · ext z
    simp only [Diagram.figure, Diagram.couponFigure, figure, mem_range, mem_empty_iff_false,
      iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

/-- A finite family of moving points sweeps out the figure of a diagram, between any two
objects whose points are the points of the family at the times `0` and `1`. -/
theorem exists_diagram {ι : Type w} [Finite ι] (W : MovingPoints ι C) (X Y : Boundary C)
    (hX : X.pts = (W.boundary 0).pts) (hY : Y.pts = (W.boundary 1).pts) :
    ∃ E : Diagram X Y, E.figure = W.figure := by
  have e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  obtain rfl : X = (W.reindex e).boundary 0 :=
    Boundary.eq_of_pts_eq (hX.trans (W.boundary_reindex e 0).symm)
  obtain rfl : Y = (W.reindex e).boundary 1 :=
    Boundary.eq_of_pts_eq (hY.trans (W.boundary_reindex e 1).symm)
  exact ⟨(W.reindex e).diagram, ((W.reindex e).figure_diagram).trans (W.figure_reindex e)⟩

end MovingPoints

end RibbonGraphB

end
