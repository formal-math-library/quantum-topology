import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Codes drawn in the plane are planar

A plane realisation draws the crossings as points and the edges as smooth arcs that meet at their
ends only, the four arcs at a crossing leaving it anticlockwise in the order of the slots. Such
a code is planar: the winding number of a circulation is constant on each side of an arc, jumps
across it by the flow, and agrees on the two arcs that bound a corner, so it is a potential.
No Jordan curve theorem is used.
-/

noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace Canon

/-- The determinant of two vectors of the plane, written in `ℂ`. -/
def complexDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

namespace UnorientedDiagram

/-- A drawing of a code in the plane: an arc for each slot, running to the other end of its
edge. -/
structure PlaneRealisation (D : UnorientedDiagram) where
  /-- The crossings. -/
  point : Fin D.numCrossings → ℂ
  /-- The arc that leaves by a slot, on `[0, 1]`. -/
  arc : Fin D.numCrossings × Fin 4 → ℝ → ℂ
  contDiff : ∀ x, ContDiff ℝ 1 (arc x)
  deriv_ne_zero : ∀ x t, deriv (arc x) t ≠ 0
  arc_zero : ∀ x, arc x 0 = point x.1
  arc_edge : ∀ x t, arc (D.edge x) t = arc x (1 - t)
  det_pos : ∀ c s, 0 < complexDet (deriv (arc (c, s)) 0) (deriv (arc (c, s + 1)) 0)
  opposite : ∀ c s, ∃ r : ℝ, 0 < r ∧
    deriv (arc (c, s + 2)) 0 = -(r • deriv (arc (c, s)) 0)
  point_injective : Function.Injective point
  meet : ∀ x y t u, t ∈ Ioo (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 → arc x t = arc y u →
    y = x ∧ u = t ∨ y = D.edge x ∧ u = 1 - t

namespace PlaneRealisation

variable {D : UnorientedDiagram} (R : D.PlaneRealisation)

/-- The subset of the plane covered by the arcs. -/
def support : Set ℂ := ⋃ x, R.arc x '' Icc 0 1

lemma arc_one (x : Fin D.numCrossings × Fin 4) : R.arc x 1 = R.point (D.edge x).1 := by
  rw [← R.arc_zero (D.edge x), R.arc_edge, sub_zero]

lemma hasDerivAt_arc (x : Fin D.numCrossings × Fin 4) (t : ℝ) :
    HasDerivAt (R.arc x) (deriv (R.arc x) t) t :=
  ((R.contDiff x).differentiable (by simp) t).hasDerivAt

lemma continuous_deriv_arc (x : Fin D.numCrossings × Fin 4) : Continuous (deriv (R.arc x)) :=
  (R.contDiff x).continuous_deriv (by simp)

lemma mem_support {x : Fin D.numCrossings × Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    R.arc x t ∈ R.support :=
  mem_iUnion.2 ⟨x, t, ht, rfl⟩

lemma isClosed_support : IsClosed R.support :=
  isClosed_iUnion_of_finite fun x =>
    (isCompact_Icc.image (R.contDiff x).continuous).isClosed

/-- Near a point the support consists of the pieces of arcs near its preimages. -/
lemma eventually_mem_of_preimage (P : ℂ) (N : Fin D.numCrossings × Fin 4 → Set ℝ)
    (hN : ∀ x, IsOpen (N x))
    (hP : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, R.arc x u = P → u ∈ N x) :
    ∃ V ∈ 𝓝 P, ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, R.arc x u ∈ V → u ∈ N x := by
  have hx : ∀ x, (R.arc x '' (Icc 0 1 \ N x))ᶜ ∈ 𝓝 P := fun x =>
    ((isCompact_Icc.diff (hN x)).image (R.contDiff x).continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨u, hu, hP'⟩ => hu.2 (hP x u hu.1 hP')
  refine ⟨⋂ x, (R.arc x '' (Icc 0 1 \ N x))ᶜ, iInter_mem.2 hx, fun x u hu hV => ?_⟩
  by_contra hn
  exact mem_iInter.1 hV x ⟨u, ⟨hu, hn⟩, rfl⟩

/-! ### The winding number -/

variable (z : Fin D.numCrossings × Fin 4 → ℝ)

/-- The winding number about `p` of a circulation on the arcs; each edge is counted from both
ends, whence the factor one half. -/
def winding (p : ℂ) : ℝ :=
  (∑ x, (z x : ℂ) * ∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - p)).im / (4 * π)

variable {z}

lemma continuous_integrand {x : Fin D.numCrossings × Fin 4} {p : ℂ} (hp : p ∉ R.support) :
    ContinuousOn (fun t => deriv (R.arc x) t / (R.arc x t - p)) (Icc 0 1) :=
  ((R.continuous_deriv_arc x).continuousOn).div
    (((R.contDiff x).continuous.sub continuous_const).continuousOn)
    fun _ ht h => hp (sub_eq_zero.1 h ▸ R.mem_support ht)

lemma div_mem_slitPlane {v p q : ℂ} (h : v ∉ segment ℝ p q) :
    (v - q) / (v - p) ∈ slitPlane := by
  have hp : v - p ≠ 0 := fun e => h (sub_eq_zero.1 e ▸ left_mem_segment ℝ p q)
  rw [mem_slitPlane_iff]
  by_contra hcon
  simp only [not_or, not_lt, not_not] at hcon
  obtain ⟨hre, him⟩ := hcon
  set a := ((v - q) / (v - p)).re
  have he : v - q = (a : ℂ) * (v - p) := by
    rw [← (Complex.ext rfl (by simpa using him) : (v - q) / (v - p) = (a : ℂ)), div_mul_cancel₀ _ hp]
  refine h ⟨-a / (1 - a), 1 / (1 - a), div_nonneg (by linarith) (by linarith),
    div_nonneg zero_le_one (by linarith), by field_simp [show (1 - a) ≠ 0 by linarith]; ring, ?_⟩
  have h1 : (1 - (a : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]; linarith
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination -he

lemma hasDerivAt_ratio {γ : ℝ → ℂ} {γ' p q : ℂ} {t : ℝ} (hγ : HasDerivAt γ γ' t)
    (hp : γ t - p ≠ 0) :
    HasDerivAt (fun u => (γ u - q) / (γ u - p)) (γ' * (q - p) / (γ t - p) ^ 2) t := by
  refine ((hγ.sub_const q).div (hγ.sub_const p) hp).congr_deriv ?_
  ring

lemma logDeriv_ratio {a p q γ' : ℂ} (hp : a - p ≠ 0) (hq : a - q ≠ 0) :
    γ' * (q - p) / (a - p) ^ 2 / ((a - q) / (a - p)) = γ' / (a - q) - γ' / (a - p) := by
  field_simp
  ring

lemma integral_sub_of_antideriv {x : Fin D.numCrossings × Fin 4} {p q : ℂ} (hp : p ∉ R.support)
    (hq : q ∉ R.support) {g : ℝ → ℂ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (deriv (R.arc x) t / (R.arc x t - q) -
      deriv (R.arc x) t / (R.arc x t - p)) t) :
    (∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - q)) -
      ∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - p) = g 1 - g 0 := by
  have hq' := (R.continuous_integrand (x := x) hq).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) zero_le_one
  have hp' := (R.continuous_integrand (x := x) hp).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) zero_le_one
  rw [← intervalIntegral.integral_sub hq' hp']
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hg t ?_) (hq'.sub hp')
  rwa [uIcc_of_le zero_le_one] at ht

lemma sum_flow_eq_zero (hz : ∀ x, z (D.edge x) = -z x) (hz' : ∀ c, ∑ s, z (c, s) = 0)
    (F : Fin D.numCrossings → ℂ) : ∑ x, (z x : ℂ) * (F (D.edge x).1 - F x.1) = 0 := by
  have h0 : ∑ x : Fin D.numCrossings × Fin 4, (z x : ℂ) * F x.1 = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hz' c, Complex.ofReal_zero, zero_mul]
  have h1 : ∑ x : Fin D.numCrossings × Fin 4, (z x : ℂ) * F (D.edge x).1 = 0 := by
    rw [← Equiv.sum_comp D.edge]
    simp [D.edge_edge, hz, h0]
  simp [mul_sub, h0, h1]

/-- The winding number is the same at the ends of a segment that misses the arcs. -/
lemma winding_eq_of_segment (hz : ∀ x, z (D.edge x) = -z x) (hz' : ∀ c, ∑ s, z (c, s) = 0)
    {p q : ℂ} (h : ∀ v ∈ segment ℝ p q, v ∉ R.support) : R.winding z q = R.winding z p := by
  have hp := h p (left_mem_segment ℝ p q)
  have hq := h q (right_mem_segment ℝ p q)
  let Λ : ℂ → ℂ := fun v => Complex.log ((v - q) / (v - p))
  have key : ∀ x, (∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - q)) -
      (∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - p)) =
      Λ (R.point (D.edge x).1) - Λ (R.point x.1) := by
    intro x
    rw [← R.arc_one, ← R.arc_zero]
    refine R.integral_sub_of_antideriv hp hq (g := fun t => Λ (R.arc x t)) fun t ht => ?_
    have hmem := R.mem_support (x := x) ht
    have hp' : R.arc x t - p ≠ 0 := fun e => hp (sub_eq_zero.1 e ▸ hmem)
    have hq' : R.arc x t - q ≠ 0 := fun e => hq (sub_eq_zero.1 e ▸ hmem)
    rw [← logDeriv_ratio hp' hq']
    exact (hasDerivAt_ratio (R.hasDerivAt_arc x t) hp').clog_real
      (div_mem_slitPlane fun hv => h _ hv hmem)
  have hsum : (∑ x, (z x : ℂ) * ∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - q)) -
      (∑ x, (z x : ℂ) * ∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - p)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub, key]
    exact sum_flow_eq_zero hz hz' fun c => Λ (R.point c)
  rw [winding, winding, sub_eq_zero.1 hsum]

/-- An antiderivative on an arc that crosses a segment once, from its right to its left, gains
`2πi` over the principal one. -/
lemma exists_antideriv_jump {x : Fin D.numCrossings × Fin 4} {p q : ℂ} (hp : p ∉ R.support)
    (hq : q ∉ R.support) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hmem : R.arc x t₀ ∈ segment ℝ p q)
    (hone : ∀ t ∈ Icc (0 : ℝ) 1, R.arc x t ∈ segment ℝ p q → t = t₀)
    (hdet : 0 < complexDet (deriv (R.arc x) t₀) (q - p)) :
    (∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - q)) -
      (∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - p)) =
      Complex.log ((R.arc x 1 - q) / (R.arc x 1 - p)) -
        Complex.log ((R.arc x 0 - q) / (R.arc x 0 - p)) + 2 * π * I := by
  set r : ℝ → ℂ := fun t => (R.arc x t - q) / (R.arc x t - p)
  have hp' : ∀ t ∈ Icc (0 : ℝ) 1, R.arc x t - p ≠ 0 := fun t ht e =>
    hp (sub_eq_zero.1 e ▸ R.mem_support ht)
  have hq' : ∀ t ∈ Icc (0 : ℝ) 1, R.arc x t - q ≠ 0 := fun t ht e =>
    hq (sub_eq_zero.1 e ▸ R.mem_support ht)
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₀
  obtain ⟨a, b, ha, hb, hab, hv⟩ := hmem
  simp only [Complex.real_smul] at hv
  have habC : (a : ℂ) + b = 1 := by rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
  have hvp : R.arc x t₀ - p = b * (q - p) := by linear_combination -hv + p * habC
  have hvq : R.arc x t₀ - q = -(a * (q - p)) := by linear_combination -hv + q * habC
  have hb0 : 0 < b := lt_of_le_of_ne hb fun e => hp' t₀ ht₀' (by rw [hvp, ← e]; simp)
  have ha0 : 0 < a := lt_of_le_of_ne ha fun e => hq' t₀ ht₀' (by rw [hvq, ← e]; simp)
  have hpq : q - p ≠ 0 := fun e => hp' t₀ ht₀' (by rw [hvp, e]; simp)
  have hr₀ : r t₀ = ((-(a / b) : ℝ) : ℂ) := by
    simp only [r, hvp, hvq]
    push_cast
    have : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
    field_simp
  have hr : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt r (deriv (R.arc x) t * (q - p) / (R.arc x t - p) ^ 2) t :=
    fun t ht => hasDerivAt_ratio (R.hasDerivAt_arc x t) (hp' t ht)
  -- the ratio crosses the negative axis downwards
  have hneg : (deriv (R.arc x) t₀ * (q - p) / (R.arc x t₀ - p) ^ 2).im < 0 := by
    rw [hvp, show deriv (R.arc x) t₀ * (q - p) / ((b : ℂ) * (q - p)) ^ 2 =
      ((1 / b ^ 2 : ℝ) : ℂ) * (deriv (R.arc x) t₀ / (q - p)) by
        have : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
        push_cast; field_simp, Complex.im_ofReal_mul]
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    rw [Complex.div_im, ← sub_div]
    refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.2 hpq)
    simp only [complexDet] at hdet
    nlinarith
  have him : HasDerivAt (fun t => (r t).im)
      (deriv (R.arc x) t₀ * (q - p) / (R.arc x t₀ - p) ^ 2).im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hr t₀ ht₀')
  have hsign : ∀ᶠ t in 𝓝[≠] t₀, slope (fun t => (r t).im) t₀ t < 0 :=
    him.tendsto_slope.eventually_lt_const hneg
  have hre : ∀ᶠ t in 𝓝 t₀, (r t).re < 0 :=
    (Complex.continuous_re.continuousAt.comp (hr t₀ ht₀').continuousAt).eventually_lt_const
      (by show (r t₀).re < 0; rw [hr₀, Complex.ofReal_re]; exact neg_lt_zero.2 (div_pos ha0 hb0))
  let g : ℝ → ℂ := fun t => if t < t₀ then Complex.log (r t) else
    if t = t₀ then Complex.log (-r t) + π * I else Complex.log (r t) + 2 * π * I
  have hnear : g =ᶠ[𝓝 t₀] fun t => Complex.log (-r t) + π * I := by
    filter_upwards [eventually_nhdsWithin_iff.1 hsign] with t hs
    rcases lt_trichotomy t t₀ with h | h | h
    · have hpos : 0 < (r t).im := by
        have := hs h.ne
        rw [slope_def_field, hr₀, Complex.ofReal_im, sub_zero,
          div_neg_iff] at this
        rcases this with h' | h'
        · exact h'.1
        · linarith [h'.2]
      simp only [g, if_pos h, Complex.log, norm_neg,
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos hpos]
      push_cast
      ring
    · simp [g, h]
    · have hlt : (r t).im < 0 := by
        have := hs h.ne'
        rw [slope_def_field, hr₀, Complex.ofReal_im, sub_zero,
          div_neg_iff] at this
        rcases this with h' | h'
        · linarith [h'.2]
        · exact h'.1
      simp only [g, if_neg h.not_gt, if_neg h.ne', Complex.log, norm_neg,
        Complex.arg_neg_eq_arg_add_pi_of_im_neg hlt]
      push_cast
      ring
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g
      (deriv (R.arc x) t / (R.arc x t - q) - deriv (R.arc x) t / (R.arc x t - p)) t := by
    intro t ht
    rw [← logDeriv_ratio (hp' t ht) (hq' t ht)]
    rcases lt_trichotomy t t₀ with h | h | h
    · refine ((hr t ht).clog_real (div_mem_slitPlane fun hv =>
        h.ne (hone t ht hv))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds h] with u hu
      simp [g, hu]
    · subst h
      have hslit : -r t ∈ slitPlane := by
        refine Or.inl ?_
        rw [hr₀, Complex.neg_re, Complex.ofReal_re, neg_neg]
        exact div_pos ha0 hb0
      have := ((hr t ht).neg.clog_real hslit).add_const ((π : ℂ) * I)
      rw [Pi.neg_apply, neg_div_neg_eq] at this
      exact this.congr_of_eventuallyEq hnear
    · refine (((hr t ht).clog_real (div_mem_slitPlane fun hv =>
        h.ne' (hone t ht hv))).add_const (2 * π * I : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds h] with u hu
      simp [g, hu.not_gt, hu.ne']
  rw [R.integral_sub_of_antideriv hp hq hg]
  simp only [g, r, if_pos ht₀.1, if_neg ht₀.2.not_gt, if_neg ht₀.2.ne']
  ring

lemma deriv_arc_edge (x : Fin D.numCrossings × Fin 4) (t : ℝ) :
    deriv (R.arc (D.edge x)) t = -deriv (R.arc x) (1 - t) := by
  rw [show R.arc (D.edge x) = fun t => R.arc x (1 - t) from funext (R.arc_edge x),
    deriv_comp_const_sub]

/-- Crossing one arc once from its right to its left adds its flow to the winding number. -/
lemma winding_sub_eq (hz : ∀ x, z (D.edge x) = -z x) (hz' : ∀ c, ∑ s, z (c, s) = 0)
    {x₀ : Fin D.numCrossings × Fin 4} {p q : ℂ} (hp : p ∉ R.support) (hq : q ∉ R.support)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hmem : R.arc x₀ t₀ ∈ segment ℝ p q)
    (hone : ∀ v ∈ segment ℝ p q, v ∈ R.support → v = R.arc x₀ t₀)
    (hdet : 0 < complexDet (deriv (R.arc x₀) t₀) (q - p)) :
    R.winding z q - R.winding z p = z x₀ := by
  classical
  set x₁ := D.edge x₀
  have hne : x₁ ≠ x₀ := D.edge_ne x₀
  let Λ : ℂ → ℂ := fun v => Complex.log ((v - q) / (v - p))
  let d : Fin D.numCrossings × Fin 4 → ℂ := fun x =>
    (if x = x₀ then 2 * π * I else 0) + if x = x₁ then -(2 * π * I) else 0
  have key : ∀ x, (∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - q)) -
      (∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - p)) =
      Λ (R.point (D.edge x).1) - Λ (R.point x.1) + d x := by
    intro x
    rw [← R.arc_one, ← R.arc_zero]
    have honly : ∀ t ∈ Icc (0 : ℝ) 1, R.arc x t ∈ segment ℝ p q →
        x = x₀ ∧ t = t₀ ∨ x = x₁ ∧ t = 1 - t₀ := fun t ht hv =>
      R.meet x₀ x t₀ t ht₀ ht (hone _ hv (R.mem_support ht)).symm
    by_cases h₀ : x = x₀
    · subst h₀
      rw [R.exists_antideriv_jump hp hq ht₀ hmem (fun t ht hv => ((honly t ht hv).resolve_right
        fun h => hne h.1.symm).2) hdet]
      simp [Λ, d, hne.symm]
    by_cases h₁ : x = x₁
    · subst h₁
      have hmem' : R.arc x₁ (1 - t₀) ∈ segment ℝ q p := by
        rw [segment_symm]
        simpa [x₁, R.arc_edge] using hmem
      have hone' : ∀ t ∈ Icc (0 : ℝ) 1, R.arc x₁ t ∈ segment ℝ q p → t = 1 - t₀ := fun t ht hv => by
        rw [segment_symm] at hv
        exact ((honly t ht hv).resolve_left fun h => hne h.1).2
      have hdet' : 0 < complexDet (deriv (R.arc x₁) (1 - t₀)) (p - q) := by
        rw [R.deriv_arc_edge, sub_sub_cancel]
        simp only [complexDet, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im] at hdet ⊢
        linarith
      have h := R.exists_antideriv_jump hq hp ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩ hmem'
        hone' hdet'
      have hswap : ∀ v ∈ R.support, v ∉ segment ℝ q p →
          Complex.log ((v - p) / (v - q)) = -Complex.log ((v - q) / (v - p)) := fun v hv hs => by
        rw [← inv_div, Complex.log_inv _ ?_]
        refine Complex.slitPlane_arg_ne_pi (div_mem_slitPlane ?_)
        rwa [segment_symm] at hs
      rw [hswap _ (R.mem_support (by norm_num)) (fun hv => by
          linarith [hone' 1 (by norm_num) hv, ht₀.1]),
        hswap _ (R.mem_support (by norm_num)) (fun hv => by
          linarith [hone' 0 (by norm_num) hv, ht₀.2])] at h
      simp only [Λ, d, if_neg hne, if_true, zero_add]
      linear_combination -h
    · rw [show d x = 0 by simp [d, h₀, h₁], add_zero]
      refine R.integral_sub_of_antideriv hp hq (g := fun t => Λ (R.arc x t)) fun t ht => ?_
      have hs := R.mem_support (x := x) ht
      have hp' : R.arc x t - p ≠ 0 := fun e => hp (sub_eq_zero.1 e ▸ hs)
      have hq' : R.arc x t - q ≠ 0 := fun e => hq (sub_eq_zero.1 e ▸ hs)
      rw [← logDeriv_ratio hp' hq']
      refine (hasDerivAt_ratio (R.hasDerivAt_arc x t) hp').clog_real (div_mem_slitPlane fun hv => ?_)
      rcases honly t ht hv with h | h
      exacts [h₀ h.1, h₁ h.1]
  have hsum : (∑ x, (z x : ℂ) * ∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - q)) -
      (∑ x, (z x : ℂ) * ∫ t in (0 : ℝ)..1, deriv (R.arc x) t / (R.arc x t - p)) =
      (z x₀ : ℂ) * (4 * π * I) := by
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub, key, mul_add, Finset.sum_add_distrib]
    rw [sum_flow_eq_zero hz hz' fun c => Λ (R.point c), zero_add]
    simp only [d, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, x₁, hz x₀]
    push_cast
    ring
  have h := congrArg Complex.im hsum
  rw [Complex.sub_im, show ((z x₀ : ℂ) * (4 * π * I)).im = z x₀ * (4 * π) by simp] at h
  rw [winding, winding, ← sub_div, h]
  field_simp

/-! ### Sides of an arc and corners -/

lemma exists_slope_det {γ : ℝ → ℂ} (hγ : Differentiable ℝ γ) (m : ℂ) (t u : ℝ) :
    ∃ ξ ∈ uIcc t u, complexDet (γ u - γ t) m = complexDet (deriv γ ξ) m * (u - t) := by
  have hd : ∀ v, HasDerivAt (fun v => complexDet (γ v) m) (complexDet (deriv γ v) m) v := fun v =>
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt v (hγ v).hasDerivAt).mul_const m.im).sub
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt v (hγ v).hasDerivAt).mul_const m.re)
  have hlin : complexDet (γ u - γ t) m = complexDet (γ u) m - complexDet (γ t) m := by
    simp [complexDet]; ring
  rw [hlin]
  rcases lt_trichotomy t u with h | rfl | h
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope _ _ h
      (HasDerivAt.continuousOn fun v _ => hd v) fun v _ => hd v
    exact ⟨ξ, Icc_subset_uIcc (Ioo_subset_Icc_self hξ), by rw [he, div_mul_cancel₀]; linarith⟩
  · exact ⟨t, left_mem_uIcc, by simp⟩
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope _ _ h
      (HasDerivAt.continuousOn fun v _ => hd v) fun v _ => hd v
    refine ⟨ξ, Icc_subset_uIcc' (Ioo_subset_Icc_self hξ), ?_⟩
    rw [he]
    field_simp [show t - u ≠ 0 by linarith]
    ring

/-- Points just off an interior point of an arc, on either side, miss the arcs. -/
lemma exists_off_arc {x : Fin D.numCrossings × Fin 4} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    {m₀ : ℂ} (hm₀ : complexDet (deriv (R.arc x) t₀) m₀ ≠ 0) :
    ∃ η > 0, ∀ t ∈ Metric.ball t₀ η, ∀ m ∈ Metric.ball m₀ η, ∀ s : ℝ, s ≠ 0 → |s| < η →
      R.arc x t + s • m ∉ R.support := by
  have hF : Continuous fun w : ℝ × ℂ => complexDet (deriv (R.arc x) w.1) w.2 :=
    ((Complex.continuous_re.comp ((R.continuous_deriv_arc x).comp continuous_fst)).mul
      (Complex.continuous_im.comp continuous_snd)).sub
      ((Complex.continuous_im.comp ((R.continuous_deriv_arc x).comp continuous_fst)).mul
        (Complex.continuous_re.comp continuous_snd))
  obtain ⟨ε, hε, hne⟩ := Metric.eventually_nhds_iff_ball.1
    ((hF.continuousAt (x := (t₀, m₀))).eventually_ne hm₀)
  obtain ⟨V, hV, hnear⟩ := R.eventually_mem_of_preimage (R.arc x t₀)
    (fun y => if y = x then Metric.ball t₀ ε else
      if y = D.edge x then Metric.ball (1 - t₀) ε else ∅)
    (fun y => by split_ifs <;> first | exact Metric.isOpen_ball | exact isOpen_empty)
    fun y u hu hy => by
      rcases R.meet x y t₀ u ht₀ hu hy.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Metric.mem_ball_self hε]
      · simp [D.edge_ne x, Metric.mem_ball_self hε]
  have hG : Continuous fun w : ℝ × ℂ × ℝ => R.arc x w.1 + w.2.2 • w.2.1 :=
    ((R.contDiff x).continuous.comp continuous_fst).add
      (continuous_snd.snd.smul continuous_snd.fst)
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 ((hG.continuousAt (x := (t₀, m₀, (0 : ℝ))))
    (by simpa using hV))
  refine ⟨min η ε, lt_min hη hε, fun t ht m hm s hs hs' hmem => ?_⟩
  have hin : R.arc x t + s • m ∈ V := by
    refine hsub (?_ : (t, m, s) ∈ Metric.ball (t₀, m₀, (0 : ℝ)) η)
    rw [← ball_prod_same, ← ball_prod_same]
    exact ⟨Metric.ball_subset_ball (min_le_left η ε) ht, Metric.ball_subset_ball (min_le_left η ε) hm, by simpa using hs'.trans_le (min_le_left η ε)⟩
  obtain ⟨y, u, hu, hy⟩ := mem_iUnion.1 hmem
  have huN := hnear y u hu (hy ▸ hin)
  -- in both cases a nearby point of the arc `x` is hit
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ Metric.ball t₀ ε, R.arc x v = R.arc x t + s • m := by
    by_cases h : y = x
    · subst h
      exact ⟨u, by simpa using huN, hy⟩
    · by_cases h' : y = D.edge x
      · subst h'
        refine ⟨1 - u, ?_, by rw [← R.arc_edge, hy]⟩
        simp only [if_neg (D.edge_ne x), if_true, Metric.mem_ball, Real.dist_eq] at huN ⊢
        rwa [show 1 - u - t₀ = -(u - (1 - t₀)) by ring, abs_neg]
      · simp [h, h'] at huN
  obtain ⟨ξ, hξ, he⟩ := exists_slope_det ((R.contDiff x).differentiable (by simp)) m t v
  have h0 : complexDet (deriv (R.arc x) ξ) m ≠ 0 := by
    refine hne (ξ, m) ?_
    rw [← ball_prod_same]
    exact ⟨(convex_ball t₀ ε).ordConnected.uIcc_subset
      (Metric.ball_subset_ball (min_le_right η ε) ht) hv hξ,
      Metric.ball_subset_ball (min_le_right η ε) hm⟩
  have hz0 : complexDet (R.arc x v - R.arc x t) m = 0 := by
    rw [hv', add_sub_cancel_left]
    simp [complexDet]; ring
  rw [hz0, eq_comm, mul_eq_zero, or_iff_right h0, sub_eq_zero] at he
  subst he
  have hsm : s • m = 0 := by simpa using hv'.symm
  have hm0 : m = 0 := (smul_eq_zero.1 hsm).resolve_left hs
  exact h0 (by simp [hm0, complexDet])

/-- The winding number is constant on a preconnected family of points off the arcs. -/
lemma winding_eq_of_isPreconnected (hz : ∀ x, z (D.edge x) = -z x)
    (hz' : ∀ c, ∑ s, z (c, s) = 0) {A : Type*} [TopologicalSpace A] {S : Set A}
    (hS : IsPreconnected S) {F : A → ℂ} (hF : ContinuousOn F S)
    (hFS : ∀ a ∈ S, F a ∉ R.support) {a b : A} (ha : a ∈ S) (hb : b ∈ S) :
    R.winding z (F a) = R.winding z (F b) := by
  have hloc : IsLocallyConstant fun p : ↥(R.supportᶜ : Set ℂ) => R.winding z p := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 R.isClosed_support.isOpen_compl p p.2
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (p : ℂ) hr)] with q hq
    exact (R.winding_eq_of_segment hz hz' fun v hv =>
      hsub ((convex_ball (p : ℂ) r).segment_subset (Metric.mem_ball_self hr) hq hv))
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  let F' : S → ↥(R.supportᶜ : Set ℂ) := fun a => ⟨F a, hFS a a.2⟩
  have hF' : Continuous F' := hF.domRestrict.subtype_mk _
  exact (hloc.comp_continuous hF').apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

/-- `a` is the winding number just off the point `t` of the arc `x`, in direction `m`. -/
def HasSideValue (z : Fin D.numCrossings × Fin 4 → ℝ) (x : Fin D.numCrossings × Fin 4)
    (t : ℝ) (m : ℂ) (a : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[>] (0 : ℝ), R.winding z (R.arc x t + s • m) = a

lemma HasSideValue.unique {x : Fin D.numCrossings × Fin 4} {t : ℝ} {m : ℂ} {a b : ℝ}
    (ha : R.HasSideValue z x t m a) (hb : R.HasSideValue z x t m b) : a = b := by
  obtain ⟨s, hs, hs'⟩ := (ha.and hb).exists
  exact hs.symm.trans hs'

lemma eventually_hasSideValue (hz : ∀ x, z (D.edge x) = -z x) (hz' : ∀ c, ∑ s, z (c, s) = 0)
    {x : Fin D.numCrossings × Fin 4} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {m₀ : ℂ}
    (hm₀ : complexDet (deriv (R.arc x) t₀) m₀ ≠ 0) :
    ∃ a, ∀ᶠ w in 𝓝 (t₀, m₀), R.HasSideValue z x w.1 w.2 a := by
  obtain ⟨η, hη, hoff⟩ := R.exists_off_arc ht₀ hm₀
  set S : Set (ℝ × ℂ × ℝ) := Metric.ball t₀ η ×ˢ Metric.ball m₀ η ×ˢ Ioo 0 η
  have hS : IsPreconnected S :=
    ((convex_ball t₀ η).prod ((convex_ball m₀ η).prod (convex_Ioo 0 η))).isPreconnected
  refine ⟨R.winding z (R.arc x t₀ + (η / 2) • m₀), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (t₀, m₀) hη] with w hw
  rw [← ball_prod_same] at hw
  filter_upwards [Ioo_mem_nhdsGT hη] with s hs
  exact R.winding_eq_of_isPreconnected hz hz' hS
    (F := fun p => R.arc x p.1 + p.2.2 • p.2.1)
    (((R.contDiff x).continuous.comp continuous_fst).add
      (continuous_snd.snd.smul continuous_snd.fst)).continuousOn
    (fun p hp => hoff p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2.1.ne'
      (by rw [abs_of_pos hp.2.2.1]; exact hp.2.2.2))
    (a := (w.1, w.2, s)) (b := (t₀, m₀, η / 2)) ⟨hw.1, hw.2, hs⟩
    ⟨Metric.mem_ball_self hη, Metric.mem_ball_self hη, half_pos hη, half_lt_self hη⟩

/-- The winding number just left of an arc does not depend on the point or the direction. -/
lemma exists_leftValue (hz : ∀ x, z (D.edge x) = -z x) (hz' : ∀ c, ∑ s, z (c, s) = 0)
    (x : Fin D.numCrossings × Fin 4) :
    ∃ a, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m, 0 < complexDet (deriv (R.arc x) t) m →
      R.HasSideValue z x t m a := by
  classical
  -- directions on the left of the tangent, as multiples of it by points of the upper half plane
  set S : Set (ℝ × ℂ) := Ioo 0 1 ×ˢ {ζ : ℂ | 0 < ζ.im}
  have hS : IsPreconnected S :=
    ((convex_Ioo 0 1).prod (convex_halfSpace_im_gt 0)).isPreconnected
  let dir : ℝ × ℂ → ℝ × ℂ := fun w => (w.1, deriv (R.arc x) w.1 * w.2)
  have hdir : Continuous dir :=
    continuous_fst.prodMk (((R.continuous_deriv_arc x).comp continuous_fst).mul continuous_snd)
  have hdet : ∀ w ∈ S, 0 < complexDet (deriv (R.arc x) w.1) (dir w).2 := by
    rintro ⟨t, ζ⟩ ⟨-, hζ⟩
    have hn : 0 < Complex.normSq (deriv (R.arc x) t) := Complex.normSq_pos.2 (R.deriv_ne_zero x t)
    have he : complexDet (deriv (R.arc x) t) (deriv (R.arc x) t * ζ) =
        Complex.normSq (deriv (R.arc x) t) * ζ.im := by
      simp [complexDet, Complex.normSq_apply]; ring
    exact he ▸ mul_pos hn hζ
  have hval : ∀ w ∈ S, ∃ a, ∀ᶠ w' in 𝓝 (dir w), R.HasSideValue z x w'.1 w'.2 a :=
    fun w hw => R.eventually_hasSideValue hz hz' hw.1 (hdet w hw).ne'
  choose! val hval' using hval
  have hloc : IsLocallyConstant fun w : S => val w := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    have := (hdir.comp continuous_subtype_val).continuousAt.eventually (hval' w w.2)
    filter_upwards [this] with w' hw'
    exact HasSideValue.unique R (hval' w' w'.2).self_of_nhds hw'
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hhalf : ((1 / 2 : ℝ), I) ∈ S := ⟨⟨by norm_num, by norm_num⟩, by simp⟩
  refine ⟨val ((1 / 2 : ℝ), I), fun t ht m hm => ?_⟩
  have hd := R.deriv_ne_zero x t
  have hw : (t, m / deriv (R.arc x) t) ∈ S := by
    refine ⟨ht, ?_⟩
    show 0 < (m / deriv (R.arc x) t).im
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.2 hd)
    simp only [complexDet] at hm
    linarith
  have hsame : val (t, m / deriv (R.arc x) t) = val ((1 / 2 : ℝ), I) :=
    hloc.apply_eq_of_preconnectedSpace ⟨_, hw⟩ ⟨_, hhalf⟩
  have := (hval' _ hw).self_of_nhds
  rwa [hsame, show dir (t, m / deriv (R.arc x) t) = (t, m) by
    simp only [dir]; rw [mul_div_cancel₀ _ hd]] at this

lemma eventually_det_pos {x : Fin D.numCrossings × Fin 4} {f : ℂ → ℝ} (f' : ℂ →L[ℝ] ℝ)
    (hf : ⇑f' = f) (h : 0 < f (deriv (R.arc x) 0)) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < f (R.arc x u - R.point x.1) := by
  have hd : HasDerivAt (fun u => f (R.arc x u - R.point x.1)) (f (deriv (R.arc x) 0)) 0 := by
    subst hf
    exact f'.hasFDerivAt.comp_hasDerivAt 0 ((R.hasDerivAt_arc x 0).sub_const _)
  filter_upwards [(hd.tendsto_slope.eventually_const_lt h).filter_mono
    (nhdsWithin_mono 0 fun u (hu : 0 < u) => hu.ne'), self_mem_nhdsWithin] with u hu hpos
  rw [slope_def_field, R.arc_zero, sub_self, show f 0 = 0 by rw [← hf]; exact f'.map_zero,
    sub_zero, sub_zero, div_pos_iff] at hu
  rcases hu with hu | hu
  · exact hu.1
  · exact absurd hu.2 (not_lt.2 (le_of_lt hpos))

/-- Sums of small steps along two neighbouring arcs at a crossing miss the arcs. -/
lemma exists_corner (c : Fin D.numCrossings) (s : Fin 4) :
    ∃ η > 0, η ≤ 1 ∧ ∀ h ∈ Ioo 0 η, ∀ k ∈ Ioo 0 η,
      R.arc (c, s) h + R.arc (c, s + 1) k - R.point c ∉ R.support := by
  set x : Fin D.numCrossings × Fin 4 := (c, s)
  set y : Fin D.numCrossings × Fin 4 := (c, s + 1)
  set u₁ := deriv (R.arc x) 0
  set u₂ := deriv (R.arc y) 0
  have hpos : 0 < complexDet u₁ u₂ := R.det_pos c s
  -- a functional positive on both arcs of the corner and negative on the other two
  let φ : ℂ →L[ℝ] ℝ :=
    (u₂.im • Complex.reCLM - u₂.re • Complex.imCLM) +
      (u₁.re • Complex.imCLM - u₁.im • Complex.reCLM)
  have hφ : ∀ v, φ v = complexDet v u₂ + complexDet u₁ v := fun v => by
    simp [φ, complexDet]; ring
  have hφ₁ : 0 < φ u₁ := by rw [hφ]; simp only [complexDet] at hpos ⊢; linarith
  have hφ₂ : 0 < φ u₂ := by rw [hφ]; simp only [complexDet] at hpos ⊢; linarith
  have hφneg : ∀ w : Fin 4, w = s + 2 ∨ w = s + 1 + 2 →
      0 < (-φ) (deriv (R.arc (c, w)) 0) := by
    rintro w (rfl | rfl)
    · obtain ⟨r, hr, he⟩ := R.opposite c s
      rw [he, neg_apply, map_neg, map_smul, neg_neg, smul_eq_mul]
      exact mul_pos hr hφ₁
    · obtain ⟨r, hr, he⟩ := R.opposite c (s + 1)
      rw [he, neg_apply, map_neg, map_smul, neg_neg, smul_eq_mul]
      exact mul_pos hr hφ₂
  have hF : Continuous fun w : ℝ × ℝ =>
      complexDet (deriv (R.arc x) w.1) (deriv (R.arc y) w.2) :=
    ((Complex.continuous_re.comp ((R.continuous_deriv_arc x).comp continuous_fst)).mul
      (Complex.continuous_im.comp ((R.continuous_deriv_arc y).comp continuous_snd))).sub
      ((Complex.continuous_im.comp ((R.continuous_deriv_arc x).comp continuous_fst)).mul
        (Complex.continuous_re.comp ((R.continuous_deriv_arc y).comp continuous_snd)))
  obtain ⟨ε₀, hε₀, hdet⟩ := Metric.eventually_nhds_iff_ball.1
    ((hF.continuousAt (x := (0, 0))).eventually_const_lt hpos)
  obtain ⟨ε₁, hε₁, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((R.eventually_det_pos (x := x) φ rfl hφ₁).and ((R.eventually_det_pos (x := y) φ rfl hφ₂).and
      ((R.eventually_det_pos (x := (c, s + 2)) (-φ) rfl (hφneg _ (Or.inl rfl))).and
        (R.eventually_det_pos (x := (c, s + 1 + 2)) (-φ) rfl (hφneg _ (Or.inr rfl))))))
  set ε := min (min ε₀ ε₁) (1 / 2)
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨V, hV, hnear⟩ := R.eventually_mem_of_preimage (R.point c)
    (fun w => (if w.1 = c then Iio ε else ∅) ∪ if (D.edge w).1 = c then Ioi (1 - ε) else ∅)
    (fun w => by split_ifs <;> simp [IsOpen.union, isOpen_Iio, isOpen_Ioi]) fun w u hu hw => by
      rcases eq_or_lt_of_le hu.1 with rfl | h0
      · rw [R.arc_zero] at hw
        left
        rw [if_pos (R.point_injective hw)]
        exact hε
      rcases eq_or_lt_of_le hu.2 with rfl | h1
      · rw [R.arc_one] at hw
        right
        rw [if_pos (R.point_injective hw)]
        show 1 - ε < 1
        linarith
      · rcases R.meet w x u 0 ⟨h0, h1⟩ ⟨le_rfl, zero_le_one⟩ (by rw [hw, R.arc_zero]) with h | h
        · linarith [h.2]
        · linarith [h.2]
  have hG : Continuous fun w : ℝ × ℝ => R.arc x w.1 + R.arc y w.2 - R.point c :=
    (((R.contDiff x).continuous.comp continuous_fst).add
      ((R.contDiff y).continuous.comp continuous_snd)).sub continuous_const
  obtain ⟨η₀, hη₀, hsub⟩ := Metric.mem_nhds_iff.1 ((hG.continuousAt (x := ((0 : ℝ), (0 : ℝ))))
    (by simpa [R.arc_zero, x, y] using hV))
  refine ⟨min η₀ ε, lt_min hη₀ hε, (min_le_right _ _).trans
    ((min_le_right _ _).trans (by norm_num)), fun h hh k hk hmem => ?_⟩
  have hhε : h < ε := hh.2.trans_le (min_le_right _ _)
  have hkε : k < ε := hk.2.trans_le (min_le_right _ _)
  have hφh := hev ⟨hh.1, hhε.trans_le hεε₁⟩
  have hφk := hev ⟨hk.1, hkε.trans_le hεε₁⟩
  have hin : R.arc x h + R.arc y k - R.point c ∈ V := by
    refine hsub (?_ : (h, k) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) η₀)
    rw [← ball_prod_same]
    constructor <;> simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    · rw [abs_of_pos hh.1]; exact hh.2.trans_le (min_le_left _ _)
    · rw [abs_of_pos hk.1]; exact hk.2.trans_le (min_le_left _ _)
  obtain ⟨w, u, hu, hw⟩ := mem_iUnion.1 hmem
  -- the point lies on the start of an arc at `c`
  obtain ⟨w', u', hu', hw'⟩ : ∃ (w' : Fin 4) (u' : ℝ), u' ∈ Ico 0 ε ∧
      R.arc (c, w') u' = R.arc x h + R.arc y k - R.point c := by
    rcases hnear w u hu (hw ▸ hin) with hm | hm <;> split_ifs at hm with hc
    · exact ⟨w.2, u, ⟨hu.1, hm⟩, by rw [show (c, w.2) = w from Prod.ext hc.symm rfl]; exact hw⟩
    · exact absurd hm (notMem_empty u)
    · refine ⟨(D.edge w).2, 1 - u, ⟨by linarith [hu.2], by linarith [mem_Ioi.1 hm]⟩, ?_⟩
      rw [show (c, (D.edge w).2) = D.edge w from Prod.ext hc.symm rfl, R.arc_edge, sub_sub_cancel]
      exact hw
    · exact absurd hm (notMem_empty u)
  have hsum : R.arc (c, w') u' - R.point c =
      (R.arc x h - R.point c) + (R.arc y k - R.point c) := by rw [hw']; ring
  have hge : 0 < φ (R.arc (c, w') u' - R.point c) := by
    rw [hsum, map_add]
    exact add_pos hφh.1 hφk.2.1
  rcases eq_or_lt_of_le hu'.1 with rfl | hu0
  · rw [R.arc_zero, sub_self, map_zero] at hge
    exact lt_irrefl _ hge
  have hφu := hev ⟨hu0, hu'.2.trans_le hεε₁⟩
  -- moving by the same step along an arc and along its neighbour would need parallel tangents
  have hpar : ∀ (g₁ g₂ : ℝ → ℂ), Differentiable ℝ g₁ → Differentiable ℝ g₂ → ∀ a b e : ℝ,
      (∀ ξ ∈ uIcc a b, ∀ ζ ∈ uIcc 0 e, complexDet (deriv g₁ ξ) (deriv g₂ ζ) ≠ 0) →
      a ≠ b → e ≠ 0 → g₁ b - g₁ a = g₂ e - g₂ 0 → False := by
    intro g₁ g₂ hg₁ hg₂ a b e hne hab he heq
    obtain ⟨ξ, hξ, h1⟩ := exists_slope_det hg₁ (g₁ b - g₁ a) a b
    have hz0 : ∀ v, complexDet v v = 0 := fun v => by simp [complexDet]; ring
    rw [hz0, eq_comm, mul_eq_zero, or_iff_left (sub_ne_zero.2 (Ne.symm hab)), heq] at h1
    obtain ⟨ζ, hζ, h2⟩ := exists_slope_det hg₂ (deriv g₁ ξ) 0 e
    have hanti : ∀ v v', complexDet v v' = -complexDet v' v := fun v v' => by
      simp [complexDet]; ring
    rw [hanti, h1, neg_zero, eq_comm, mul_eq_zero,
      or_iff_left (sub_ne_zero.2 he), hanti, neg_eq_zero] at h2
    exact hne ξ hξ ζ hζ h2
  have hcase : w' = s ∨ w' = s + 1 ∨ w' = s + 2 ∨ w' = s + 1 + 2 := by
    clear * -
    revert w' s
    decide
  have hI : ∀ {a : ℝ}, a ∈ Ico 0 ε → a ∈ Metric.ball (0 : ℝ) ε₀ := fun {a} ha => by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha.1]
    exact ha.2.trans_le hεε₀
  have hdet' : ∀ ξ ∈ Metric.ball (0 : ℝ) ε₀, ∀ ζ ∈ Metric.ball (0 : ℝ) ε₀,
      0 < complexDet (deriv (R.arc x) ξ) (deriv (R.arc y) ζ) := fun ξ hξ ζ hζ =>
    hdet (ξ, ζ) (by rw [← ball_prod_same]; exact ⟨hξ, hζ⟩)
  rcases hcase with rfl | rfl | rfl | rfl
  · by_cases he : h = u'
    · subst he
      have h0 : R.arc y k - R.point c = 0 := by linear_combination -hsum
      have := hφk.2.1
      rw [show R.arc y k - R.point y.1 = 0 from h0, map_zero] at this
      exact lt_irrefl _ this
    · refine hpar (R.arc x) (R.arc y) ((R.contDiff x).differentiable (by simp))
        ((R.contDiff y).differentiable (by simp)) h u' k (fun ξ hξ ζ hζ => ?_) he hk.1.ne' ?_
      · exact (hdet' ξ ((convex_ball (0 : ℝ) ε₀).ordConnected.uIcc_subset (hI ⟨hh.1.le, hhε⟩)
          (hI hu') hξ) ζ ((convex_ball (0 : ℝ) ε₀).ordConnected.uIcc_subset
            (Metric.mem_ball_self hε₀) (hI ⟨hk.1.le, hkε⟩) hζ)).ne'
      · simp only [R.arc_zero]
        linear_combination hsum
  · by_cases he : k = u'
    · subst he
      have h0 : R.arc x h - R.point c = 0 := by linear_combination -hsum
      have := hφh.1
      rw [show R.arc x h - R.point x.1 = 0 from h0, map_zero] at this
      exact lt_irrefl _ this
    · refine hpar (R.arc y) (R.arc x) ((R.contDiff y).differentiable (by simp))
        ((R.contDiff x).differentiable (by simp)) k u' h (fun ξ hξ ζ hζ => ?_) he hh.1.ne' ?_
      · have := hdet' ζ ((convex_ball (0 : ℝ) ε₀).ordConnected.uIcc_subset
          (Metric.mem_ball_self hε₀) (hI ⟨hh.1.le, hhε⟩) hζ) ξ
          ((convex_ball (0 : ℝ) ε₀).ordConnected.uIcc_subset (hI ⟨hk.1.le, hkε⟩) (hI hu') hξ)
        simp only [complexDet] at this ⊢
        intro h0; linarith
      · simp only [R.arc_zero]
        linear_combination hsum
  · have := hφu.2.2.1
    rw [neg_apply] at this
    linarith
  · have := hφu.2.2.2
    rw [neg_apply] at this
    linarith

/-- In a corner the winding number is the value on the left of the first arc, which is that on
the right of the second. -/
lemma exists_corner_winding (hz : ∀ x, z (D.edge x) = -z x) (hz' : ∀ c, ∑ s, z (c, s) = 0)
    {L : Fin D.numCrossings × Fin 4 → ℝ}
    (hL : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m, 0 < complexDet (deriv (R.arc x) t) m →
      R.HasSideValue z x t m (L x))
    (c : Fin D.numCrossings) (s : Fin 4) :
    L (D.edge (c, s + 1)) = L (c, s) ∧ ∃ η > 0, ∀ h ∈ Ioo 0 η, ∀ k ∈ Ioo 0 η,
      R.winding z (R.arc (c, s) h + R.arc (c, s + 1) k - R.point c) = L (c, s) := by
  obtain ⟨η, hη, hη1, hoff⟩ := R.exists_corner c s
  set x : Fin D.numCrossings × Fin 4 := (c, s)
  set y : Fin D.numCrossings × Fin 4 := (c, s + 1)
  set F : ℝ × ℝ → ℂ := fun w => R.arc x w.1 + R.arc y w.2 - R.point c
  have hS : IsPreconnected (Ioo (0 : ℝ) η ×ˢ Ioo (0 : ℝ) η) :=
    ((convex_Ioo 0 η).prod (convex_Ioo 0 η)).isPreconnected
  have hconst : ∀ w ∈ Ioo (0 : ℝ) η ×ˢ Ioo (0 : ℝ) η,
      R.winding z (F w) = R.winding z (F (η / 2, η / 2)) := fun w hw =>
    R.winding_eq_of_isPreconnected hz hz' hS
      ((((R.contDiff x).continuous.comp continuous_fst).add
        ((R.contDiff y).continuous.comp continuous_snd)).sub continuous_const).continuousOn
      (fun w hw => hoff w.1 hw.1 w.2 hw.2) hw
      ⟨⟨half_pos hη, half_lt_self hη⟩, half_pos hη, half_lt_self hη⟩
  -- near an end of either arc, the corner is seen in the direction of the other arc
  have side : ∀ (x' y' : Fin D.numCrossings × Fin 4) (swap : Bool), x'.1 = c → y'.1 = c →
      (∀ h k, F (if swap then (k, h) else (h, k)) = R.arc x' h + (R.arc y' k - R.point c)) →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), complexDet (deriv (R.arc x') h) (deriv (R.arc y') 0) ≠ 0 →
        R.HasSideValue z x' h (deriv (R.arc y') 0) (R.winding z (F (η / 2, η / 2))) := by
    intro x' y' swap hx' hy' hF
    filter_upwards [Ioo_mem_nhdsGT hη] with h hh hdet
    have hh1 : h ∈ Ioo (0 : ℝ) 1 := ⟨hh.1, hh.2.trans_le hη1⟩
    obtain ⟨a, ha⟩ := R.eventually_hasSideValue hz hz' hh1 hdet
    obtain ⟨ρ, hρ, hoff'⟩ := R.exists_off_arc hh1 hdet
    have hlim : Tendsto (fun k : ℝ => k⁻¹ • (R.arc y' k - R.point c)) (𝓝[>] 0)
        (𝓝 (deriv (R.arc y') 0)) := by
      refine ((R.hasDerivAt_arc y' 0).tendsto_slope.mono_left
        (nhdsWithin_mono 0 fun u (hu : 0 < u) => hu.ne')).congr fun k => ?_
      rw [slope_def_module, R.arc_zero, hy', sub_zero]
    -- the values at small steps and along small multiples of the tangent agree
    have hball := hlim.eventually (Metric.ball_mem_nhds _ hρ)
    have hsmall : ∀ᶠ k in 𝓝[>] (0 : ℝ), k < ρ :=
      nhdsWithin_le_nhds (eventually_lt_nhds hρ)
    show ∀ᶠ k in 𝓝[>] (0 : ℝ),
      R.winding z (R.arc x' h + k • deriv (R.arc y') 0) = R.winding z (F (η / 2, η / 2))
    filter_upwards [hball, hsmall, Ioo_mem_nhdsGT hη, self_mem_nhdsWithin] with k hk hkρ hkη hk0
    have hseg : IsPreconnected (Metric.ball (deriv (R.arc y') 0) ρ) :=
      (convex_ball _ _).isPreconnected
    have h1 := R.winding_eq_of_isPreconnected hz hz' hseg (F := fun m => R.arc x' h + k • m)
      (by fun_prop)
      (fun m hm => hoff' h (Metric.mem_ball_self hρ) m hm k (ne_of_gt hk0)
        (by rw [abs_of_pos hk0]; exact hkρ))
      (Metric.mem_ball_self hρ) hk
    rw [smul_inv_smul₀ (ne_of_gt hk0), ← hF h k, hconst _ (by cases swap <;> exact
      ⟨by assumption, by assumption⟩)] at h1
    exact h1
  have hFx : ∀ h k, F (if false then (k, h) else (h, k)) = R.arc x h + (R.arc y k - R.point c) :=
    fun h k => by simp [F]; ring
  have hFy : ∀ h k, F (if true then (k, h) else (h, k)) = R.arc y h + (R.arc x k - R.point c) :=
    fun h k => by simp [F]; ring
  have hposx : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 < complexDet (deriv (R.arc x) h) (deriv (R.arc y) 0) := by
    refine nhdsWithin_le_nhds (Filter.Tendsto.eventually_const_lt (R.det_pos c s) ?_)
    exact (((Complex.continuous_re.comp (R.continuous_deriv_arc x)).mul continuous_const).sub
      ((Complex.continuous_im.comp (R.continuous_deriv_arc x)).mul continuous_const)).continuousAt
  have hnegy : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      complexDet (deriv (R.arc y) h) (deriv (R.arc x) 0) < 0 := by
    refine nhdsWithin_le_nhds (Filter.Tendsto.eventually_lt_const (v := complexDet (deriv (R.arc y) 0) (deriv (R.arc x) 0)) ?_ ?_)
    · have := R.det_pos c s
      simp only [complexDet] at this ⊢
      linarith
    exact (((Complex.continuous_re.comp (R.continuous_deriv_arc y)).mul continuous_const).sub
      ((Complex.continuous_im.comp (R.continuous_deriv_arc y)).mul continuous_const)).continuousAt
  obtain ⟨h, hsx, hpos, hsy, hneg, hh⟩ := ((side x y false rfl rfl hFx).and (hposx.and
    ((side y x true rfl rfl hFy).and (hnegy.and (Ioo_mem_nhdsGT zero_lt_one))))).exists
  have hLx : L x = R.winding z (F (η / 2, η / 2)) :=
    HasSideValue.unique R (hL x h hh _ hpos) (hsx hpos.ne')
  refine ⟨?_, η, hη, fun a ha b hb => (hconst (a, b) ⟨ha, hb⟩).trans hLx.symm⟩
  rw [hLx]
  have hy : R.HasSideValue z y h (deriv (R.arc x) 0) (L (D.edge y)) := by
    have h1 : 0 < complexDet (deriv (R.arc (D.edge y)) (1 - h)) (deriv (R.arc x) 0) := by
      rw [R.deriv_arc_edge, sub_sub_cancel]
      simp only [complexDet, Complex.neg_re, Complex.neg_im] at hneg ⊢
      linarith
    have := hL (D.edge y) (1 - h) ⟨by linarith [hh.2], by linarith [hh.1]⟩ _ h1
    simpa [HasSideValue, R.arc_edge] using this
  exact HasSideValue.unique R hy (hsy hneg.ne)

/-- The left side of an arc and the right side of the next one agree. -/
lemma leftValue_turn (hz : ∀ x, z (D.edge x) = -z x) (hz' : ∀ c, ∑ s, z (c, s) = 0)
    {L : Fin D.numCrossings × Fin 4 → ℝ}
    (hL : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m, 0 < complexDet (deriv (R.arc x) t) m →
      R.HasSideValue z x t m (L x))
    (x : Fin D.numCrossings × Fin 4) : L (D.edge (D.turn x)) = L x :=
  (R.exists_corner_winding hz hz' hL x.1 x.2).1

/-- Across an arc the winding number jumps by the flow along it. -/
lemma leftValue_sub (hz : ∀ x, z (D.edge x) = -z x) (hz' : ∀ c, ∑ s, z (c, s) = 0)
    {L : Fin D.numCrossings × Fin 4 → ℝ}
    (hL : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m, 0 < complexDet (deriv (R.arc x) t) m →
      R.HasSideValue z x t m (L x))
    (x : Fin D.numCrossings × Fin 4) : L x - L (D.edge x) = z x := by
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set m := deriv (R.arc x) (1 / 2) * I
  have hm : 0 < complexDet (deriv (R.arc x) (1 / 2)) m := by
    have := Complex.normSq_pos.2 (R.deriv_ne_zero x (1 / 2))
    simp only [m, complexDet, Complex.normSq_apply] at this ⊢
    simp
    linarith
  obtain ⟨η, hη, hoff⟩ := R.exists_off_arc ht hm.ne'
  have hm' : 0 < complexDet (deriv (R.arc (D.edge x)) (1 - 1 / 2)) (-m) := by
    rw [R.deriv_arc_edge, sub_sub_cancel]
    simp only [complexDet, Complex.neg_re, Complex.neg_im] at hm ⊢
    linarith
  obtain ⟨s, ⟨hl, hr⟩, hs⟩ := (((hL x _ ht m hm).and
    (hL (D.edge x) (1 - 1 / 2) (by norm_num) (-m) hm')).and (Ioo_mem_nhdsGT hη)).exists
  rw [R.arc_edge, sub_sub_cancel, smul_neg, ← sub_eq_add_neg] at hr
  rw [← hl, ← hr]
  set P := R.arc x (1 / 2)
  have hoff' : ∀ a : ℝ, a ≠ 0 → |a| ≤ s → P + a • m ∉ R.support := fun a ha hle =>
    hoff _ (Metric.mem_ball_self hη) m (Metric.mem_ball_self hη) a ha (hle.trans_lt hs.2)
  refine R.winding_sub_eq hz hz' ?_ (hoff' s hs.1.ne' (abs_of_pos hs.1).le) ht ?_ ?_ ?_
  · have := hoff' (-s) (neg_ne_zero.2 hs.1.ne') (by rw [abs_neg, abs_of_pos hs.1])
    rwa [neg_smul, ← sub_eq_add_neg] at this
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  · rintro v ⟨a, b, ha, hb, hab, rfl⟩ hv
    have habC : (a : ℂ) + b = 1 := by rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
    have he : a • (P - s • m) + b • (P + s • m) = P + ((b - a) * s) • m := by
      simp only [Complex.real_smul]
      push_cast
      linear_combination P * habC
    rw [he] at hv ⊢
    by_cases h0 : (b - a) * s = 0
    · rw [h0, zero_smul, add_zero]
    · refine absurd hv (hoff' _ h0 ?_)
      rw [abs_mul, abs_of_pos hs.1]
      exact mul_le_of_le_one_left hs.1.le (abs_le.2 ⟨by linarith, by linarith⟩)
  · have he : P + s • m - (P - s • m) = (2 * s) • m := by rw [two_mul, add_smul]; abel
    rw [he]
    simp only [complexDet, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hm ⊢
    nlinarith [hs.1]

include R in
/-- A code that can be drawn in the plane is planar. -/
theorem isPlanar : D.IsPlanar := by
  refine isPlanar_of_exists_potential fun z hz hz' => ?_
  choose L hL using fun x => R.exists_leftValue hz hz' x
  refine ⟨fun x => L (D.edge x), fun x => R.leftValue_turn hz hz' hL (D.edge x), fun x => ?_⟩
  simp only [D.edge_edge]
  exact R.leftValue_sub hz hz' hL x

end PlaneRealisation

end UnorientedDiagram

end Canon
