/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.PlateauGerm
import Canon.Lemmas.Skein.Kauffman.Plateau

/-!
# Cutting off the change of the germs around the branches of a crossing

The change of the germs of a family of bands along the two branches of a crossing
(`Skein.RelKauffmanCylinder.plateauGerm`) is cut off around the two parameter points of the
crossing by smooth periodic cut-offs on nested windows.  This file provides the windows, the
cut-offs, the conditions under which the changed germs stay immersed at their cores, and two
facts of continuity used to make the bands thin.

## Main definitions

* `Skein.RelKauffmanCylinder.InCross`: the window of a radius around a parameter point of the
  circles.
* `Skein.RelKauffmanCylinder.IsBranchCutoff`: branch data cut off around a parameter point.
* `Skein.RelKauffmanCylinder.IsBranchAt`: the conditions of a branch at a parameter.

## Main results

* `Skein.RelKauffmanCylinder.exists_isBranchCutoff`: the cut-offs exist.
* `Skein.RelKauffmanCylinder.exists_branch_window`: along a straight horizontal piece of the
  core of an immersed germ the conditions of a branch hold on a window.
* `Skein.RelKauffmanCylinder.injective_fderiv_plateauGerm_of_cutoff`: the changed germs are
  immersed at the cores.
* `Skein.RelKauffmanCylinder.exists_forall_norm_sub_core_le`: uniform continuity across the
  core of a periodic map of the strip.
-/

open scoped Manifold ContDiff Topology

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

/-! ### Parameter points near a crossing -/

/-- The parameter point `(i, t)` of the circles lies, up to the period, within `r` of the
parameter point `(i₀, θ₀)`. -/
def InCross {k : ℕ} (i₀ : Fin k) (θ₀ r : ℝ) (i : Fin k) (t : ℝ) : Prop :=
  i = i₀ ∧ ∃ (ϑ : ℝ) (m : ℤ), |ϑ| ≤ r ∧ t = θ₀ + ϑ + m * (2 * Real.pi)

/-- A larger window contains a smaller one. -/
theorem InCross.mono {k : ℕ} {i₀ i : Fin k} {θ₀ r r' t : ℝ} (h : InCross i₀ θ₀ r i t)
    (hr : r ≤ r') : InCross i₀ θ₀ r' i t := by
  obtain ⟨hi, ϑ, m, hϑ, ht⟩ := h
  exact ⟨hi, ϑ, m, hϑ.trans hr, ht⟩

/-- The points of the window of radius `0` are the centre. -/
theorem InCross.sameParam {k : ℕ} {i₀ i : Fin k} {θ₀ t : ℝ} (h : InCross i₀ θ₀ 0 i t) :
    SameParam i i₀ t θ₀ := by
  obtain ⟨hi, ϑ, m, hϑ, ht⟩ := h
  have h0 : ϑ = 0 := abs_eq_zero.1 (le_antisymm hϑ (abs_nonneg ϑ))
  exact ⟨hi, m, by rw [ht, h0]; ring⟩

/-- A parameter point which is the centre up to the period lies in every window. -/
theorem inCross_of_sameParam {k : ℕ} {i₀ i : Fin k} {θ₀ t r : ℝ} (h : SameParam i i₀ t θ₀)
    (hr : 0 ≤ r) : InCross i₀ θ₀ r i t := by
  obtain ⟨hi, m, hm⟩ := h
  exact ⟨hi, 0, m, by simpa using hr, by linarith⟩

/-! ### The cut-offs of a branch -/

/-- **A cut-off around a parameter point of the circles**: a smooth periodic function with
values in `[0, 1]` which vanishes outside the window of radius `r` and is `1` on the window of
radius `r / 2`. -/
theorem exists_cross_cutoff {k : ℕ} (i₀ : Fin k) (θ₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hrπ : r < Real.pi) :
    ∃ c : Fin k → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (c i)) ∧
      (∀ i, Function.Periodic (c i) (2 * Real.pi)) ∧ (∀ i t, 0 ≤ c i t) ∧ (∀ i t, c i t ≤ 1) ∧
      (∀ i t, c i t ≠ 0 → InCross i₀ θ₀ r i t) ∧
      ∀ i t, InCross i₀ θ₀ (r / 2) i t → c i t = 1 := by
  obtain ⟨c, -, hc, -, hcper, -, hc0, hc1, hsupp, -, hone, -⟩ :=
    KauffmanSphere.exists_window_cutoff i₀ θ₀ hr hrπ
  refine ⟨c, hc, hcper, hc0, hc1, fun i t h => ?_, ?_⟩
  · obtain ⟨hi, ϑ, m, hϑ, ht⟩ := hsupp i t h
    exact ⟨hi, ϑ, m, hϑ, ht⟩
  · rintro i t ⟨hi, ϑ, m, hϑ, ht⟩
    rw [hi, ht, (hcper i₀).int_mul m]
    exact (hone ϑ hϑ).self_of_nhds

/-- A nonnegative function has vanishing derivative where it vanishes. -/
theorem deriv_eq_zero_of_nonneg {f : ℝ → ℝ} (h0 : ∀ x, 0 ≤ f x) {x : ℝ} (hx : f x = 0) :
    deriv f x = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by rw [hx]; exact h0 y)

/-- Twice `π` times the parameter of the band at the diagram parameter `t` is `t`. -/
theorem two_pi_mul_div_two_pi (t : ℝ) : 2 * Real.pi * (t / (2 * Real.pi)) = t :=
  mul_div_cancel₀ t (by positivity)

/-- The branch data `d i` of the bands are *cut off around the parameter point* `(i₀, θ₀)` of
the circles, with the radius `r`: the cut-offs are smooth functions of the parameter of the
band, of period `1`, with values in `[0, 1]`; the first vanishes outside the window of radius
`r` and is `1` on the window of radius `r / 2`, the second vanishes outside the window of radius
`r / 2` and is `1` on the window of radius `r / 4`. -/
structure IsBranchCutoff {k : ℕ} (i₀ : Fin k) (θ₀ r : ℝ) (d : Fin k → BranchData) : Prop where
  /-- The first cut-off is smooth. -/
  contDiff_a : ∀ i, ContDiff ℝ ∞ (d i).a
  /-- The second cut-off is smooth. -/
  contDiff_b : ∀ i, ContDiff ℝ ∞ (d i).b
  /-- The first cut-off has period `1`. -/
  periodic_a : ∀ i s, (d i).a (s + 1) = (d i).a s
  /-- The second cut-off has period `1`. -/
  periodic_b : ∀ i s, (d i).b (s + 1) = (d i).b s
  /-- The first cut-off has values in `[0, 1]`. -/
  a_mem : ∀ i s, 0 ≤ (d i).a s ∧ (d i).a s ≤ 1
  /-- The second cut-off has values in `[0, 1]`. -/
  b_mem : ∀ i s, 0 ≤ (d i).b s ∧ (d i).b s ≤ 1
  /-- The first cut-off vanishes outside the window. -/
  a_supp : ∀ i s, (d i).a s ≠ 0 → InCross i₀ θ₀ r i (2 * Real.pi * s)
  /-- The second cut-off vanishes outside the half window. -/
  b_supp : ∀ i s, (d i).b s ≠ 0 → InCross i₀ θ₀ (r / 2) i (2 * Real.pi * s)
  /-- The first cut-off is `1` on the half window. -/
  a_one : ∀ i s, InCross i₀ θ₀ (r / 2) i (2 * Real.pi * s) → (d i).a s = 1
  /-- The second cut-off is `1` on the quarter window. -/
  b_one : ∀ i s, InCross i₀ θ₀ (r / 4) i (2 * Real.pi * s) → (d i).b s = 1

/-- **Branch data cut off around a parameter point**, with a given sign, height and field. -/
theorem exists_isBranchCutoff {k : ℕ} (i₀ : Fin k) (θ₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hrπ : r < Real.pi) (κ ζ : ℝ) (N : E3) :
    ∃ d : Fin k → BranchData, IsBranchCutoff i₀ θ₀ r d ∧
      ∀ i, (d i).κ = κ ∧ (d i).ζ = ζ ∧ (d i).N = N := by
  obtain ⟨cA, hA, hAper, hA0, hA1, hAs, hAo⟩ := exists_cross_cutoff i₀ θ₀ hr hrπ
  obtain ⟨cB, hB, hBper, hB0, hB1, hBs, hBo⟩ :=
    exists_cross_cutoff i₀ θ₀ (half_pos hr) ((half_lt_self hr).trans hrπ)
  have hlin : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * s := contDiff_const.mul contDiff_id
  have hshift : ∀ s : ℝ, 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := fun s => by
    ring
  refine ⟨fun i => ⟨fun s => cA i (2 * Real.pi * s), fun s => cB i (2 * Real.pi * s), κ, ζ, N⟩,
    ⟨fun i => (hA i).comp hlin, fun i => (hB i).comp hlin, fun i s => ?_, fun i s => ?_,
      fun i s => ⟨hA0 i _, hA1 i _⟩, fun i s => ⟨hB0 i _, hB1 i _⟩, fun i s h => hAs i _ h,
      fun i s h => hBs i _ h, fun i s h => hAo i _ h, fun i s h => hBo i _ ?_⟩,
    fun i => ⟨rfl, rfl, rfl⟩⟩
  · show cA i (2 * Real.pi * (s + 1)) = cA i (2 * Real.pi * s)
    rw [hshift]
    exact hAper i _
  · show cB i (2 * Real.pi * (s + 1)) = cB i (2 * Real.pi * s)
    rw [hshift]
    exact hBper i _
  · have e : r / 2 / 2 = r / 4 := by ring
    rw [e]
    exact h

namespace IsBranchCutoff

variable {k : ℕ} {i₀ : Fin k} {θ₀ r : ℝ} {d : Fin k → BranchData}

/-- Where the second cut-off vanishes its derivative vanishes. -/
theorem deriv_b_eq_zero (h : IsBranchCutoff i₀ θ₀ r d) (i : Fin k) (s : ℝ)
    (hb : (d i).b s = 0) : deriv (d i).b s = 0 :=
  deriv_eq_zero_of_nonneg (fun x => (h.b_mem i x).1) hb

/-- Where the second cut-off does not vanish the first is `1`. -/
theorem a_eq_one_of_b_ne_zero (h : IsBranchCutoff i₀ θ₀ r d) (i : Fin k) (s : ℝ)
    (hb : (d i).b s ≠ 0) : (d i).a s = 1 :=
  h.a_one i s (h.b_supp i s hb)

/-- Outside the window the branch is inactive. -/
theorem eq_zero_of_not_inCross (h : IsBranchCutoff i₀ θ₀ r d) (hr : 0 ≤ r) {i : Fin k}
    {s : ℝ} (hc : ¬ InCross i₀ θ₀ r i (2 * Real.pi * s)) :
    (d i).a s = 0 ∧ (d i).b s = 0 ∧ deriv (d i).b s = 0 := by
  have ha : (d i).a s = 0 := by
    by_contra h0
    exact hc (h.a_supp i s h0)
  have hb : (d i).b s = 0 := by
    by_contra h0
    exact hc ((h.b_supp i s h0).mono (by linarith))
  exact ⟨ha, hb, h.deriv_b_eq_zero i s hb⟩

/-- At the centre of the window both cut-offs are `1`. -/
theorem eq_one_of_sameParam (h : IsBranchCutoff i₀ θ₀ r d) (hr : 0 ≤ r) {i : Fin k} {t : ℝ}
    (hsp : SameParam i i₀ t θ₀) :
    (d i).a (t / (2 * Real.pi)) = 1 ∧ (d i).b (t / (2 * Real.pi)) = 1 := by
  have hc : ∀ r' : ℝ, 0 ≤ r' → InCross i₀ θ₀ r' i (2 * Real.pi * (t / (2 * Real.pi))) := by
    intro r' hr'
    rw [two_pi_mul_div_two_pi]
    exact inCross_of_sameParam hsp hr'
  exact ⟨h.a_one i _ (hc _ (by linarith)), h.b_one i _ (hc _ (by linarith))⟩

end IsBranchCutoff

/-! ### The conditions along a branch -/

/-- The *conditions of a branch* at the parameter `s` of the germ `F`, for the two horizontal
coordinates `ip` and `iq`: the core of `F` runs along the coordinate `iq` at constant coordinate
`ip`, the sign of the branch data is a sign, its field is a horizontal vector along the
coordinate `ip`, and the field of the germ satisfies the condition of the first segment. -/
def IsBranchAt (F : ℝ × ℝ → E3) (d : BranchData) (ip iq : Fin 3) (s : ℝ) : Prop :=
  coreVel F s ip = 0 ∧ coreVel F s iq ≠ 0 ∧ d.κ * d.κ = 1 ∧ d.N ip ≠ 0 ∧ d.N iq = 0 ∧
    d.N 2 = 0 ∧ (coreField F s ip ≠ 0 ∨ 0 < d.κ * coreVel F s iq *
      (coreVel F s iq * coreField F s 2 - coreVel F s 2 * coreField F s iq))

/-- **The window of a branch.**  Let the core of the immersed periodic germ `F` be, for the
diagram parameters within `ρ` of `θ₀`, the straight line along the coordinate `iq` at the speed
`c ≠ 0`, at constant coordinate `ip`.  Then there are a sign `κ` and a radius `r` such that at
all parameters within `r` of `θ₀`, up to the period, the velocity of the core is along the
coordinate `iq` and the condition of the first segment holds. -/
theorem exists_branch_window {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ s τ, F (s + 1, τ) = F (s, τ))
    (himm : ∀ s, Function.Injective (fderiv ℝ F (s, 0))) {ip iq : Fin 3}
    (hall : ∀ i : Fin 3, i = ip ∨ i = iq ∨ i = 2) {θ₀ ρ a b c : ℝ} (hρ : 0 < ρ) (hc : c ≠ 0)
    (hq : ∀ ϑ, |ϑ| ≤ ρ → F ((θ₀ + ϑ) / (2 * Real.pi), 0) iq = a + c * ϑ)
    (hp : ∀ ϑ, |ϑ| ≤ ρ → F ((θ₀ + ϑ) / (2 * Real.pi), 0) ip = b) :
    ∃ κ : ℝ, κ * κ = 1 ∧ ∃ r : ℝ, 0 < r ∧ ∀ (s ϑ : ℝ) (m : ℤ), |ϑ| ≤ r →
      2 * Real.pi * s = θ₀ + ϑ + m * (2 * Real.pi) →
      coreVel F s ip = 0 ∧ coreVel F s iq ≠ 0 ∧ (coreField F s ip ≠ 0 ∨
        0 < κ * coreVel F s iq *
          (coreVel F s iq * coreField F s 2 - coreVel F s 2 * coreField F s iq)) := by
  have hdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the parameter of the band at a diagram parameter, up to the period
  have hsm : ∀ (s ϑ : ℝ) (m : ℤ), 2 * Real.pi * s = θ₀ + ϑ + m * (2 * Real.pi) →
      s = (θ₀ + ϑ) / (2 * Real.pi) + m := by
    intro s ϑ m h
    field_simp
    linarith
  have hcoreq : ∀ (m : ℤ) (s ϑ : ℝ), |ϑ| ≤ ρ → 2 * Real.pi * s = θ₀ + ϑ + m * (2 * Real.pi) →
      F (s, 0) iq = a + c * ϑ := by
    intro m s ϑ hϑ h
    rw [hsm s ϑ m h, apply_add_int_of_periodic hper]
    exact hq ϑ hϑ
  have hcorep : ∀ (m : ℤ) (s ϑ : ℝ), |ϑ| ≤ ρ → 2 * Real.pi * s = θ₀ + ϑ + m * (2 * Real.pi) →
      F (s, 0) ip = b + 0 * ϑ := by
    intro m s ϑ hϑ h
    rw [hsm s ϑ m h, apply_add_int_of_periodic hper, zero_mul, add_zero]
    exact hp ϑ hϑ
  have hvel : ∀ (s ϑ : ℝ) (m : ℤ), |ϑ| < ρ → 2 * Real.pi * s = θ₀ + ϑ + m * (2 * Real.pi) →
      coreVel F s ip = 0 ∧ coreVel F s iq ≠ 0 := by
    intro s ϑ m hϑ h
    have e1 := coreVel_apply_of_window hdiff ip (hcorep m) hϑ h
    have e2 := coreVel_apply_of_window hdiff iq (hcoreq m) hϑ h
    rw [mul_zero] at e1
    exact ⟨e1, by rw [e2]; exact mul_ne_zero hπ.ne' hc⟩
  have h0 : 2 * Real.pi * (θ₀ / (2 * Real.pi)) = θ₀ + 0 + (0 : ℤ) * (2 * Real.pi) := by
    rw [two_pi_mul_div_two_pi]
    simp
  obtain ⟨hX0p, hX0q⟩ := hvel (θ₀ / (2 * Real.pi)) 0 0 (by simpa using hρ) h0
  obtain ⟨κ, hκ, hev⟩ := exists_sign_eventually hF (himm _) hall hX0p hX0q
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨κ, hκ, min (ρ / 2) (ε * Real.pi), lt_min (half_pos hρ) (by positivity), ?_⟩
  intro s ϑ m hϑ h
  have hϑρ : |ϑ| < ρ := (hϑ.trans (min_le_left _ _)).trans_lt (half_lt_self hρ)
  obtain ⟨e1, e2⟩ := hvel s ϑ m hϑρ h
  refine ⟨e1, e2, ?_⟩
  have hd : dist ((θ₀ + ϑ) / (2 * Real.pi)) (θ₀ / (2 * Real.pi)) < ε := by
    have e : (θ₀ + ϑ) / (2 * Real.pi) - θ₀ / (2 * Real.pi) = ϑ / (2 * Real.pi) := by ring
    rw [Real.dist_eq, e, abs_div, abs_of_pos hπ, div_lt_iff₀ hπ]
    have := hϑ.trans (min_le_right _ _)
    nlinarith [Real.pi_pos]
  have hcert := hball hd
  rw [hsm s ϑ m h, coreField_add_intCast hper, ← coreVel_add_intCast hper]
  exact hcert

/-- **The changed germs are immersed at the cores.**  Let `F` be a family of immersed germs and
let two families of branch data be cut off around two parameter points with disjoint windows,
on which the conditions of a branch hold.  Then the changed germs are immersed at their cores,
at every time. -/
theorem injective_fderiv_plateauGerm_of_cutoff {k : ℕ} {F : Fin k → ℝ × ℝ → E3}
    (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (himm : ∀ i s, Function.Injective (fderiv ℝ (F i) (s, 0))) {i₁ i₂ : Fin k}
    {θ₁ θ₂ r : ℝ} (hr : 0 ≤ r) {d₁ d₂ : Fin k → BranchData} (h₁ : IsBranchCutoff i₁ θ₁ r d₁)
    (h₂ : IsBranchCutoff i₂ θ₂ r d₂)
    (hdisj : ∀ i t, InCross i₁ θ₁ r i t → InCross i₂ θ₂ r i t → False)
    {ip₁ iq₁ ip₂ iq₂ : Fin 3} (hip₁ : ip₁ ≠ 2) (hiq₁ : iq₁ ≠ 2) (hip₂ : ip₂ ≠ 2)
    (hiq₂ : iq₂ ≠ 2)
    (hb₁ : ∀ i s, InCross i₁ θ₁ r i (2 * Real.pi * s) → IsBranchAt (F i) (d₁ i) ip₁ iq₁ s)
    (hb₂ : ∀ i s, InCross i₂ θ₂ r i (2 * Real.pi * s) → IsBranchAt (F i) (d₂ i) ip₂ iq₂ s)
    (u : ℝ) (i : Fin k) (s : ℝ) :
    Function.Injective
      (fderiv ℝ (plateauGerm (F i) (d₁ i) (d₂ i) (stageA u) (stageB u)) (s, 0)) := by
  by_cases c₁ : InCross i₁ θ₁ r i (2 * Real.pi * s)
  · have c₂ : ¬ InCross i₂ θ₂ r i (2 * Real.pi * s) := fun c => hdisj _ _ c₁ c
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hb₁ i s c₁
    exact injective_fderiv_plateauGerm_of_branch (hF i) (h₁.contDiff_a i) (h₁.contDiff_b i)
      (h₂.contDiff_a i) (h₂.contDiff_b i) (stage_cases u) (h₂.eq_zero_of_not_inCross hr c₂)
      hip₁ hiq₁ e1 e2 e3 e4 e5 e6 e7 (h₁.a_mem i s) (h₁.deriv_b_eq_zero i s)
      (h₁.a_eq_one_of_b_ne_zero i s)
  · by_cases c₂ : InCross i₂ θ₂ r i (2 * Real.pi * s)
    · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hb₂ i s c₂
      rw [plateauGerm_comm]
      exact injective_fderiv_plateauGerm_of_branch (hF i) (h₂.contDiff_a i) (h₂.contDiff_b i)
        (h₁.contDiff_a i) (h₁.contDiff_b i) (stage_cases u) (h₁.eq_zero_of_not_inCross hr c₁)
        hip₂ hiq₂ e1 e2 e3 e4 e5 e6 e7 (h₂.a_mem i s) (h₂.deriv_b_eq_zero i s)
        (h₂.a_eq_one_of_b_ne_zero i s)
    · exact injective_fderiv_plateauGerm_of_eq_zero (hF i) (h₁.contDiff_a i) (h₁.contDiff_b i)
        (h₂.contDiff_a i) (h₂.contDiff_b i) _ _ (h₁.eq_zero_of_not_inCross hr c₁)
        (h₂.eq_zero_of_not_inCross hr c₂) (himm i s)

/-! ### Thin bands -/

/-- **Uniform continuity across the core.**  A continuous map of the strip, of period `1` along
the strip, moves the points of a thin enough strip about the core less than `ε` from the
core. -/
theorem exists_forall_norm_sub_core_le {E : Type*} [NormedAddCommGroup E] {P : ℝ × ℝ → E}
    (hP : Continuous P) (hper : ∀ s τ, P (s + 1, τ) = P (s, τ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₁ : ℝ, 0 < w₁ ∧ ∀ s a : ℝ, |a| ≤ w₁ → ‖P (s, a) - P (s, 0)‖ ≤ ε := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hP.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, fun s a ha => ?_⟩
  have ha1 : |a| ≤ 1 := ha.trans (min_le_right _ _)
  have haδ : |a| < δ := (ha.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hfr : ∀ τ, P (s, τ) = P (Int.fract s, τ) := by
    intro τ
    have := apply_add_int_of_periodic hper ⌊s⌋ (Int.fract s) τ
    rw [Int.fract_add_floor] at this
    exact this
  rw [hfr a, hfr 0, ← dist_eq_norm]
  have hmem : ∀ τ, |τ| ≤ 1 → (Int.fract s, τ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun τ hτ =>
    ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 hτ⟩
  refine (hδ' _ (hmem a ha1) _ (hmem 0 (by simp)) ?_).le
  rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
  simpa using haδ

/-- A continuous map of the plane carries a small square about a point into a given open disc
about the origin which contains the image of the point. -/
theorem exists_square_sq_radius_lt
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (h : f x₀ 0 ^ 2 + f x₀ 1 ^ 2 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : EuclideanSpace ℝ (Fin 2), |y 0 - x₀ 0| ≤ r → |y 1 - x₀ 1| ≤ r →
      f y 0 ^ 2 + f y 1 ^ 2 < c := by
  have hcoord : ∀ j : Fin 2, Continuous fun y => f y j := fun j =>
    (EuclideanSpace.proj j).continuous.comp hf
  have hcont : Continuous fun y => f y 0 ^ 2 + f y 1 ^ 2 :=
    ((hcoord 0).pow 2).add ((hcoord 1).pow 2)
  have hev := hcont.continuousAt.eventually_lt (continuousAt_const (y := c)) h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, fun y h0 h1 => hball ?_⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sqrt_lt' hε]
  have e0 : |y 0 - x₀ 0| ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have e1 : |y 1 - x₀ 1| ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

/-- The interval of the heights of the arena is convex. -/
theorem abs_sub_lt_of_convex {z ζ μ m c : ℝ} (hz : |z - m| < c) (hζ : |ζ - m| < c)
    (h0 : 0 ≤ μ) (h1 : μ ≤ 1) : |z + μ * (ζ - z) - m| < c := by
  rw [abs_lt] at hz hζ ⊢
  constructor
  · nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ ζ - m + c),
      mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ z - m + c)]
  · nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ c - (ζ - m)),
      mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ c - (z - m))]

end RelKauffmanCylinder

end Skein
