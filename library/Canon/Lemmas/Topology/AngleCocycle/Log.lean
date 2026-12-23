/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Real lifts of functions with values in the circle

A function with values in the circle of length one that is uniformly close to zero has a real
lift with values in an interval about zero, and on a simply connected space every continuous one
has a continuous lift.  Over a compact simply connected space the lifts that vanish at a base
point depend continuously on parameters.

## Main results

* `UnitAddCircle.nearLift`: the lift in `[-1/2, 1/2)`.
* `UnitAddCircle.exists_continuous_lift`: lifts on a simply connected space.
* `UnitAddCircle.exists_continuous_lift_family`: lifts of a family, vanishing at a base point.
-/

open Set Filter Topology

noncomputable section

namespace UnitAddCircle

/-- The real lift in `[-1/2, 1/2)` of a point of the circle. -/
def nearLift (θ : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco 1 (-(1 / 2) : ℝ) θ : ℝ)

/-- The near lift is a lift. -/
@[simp]
theorem coe_nearLift (θ : UnitAddCircle) : (nearLift θ : UnitAddCircle) = θ :=
  (AddCircle.equivIco 1 (-(1 / 2) : ℝ)).symm_apply_apply θ

/-- The size of the near lift is the norm. -/
theorem abs_nearLift (θ : UnitAddCircle) : |nearLift θ| = ‖θ‖ := by
  have h : nearLift θ ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) :=
    (AddCircle.equivIco 1 (-(1 / 2) : ℝ) θ).2
  conv_rhs => rw [← coe_nearLift θ]
  refine ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 ?_).symm
  rw [abs_one, abs_le]
  exact ⟨h.1, by linarith [h.2]⟩

/-- The near lift of zero is zero. -/
@[simp]
theorem nearLift_zero : nearLift 0 = 0 :=
  abs_eq_zero.1 (by rw [abs_nearLift, norm_zero])

/-- The near lift is continuous near zero. -/
theorem continuousAt_nearLift {θ : UnitAddCircle} (hθ : ‖θ‖ < 1 / 2) :
    ContinuousAt nearLift θ := by
  refine continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 _ ?_)
  rintro rfl
  have h : ‖((-(1 / 2) : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by norm_num)]
    norm_num
  linarith

/-- A real number of absolute value less than one that is zero in the circle is zero. -/
theorem eq_zero_of_coe_eq_zero {r : ℝ} (h : (r : UnitAddCircle) = 0) (hr : |r| < 1) : r = 0 := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h
  rw [zsmul_one] at hn
  subst hn
  have h1 : |n| < 1 := by exact_mod_cast hr
  rw [Int.abs_lt_one_iff.1 h1, Int.cast_zero]

variable {A : Type*} [TopologicalSpace A]

/-- On a simply connected, locally path connected space a continuous function with values in the
circle has a continuous real lift with any given value at a point. -/
theorem exists_continuous_lift [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {f : A → UnitAddCircle} (hf : Continuous f) (a₀ : A) (e₀ : ℝ)
    (he : (e₀ : UnitAddCircle) = f a₀) :
    ∃ r : A → ℝ, Continuous r ∧ r a₀ = e₀ ∧ ∀ a, (r a : UnitAddCircle) = f a := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      ⟨f, hf⟩ a₀ e₀ he
  exact ⟨F, F.continuous, hF0, fun a => congrFun hF a⟩

/-- Two continuous lifts on a preconnected space that agree at a point agree. -/
theorem lift_unique [PreconnectedSpace A] {r r' : A → ℝ} (hr : Continuous r)
    (hr' : Continuous r') (h : ∀ a, (r a : UnitAddCircle) = r' a) {a₀ : A}
    (h₀ : r a₀ = r' a₀) : r = r' :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq hr hr' (funext h) a₀ h₀

/-- **Lifts of a family.** Over a compact, simply connected, locally path connected space `A` a
continuous family of functions that vanish at a point has a continuous family of lifts that
vanish there. -/
theorem exists_continuous_lift_family [CompactSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {V : Type*} [TopologicalSpace V]
    {f : A × V → UnitAddCircle} (hf : Continuous f) {a₀ : A} (h₀ : ∀ v, f (a₀, v) = 0) :
    ∃ r : A × V → ℝ, Continuous r ∧ (∀ q, (r q : UnitAddCircle) = f q) ∧
      ∀ v, r (a₀, v) = 0 := by
  have hfv : ∀ v, Continuous fun a => f (a, v) := fun v =>
    hf.comp (continuous_id.prodMk continuous_const)
  choose r hrc hr0 hrl using fun v =>
    exists_continuous_lift (hfv v) a₀ 0 (by rw [h₀ v]; rfl)
  refine ⟨fun q => r q.2 q.1, ?_, fun q => hrl q.2 q.1, hr0⟩
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  have hd : Continuous fun q : A × V => f q - f (q.1, q₀.2) :=
    hf.sub (hf.comp (continuous_fst.prodMk continuous_const))
  have hev : ∀ a ∈ (univ : Set A), ∀ᶠ z : V × A in 𝓝 q₀.2 ×ˢ 𝓝 a,
      ‖f (z.2, z.1) - f (z.2, q₀.2)‖ < 1 / 2 := fun a _ => by
    rw [← nhds_prod_eq]
    have h : Continuous fun z : V × A => ‖f (z.2, z.1) - f (z.2, q₀.2)‖ :=
      (hd.comp (continuous_snd.prodMk continuous_fst)).norm
    exact (h.tendsto (q₀.2, a)).eventually_lt_const (by simp)
  have ht := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun v a => ‖f (a, v) - f (a, q₀.2)‖ < 1 / 2) (x₀ := q₀.2) fun a ha => by
      simpa [nhds_prod_eq] using hev a ha
  have hnear : ∀ v, (∀ a, ‖f (a, v) - f (a, q₀.2)‖ < 1 / 2) →
      ∀ a, r v a = r q₀.2 a + nearLift (f (a, v) - f (a, q₀.2)) := fun v hv => by
    refine congrFun (lift_unique (hrc v) ((hrc q₀.2).add
      (continuous_iff_continuousAt.2 fun a => ?_)) (fun a => ?_) (a₀ := a₀) ?_)
    · exact ContinuousAt.comp (f := fun a => f (a, v) - f (a, q₀.2)) (g := nearLift)
        (continuousAt_nearLift (hv a)) ((hfv v).sub (hfv q₀.2)).continuousAt
    · rw [hrl, AddCircle.coe_add, hrl, coe_nearLift, add_sub_cancel]
    · rw [hr0, h₀, h₀, sub_self, nearLift_zero, hr0, zero_add]
  have hc : ContinuousAt (fun q : A × V => r q₀.2 q.1 + nearLift (f q - f (q.1, q₀.2))) q₀ := by
    exact ((hrc q₀.2).continuousAt.comp continuousAt_fst).add
      (ContinuousAt.comp (f := fun q : A × V => f q - f (q.1, q₀.2)) (g := nearLift)
        (continuousAt_nearLift (by simp)) hd.continuousAt)
  refine hc.congr ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds ht] with q hq
  exact (hnear q.2 (fun a => hq a (mem_univ a)) q.1).symm

end UnitAddCircle
