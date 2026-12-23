/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.AngleCocycle.Log
import Mathlib.Topology.PartitionOfUnity

/-!
# Cocycles of a cover with values in the circle

Cocycles in degree one and two of an open cover of a space, with values in the circle of length
one: the obstructions to glue functions, respectively line bundles.  A real cocycle of a finite
cover of a normal space is a coboundary, by a partition of unity, so a cocycle with a lift to a
real cocycle is one; in particular a cocycle close to zero.

## Main definitions

* `AngleCocycle.IsCocycle₁`, `AngleCocycle.IsTrivial₁`: cocycles and coboundaries in degree one.
* `AngleCocycle.IsCocycle₂`, `AngleCocycle.IsTrivial₂`: the same in degree two.
* `AngleCocycle.HasTrivialLineBundles`: every cocycle in degree one is a coboundary.

## Main results

* `AngleCocycle.isTrivial₁_of_lift`, `AngleCocycle.isTrivial₂_of_lift`: real lifts.
* `AngleCocycle.isTrivial₁_of_small`, `AngleCocycle.isTrivial₂_of_small`: small cocycles.
-/

open Set Filter Topology

noncomputable section

namespace AngleCocycle

variable {ι X : Type*} [TopologicalSpace X] (U : ι → Set X)

/-- A cocycle in degree one: continuous functions on the overlaps, additive on triple ones. -/
def IsCocycle₁ (z : ι → ι → X → UnitAddCircle) : Prop :=
  (∀ a b, ContinuousOn (z a b) (U a ∩ U b)) ∧
    ∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d, z a b x + z b d x = z a d x

/-- A coboundary in degree one: differences of functions on the members of the cover. -/
def IsTrivial₁ (z : ι → ι → X → UnitAddCircle) : Prop :=
  ∃ f : ι → X → UnitAddCircle, (∀ a, ContinuousOn (f a) (U a)) ∧
    ∀ a b, ∀ x ∈ U a ∩ U b, z a b x = f b x - f a x

/-- A cocycle in degree two: continuous functions on the triple overlaps with vanishing
alternating sum on fourfold ones. -/
def IsCocycle₂ (c : ι → ι → ι → X → UnitAddCircle) : Prop :=
  (∀ a b d, ContinuousOn (c a b d) (U a ∩ U b ∩ U d)) ∧
    ∀ a b d e, ∀ x ∈ U a ∩ U b ∩ U d ∩ U e, c b d e x - c a d e x + c a b e x - c a b d x = 0

/-- A coboundary in degree two. -/
def IsTrivial₂ (c : ι → ι → ι → X → UnitAddCircle) : Prop :=
  ∃ f : ι → ι → X → UnitAddCircle, (∀ a b, ContinuousOn (f a b) (U a ∩ U b)) ∧
    ∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d, c a b d x = f b d x - f a d x + f a b x

/-- Every circle valued cocycle in degree one of a finite open cover is a coboundary: the space
has only trivial line bundles. -/
def HasTrivialLineBundles (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type) [Fintype ι] (U : ι → Set X), (∀ a, IsOpen (U a)) → (∀ x, ∃ a, x ∈ U a) →
    ∀ z, IsCocycle₁ U z → IsTrivial₁ U z

variable {U}

/-- A function on an open set times a partition function supported in another one is
continuous. -/
theorem continuousOn_smul_of_tsupport {S T : Set X} (hS : IsOpen S) (hT : IsOpen T)
    {ρ g : X → ℝ} (hρ : Continuous ρ) (hs : tsupport ρ ⊆ S) (hg : ContinuousOn g (S ∩ T)) :
    ContinuousOn (fun x => ρ x * g x) T := by
  refine hT.continuousOn_iff.2 fun x hx => ?_
  rcases em (x ∈ S) with hxS | hxS
  · exact hρ.continuousAt.mul (hg.continuousAt ((hS.inter hT).mem_nhds ⟨hxS, hx⟩))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hxS (hs h)] with y hy
    simp [hy]

variable [NormalSpace X] [Fintype ι] (hU : ∀ a, IsOpen (U a)) (hcov : ∀ x, ∃ a, x ∈ U a)
include hU hcov

/-- A partition of unity subordinate to a finite open cover. -/
theorem exists_partition :
    ∃ ρ : PartitionOfUnity ι X univ, ρ.IsSubordinate U ∧ ∀ x, ∑ a, ρ a x = 1 := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hU
    (locallyFinite_of_finite U) fun x _ => mem_iUnion.2 (hcov x)
  exact ⟨ρ, hρ, fun x => by rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x)⟩

/-- **A cocycle in degree one with a lift to a real cocycle is a coboundary.** -/
theorem isTrivial₁_of_lift {z : ι → ι → X → UnitAddCircle} (r : ι → ι → X → ℝ)
    (hr : ∀ a b, ContinuousOn (r a b) (U a ∩ U b))
    (hrz : ∀ a b, ∀ x ∈ U a ∩ U b, (r a b x : UnitAddCircle) = z a b x)
    (hadd : ∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d, r a b x + r b d x = r a d x) :
    IsTrivial₁ U z := by
  obtain ⟨ρ, hρ, hsum⟩ := exists_partition hU hcov
  refine ⟨fun a x => ((∑ d, ρ d x * r d a x : ℝ) : UnitAddCircle), fun a => ?_, fun a b x hx => ?_⟩
  · exact (AddCircle.continuous_mk' 1).comp_continuousOn (continuousOn_finsetSum _ fun d _ =>
      continuousOn_smul_of_tsupport (hU d) (hU a) (ρ d).continuous (hρ d) (hr d a))
  · have h : ∑ d, ρ d x * r d b x - ∑ d, ρ d x * r d a x = r a b x := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ d, (ρ d x * r d b x - ρ d x * r d a x) = ∑ d, ρ d x * r a b x := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rcases eq_or_ne (ρ d x) 0 with h0 | h0
            · simp [h0]
            · have hd : x ∈ U d := hρ d (subset_tsupport _ h0)
              rw [← hadd d a b x ⟨⟨hd, hx.1⟩, hx.2⟩]
              ring
        _ = r a b x := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [← hrz a b x hx, ← AddCircle.coe_sub, h]

/-- **A cocycle in degree two with a lift to a real cocycle is a coboundary.** -/
theorem isTrivial₂_of_lift {c : ι → ι → ι → X → UnitAddCircle} (r : ι → ι → ι → X → ℝ)
    (hr : ∀ a b d, ContinuousOn (r a b d) (U a ∩ U b ∩ U d))
    (hrc : ∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d, (r a b d x : UnitAddCircle) = c a b d x)
    (hadd : ∀ a b d e, ∀ x ∈ U a ∩ U b ∩ U d ∩ U e,
      r b d e x - r a d e x + r a b e x - r a b d x = 0) : IsTrivial₂ U c := by
  obtain ⟨ρ, hρ, hsum⟩ := exists_partition hU hcov
  refine ⟨fun a b x => ((∑ e, ρ e x * r e a b x : ℝ) : UnitAddCircle), fun a b => ?_,
    fun a b d x hx => ?_⟩
  · refine (AddCircle.continuous_mk' 1).comp_continuousOn (continuousOn_finsetSum _ fun e _ =>
      continuousOn_smul_of_tsupport (hU e) ((hU a).inter (hU b)) (ρ e).continuous (hρ e) ?_)
    rw [← inter_assoc]
    exact hr e a b
  · have h : ∑ e, ρ e x * r e b d x - ∑ e, ρ e x * r e a d x + ∑ e, ρ e x * r e a b x =
        r a b d x := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      calc ∑ e, (ρ e x * r e b d x - ρ e x * r e a d x + ρ e x * r e a b x)
          = ∑ e, ρ e x * r a b d x := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rcases eq_or_ne (ρ e x) 0 with h0 | h0
            · simp [h0]
            · have he : x ∈ U e := hρ e (subset_tsupport _ h0)
              linear_combination (-(ρ e x)) * hadd e a b d x ⟨⟨⟨he, hx.1.1⟩, hx.1.2⟩, hx.2⟩
        _ = r a b d x := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [← hrc a b d x hx, ← AddCircle.coe_sub, ← AddCircle.coe_add, h]

/-- **A cocycle in degree one that is close to zero is a coboundary.** -/
theorem isTrivial₁_of_small {z : ι → ι → X → UnitAddCircle} (hz : IsCocycle₁ U z)
    (hs : ∀ a b, ∀ x ∈ U a ∩ U b, ‖z a b x‖ < 1 / 4) : IsTrivial₁ U z := by
  refine isTrivial₁_of_lift hU hcov (fun a b x => UnitAddCircle.nearLift (z a b x))
    (fun a b x hx => ?_) (fun a b x _ => UnitAddCircle.coe_nearLift _) fun a b d x hx => ?_
  · exact ContinuousAt.comp_continuousWithinAt (f := z a b) (g := UnitAddCircle.nearLift)
      (UnitAddCircle.continuousAt_nearLift (by linarith [hs a b x hx])) (hz.1 a b x hx)
  · have h1 := UnitAddCircle.abs_nearLift (z a b x)
    have h2 := UnitAddCircle.abs_nearLift (z b d x)
    have h3 := UnitAddCircle.abs_nearLift (z a d x)
    refine sub_eq_zero.1 (UnitAddCircle.eq_zero_of_coe_eq_zero ?_ ?_)
    · simp [hz.2 a b d x hx]
    · have s1 := hs a b x ⟨hx.1.1, hx.1.2⟩
      have s2 := hs b d x ⟨hx.1.2, hx.2⟩
      have s3 := hs a d x ⟨hx.1.1, hx.2⟩
      have t1 := abs_sub (UnitAddCircle.nearLift (z a b x) + UnitAddCircle.nearLift (z b d x))
        (UnitAddCircle.nearLift (z a d x))
      have t2 := abs_add_le (UnitAddCircle.nearLift (z a b x)) (UnitAddCircle.nearLift (z b d x))
      linarith

/-- **A cocycle in degree two that is close to zero is a coboundary.** -/
theorem isTrivial₂_of_small {c : ι → ι → ι → X → UnitAddCircle} (hc : IsCocycle₂ U c)
    (hs : ∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d, ‖c a b d x‖ < 1 / 4) : IsTrivial₂ U c := by
  refine isTrivial₂_of_lift hU hcov (fun a b d x => UnitAddCircle.nearLift (c a b d x))
    (fun a b d x hx => ?_) (fun a b d x _ => UnitAddCircle.coe_nearLift _) fun a b d e x hx => ?_
  · exact ContinuousAt.comp_continuousWithinAt (f := c a b d) (g := UnitAddCircle.nearLift)
      (UnitAddCircle.continuousAt_nearLift (by linarith [hs a b d x hx])) (hc.1 a b d x hx)
  · have h1 := UnitAddCircle.abs_nearLift (c b d e x)
    have h2 := UnitAddCircle.abs_nearLift (c a d e x)
    have h3 := UnitAddCircle.abs_nearLift (c a b e x)
    have h4 := UnitAddCircle.abs_nearLift (c a b d x)
    refine UnitAddCircle.eq_zero_of_coe_eq_zero ?_ ?_
    · simpa [AddCircle.coe_add, AddCircle.coe_sub] using hc.2 a b d e x hx
    · have s1 := hs b d e x ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩
      have s2 := hs a d e x ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩
      have s3 := hs a b e x ⟨hx.1.1, hx.2⟩
      have s4 := hs a b d x hx.1
      rw [abs_lt]
      constructor <;>
        linarith [abs_le.1 h1.le, abs_le.1 h2.le, abs_le.1 h3.le, abs_le.1 h4.le]

end AngleCocycle
