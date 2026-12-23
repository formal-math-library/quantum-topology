/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Framing

/-!
# The framing along arcs and coupons between them

A coupon with one arc on each base continues these arcs by its middle line.

## Main definitions

* `Supplements.GraphHQFT.threading`: the framing of the arcs and of the middle lines of some
  coupons.

## Main results

* `Supplements.GraphHQFT.threading_arc`, `threading_coupon`: it has one direction at every point.
-/

open Set Topology Filter Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT (RibbonGraph velocity joint)
open FieldTheoryResults.SurgeryHQFT (box)

variable {V : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {B : Set (Fin Γ.coupons)}
  {r : Fin Γ.arcs} {c : Fin Γ.coupons} {t t' : ℝ}

/-- The tangent vectors at `w` in the direction of the framing of an arc through `w`, or of a coupon
in `B` whose middle line runs through `w`. -/
def threading (Γ : RibbonGraph V) (B : Set (Fin Γ.coupons)) (w : V.W) :
    Set (EuclideanSpace ℝ (Fin (2 + 1))) :=
  framing Γ w ∪ {v | v ≠ 0 ∧ ∃ c ∈ B, ∃ t ∈ Icc (0 : ℝ) 1, Γ.coupon c (1 / 2, t, 0) = w ∧
    SameRay ℝ (velocity fun z => Γ.coupon c (1 / 2, t, z)) v}

/-- Where an arc ends on the middle line of a coupon, both have the same framing. -/
theorem velocity_arc_eq_coupon (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : Γ.arc r (1 / 2, t, 0) = Γ.coupon c (1 / 2, t', 0)) :
    (velocity fun z => Γ.arc r (1 / 2, t, z)) = velocity fun z => Γ.coupon c (1 / 2, t', z) := by
  obtain ⟨e, top, hl, rfl⟩ := Γ.arc_coupon r c _ (mem_box ht) _ (mem_box ht') h
  obtain ⟨i, hi⟩ := List.get_of_mem hl
  have hz : ∀ z ∈ Icc (-1 : ℝ) 1, Γ.arc r (1 / 2, level e, z) =
      Γ.coupon c (joint (Γ.legs c top).length i e top (1 / 2) 0 z) := fun z hz => by
    have h := Γ.arc_level c top i (s := 1 / 2) (by norm_num) hz
    rwa [hi] at h
  have h₀ : joint (Γ.legs c top).length i e top (1 / 2) 0 0 = (1 / 2, t', 0) :=
    Γ.injOn_thick (.inr c) (RibbonGraph.joint_mem i e top (by norm_num) (by norm_num))
      (mem_box ht') ((hz 0 (by norm_num)).symm.trans h)
  have h₁ : ∀ z, joint (Γ.legs c top).length i e top (1 / 2) 0 z = (1 / 2, t', z) := fun z => by
    unfold joint at h₀ ⊢
    split_ifs at h₀ ⊢ <;> simpa using h₀
  have h₂ : (fun z => Γ.arc r (1 / 2, level e, z)) =ᶠ[𝓝 0] fun z => Γ.coupon c (1 / 2, t', z) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with z h
    rw [hz z h, h₁]
  exact congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) h₂.mfderiv_eq

theorem threading_arc (ht : t ∈ Icc (0 : ℝ) 1) : threading Γ B (Γ.arc r (1 / 2, t, 0)) =
    {v | v ≠ 0 ∧ SameRay ℝ (velocity fun z => Γ.arc r (1 / 2, t, z)) v} := by
  ext v
  refine ⟨?_, fun h => .inl ((mem_framing_arc ht).2 h)⟩
  rintro (h | ⟨hv, c, -, t', ht', h, hr⟩)
  · exact (mem_framing_arc ht).1 h
  · exact ⟨hv, velocity_arc_eq_coupon ht ht' h.symm ▸ hr⟩

theorem threading_coupon (hc : c ∈ B) (ht : t ∈ Icc (0 : ℝ) 1) :
    threading Γ B (Γ.coupon c (1 / 2, t, 0)) =
      {v | v ≠ 0 ∧ SameRay ℝ (velocity fun z => Γ.coupon c (1 / 2, t, z)) v} := by
  ext v
  refine ⟨?_, fun h => .inr ⟨h.1, c, hc, t, ht, rfl, h.2⟩⟩
  rintro (⟨hv, r, t', ht', h, hr⟩ | ⟨hv, c', -, t', ht', h, hr⟩)
  · exact ⟨hv, velocity_arc_eq_coupon ht' ht h ▸ hr⟩
  obtain rfl : c' = c := by_contra fun hn => disjoint_left.1 (Γ.coupon_disjoint _ _ hn)
    (mem_image_of_mem _ (mem_box ht')) (h ▸ mem_image_of_mem _ (mem_box ht))
  obtain rfl : t' = t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    (Γ.injOn_thick (.inr c') (mem_box ht') (mem_box ht) h)
  exact ⟨hv, hr⟩

end Supplements.GraphHQFT
