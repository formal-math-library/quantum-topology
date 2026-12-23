import Canon.Lemmas.Quasicategory.TwoPointCore
import Canon.Lemmas.Topology.BarCells

/-!
# Two points of `BAut` of the core with two points

In the classifying space of the self-homotopy-equivalences of the realisation of
`SSet.twoPointCore`, the base point and the middle `swapEdgeMid` of the edge of the swap are
told apart by the continuous weight of `sepReal`, which takes no value in between on the two:
a set made of these two points is not preconnected. The same holds for the base point and the
middle of the edge of `-1` in the classifying space of the units of the integers.
-/

noncomputable section

open Monoid Monoid.classifyingSpace Monoid.BarSimplex

namespace SSet.twoPointCore

/-- The middle of the edge of the swap in `BAut` of the core with two points. -/
def swapEdgeMid :
    Monoid.classifyingSpace (ContinuousMap.HomotopyAut (SSet.toTop.obj SSet.twoPointCore)) :=
  cell (single swapAut) mid

/-- The weight of `sepReal` vanishes at the base point. -/
theorem weight_sepReal_base : weight sepReal base = 0 :=
  (weight_base _).trans sepReal_one

/-- The weight of `sepReal` is `1 / 2` at the middle of the edge of the swap. -/
theorem weight_sepReal_swapEdgeMid : weight sepReal swapEdgeMid = 1 / 2 := by
  refine (weight_cell_single_mid _ _).trans ?_
  rw [sepReal_one, sepReal_swapAut]
  norm_num

/-- The middle of the edge of the swap is not the base point. -/
theorem swapEdgeMid_ne_base : swapEdgeMid ≠ base := fun h => by
  have h' := congrArg (weight sepReal) h
  rw [weight_sepReal_base, weight_sepReal_swapEdgeMid] at h'
  norm_num at h'

/-- A set that consists of the base point and the middle of the edge of the swap is not
preconnected. -/
theorem not_isPreconnected_pair
    {s : Set (Monoid.classifyingSpace
      (ContinuousMap.HomotopyAut (SSet.toTop.obj SSet.twoPointCore)))}
    (h0 : base ∈ s) (h1 : swapEdgeMid ∈ s) (hs : ∀ p ∈ s, p = base ∨ p = swapEdgeMid) :
    ¬ IsPreconnected s := fun h => by
  have hi := h.image (weight sepReal) (weight sepReal).continuous.continuousOn
  obtain ⟨p, hp, hw⟩ := hi.Icc_subset ⟨base, h0, weight_sepReal_base⟩
    ⟨swapEdgeMid, h1, weight_sepReal_swapEdgeMid⟩
    (show (1 / 4 : ℝ) ∈ Set.Icc 0 (1 / 2) from ⟨by norm_num, by norm_num⟩)
  rcases hs p hp with rfl | rfl
  · rw [weight_sepReal_base] at hw
    norm_num at hw
  · rw [weight_sepReal_swapEdgeMid] at hw
    norm_num at hw

end SSet.twoPointCore

namespace Int

/-- The inclusion of the units of the integers in the real line. -/
def unitsReal : C(ℤˣ, ℝ) :=
  ⟨fun u => ((u : ℤ) : ℝ), continuous_of_discreteTopology⟩

/-- The middle of the edge of `-1` in the classifying space of the units of the integers. -/
def unitsEdgeMid : Monoid.classifyingSpace ℤˣ :=
  cell (single (-1)) mid

/-- The weight of `unitsReal` is `1` at the base point. -/
theorem weight_unitsReal_base : weight unitsReal (base : Monoid.classifyingSpace ℤˣ) = 1 := by
  refine (weight_base _).trans ?_
  simp [unitsReal]

/-- The weight of `unitsReal` vanishes at the middle of the edge of `-1`. -/
theorem weight_unitsReal_unitsEdgeMid : weight unitsReal unitsEdgeMid = 0 := by
  refine (weight_cell_single_mid _ _).trans ?_
  simp [unitsReal]

/-- The classifying space of the units of the integers is not a point. -/
theorem unitsEdgeMid_ne_base : unitsEdgeMid ≠ base := fun h => by
  have h' := congrArg (weight unitsReal) h
  rw [weight_unitsReal_base, weight_unitsReal_unitsEdgeMid] at h'
  norm_num at h'

end Int

end
