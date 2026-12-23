/-
The slabs of a frame of horizontal push-offs of a singular knot, listed from the top.
-/
import Canon.Lemmas.Vassiliev.PushoffFrame
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# The slabs of a frame of push-offs, listed from the top

In a frame of horizontal push-offs of a singular knot (`Vassiliev.IsPushoffFrame`) every double
point has a closed window of parameters around its first parameter.  The slab of a double point
is the interval of the heights between the heights of the two ends of its window.  Every height
of a slab is the height of a point of the window, and the points of different windows are at
different heights, so the slabs are pairwise disjoint intervals and can be listed from the top
to the bottom.

## Main results

* `Vassiliev.IsPushoffFrame.exists_mem_window_height_eq`: every height of the slab of a double
  point is the height of a point of its closed window.
* `Vassiliev.IsPushoffFrame.exists_ord`: a listing of the double points in which every slab
  lies strictly above the slabs that come later.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Vassiliev

namespace IsPushoffFrame

variable {k : ℕ} {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
  {e : EuclideanSpace ℝ (Fin 3)} {up : Fin k → Bool} {ζ : Fin k → ℝ → ℝ} {δ : ℝ}

/-- Every height between the heights of the two ends of the closed window of a double point is
the height of a point of this window. -/
theorem exists_mem_window_height_eq (hF : IsPushoffFrame κ a b e up ζ δ) (l : Fin k) {y : ℝ}
    (hy : y ∈ Icc (min (κ (a l - δ) 2) (κ (a l + δ) 2))
      (max (κ (a l - δ) 2) (κ (a l + δ) 2))) :
    ∃ t ∈ Icc (a l - δ) (a l + δ), κ t 2 = y := by
  have hcont : Continuous fun t => κ t 2 :=
    ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      hF.sing.1).continuous
  have hle : a l - δ ≤ a l + δ := by linarith [hF.width_pos]
  have h := intermediate_value_uIcc (f := fun t => κ t 2) (a := a l - δ) (b := a l + δ)
    hcont.continuousOn hy
  rwa [uIcc_of_le hle] at h

/-- The slabs of a frame of push-offs, the intervals of the heights of the closed
windows, can be listed from the top. -/
theorem exists_ord (hF : IsPushoffFrame κ a b e up ζ δ) :
    ∃ ord : Fin k → Fin k, Function.Bijective ord ∧ ∀ i j, i < j →
      max (κ (a (ord j) - δ) 2) (κ (a (ord j) + δ) 2) <
        min (κ (a (ord i) - δ) 2) (κ (a (ord i) + δ) 2) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin k),
      σ = Tuple.sort fun l => -min (κ (a l - δ) 2) (κ (a l + δ) 2) := ⟨_, rfl⟩
  have hmono : Monotone ((fun l => -min (κ (a l - δ) 2) (κ (a l + δ) 2)) ∘ σ) :=
    hσ ▸ Tuple.monotone_sort _
  refine ⟨σ, σ.bijective, fun i j hij => ?_⟩
  -- the slab of the later double point starts below the slab of the earlier one
  have hle : min (κ (a (σ j) - δ) 2) (κ (a (σ j) + δ) 2) ≤
      min (κ (a (σ i) - δ) 2) (κ (a (σ i) + δ) 2) := neg_le_neg_iff.1 (hmono hij.le)
  have hne : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
  by_contra hcon
  -- otherwise the bottom of the earlier slab is a height of both windows
  obtain ⟨t, ht, hty⟩ := hF.exists_mem_window_height_eq (σ i)
    (y := min (κ (a (σ i) - δ) 2) (κ (a (σ i) + δ) 2)) ⟨le_rfl, min_le_max⟩
  obtain ⟨t', ht', hty'⟩ := hF.exists_mem_window_height_eq (σ j)
    (y := min (κ (a (σ i) - δ) 2) (κ (a (σ i) + δ) 2)) ⟨hle, not_lt.1 hcon⟩
  exact hF.window_disjoint (σ i) (σ j) hne t ht t' ht' (hty.trans hty'.symm)

end IsPushoffFrame

end Vassiliev

end
