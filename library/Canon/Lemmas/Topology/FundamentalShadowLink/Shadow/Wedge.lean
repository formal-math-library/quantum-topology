/-
Coordinates of a thick block without one of the barycentric coordinates.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Thickening
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Wedges

The wedge consists of three numbers and a height that is at most each of them in absolute value.  It
is a half space of dimension four.  A thick block becomes a part of the wedge when one of its four
barycentric coordinates is left out.

## Main definitions

* `FundamentalShadowLink.Wedge`, `FundamentalShadowLink.Wedge.toHalfSpace`.
* `FundamentalShadowLink.Wedge.toThick`: the point of a thick block with given other coordinates.
-/

noncomputable section

open Set Topology
open Checks.ShadowLinkBlocks

namespace FundamentalShadowLink

/-- Adding a number to all coordinates adds it to the least one. -/
theorem low_add {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (c : ℝ) :
    low (fun k => x k + c) = low x + c := by
  obtain ⟨i, hi⟩ := exists_low_eq x
  exact le_antisymm ((low_le _ i).trans_eq (by rw [hi]))
    (le_low_iff.2 fun k => add_le_add_left (low_le x k) c)

/-- Three numbers and a height, in absolute value at most each of them. -/
def Wedge : Type := {m : (Fin 3 → ℝ) × ℝ // ∀ k, |m.2| ≤ m.1 k}

instance : TopologicalSpace Wedge := inferInstanceAs (TopologicalSpace {_m : (Fin 3 → ℝ) × ℝ // _})

namespace Wedge

/-- The sum of the three numbers. -/
def sum (m : Wedge) : ℝ := ∑ k, m.1.1 k

/-- The sum is continuous. -/
theorem continuous_sum : Continuous sum :=
  continuous_finsetSum _ fun k _ =>
    (continuous_apply k).comp (continuous_fst.comp continuous_subtype_val)

/-- The three numbers are continuous. -/
theorem continuous_coord (k : Fin 3) : Continuous fun m : Wedge => m.1.1 k :=
  (continuous_apply k).comp (continuous_fst.comp continuous_subtype_val)

/-- The height is continuous. -/
theorem continuous_height : Continuous fun m : Wedge => m.1.2 :=
  continuous_snd.comp continuous_subtype_val

/-- Multiplication with a number that is not negative. -/
def scale {c : ℝ} (hc : 0 ≤ c) (m : Wedge) : Wedge :=
  ⟨(fun k => c * m.1.1 k, c * m.1.2), fun k => by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (m.2 k) hc⟩

/-- The sum is homogeneous. -/
theorem sum_scale {c : ℝ} (hc : 0 ≤ c) (m : Wedge) : (m.scale hc).sum = c * m.sum :=
  (Finset.mul_sum _ _ _).symm

/-- The wedge is a half space: its boundary consists of the points whose height is in absolute
value one of the three numbers. -/
def toHalfSpace : Wedge ≃ₜ EuclideanHalfSpace 4 where
  toFun m := ⟨WithLp.toLp 2 ![low m.1.1 - |m.1.2|, m.1.1 0 - m.1.1 2, m.1.1 1 - m.1.1 2, m.1.2],
    sub_nonneg.2 (le_low_iff.2 m.2)⟩
  invFun y := ⟨(fun k => y.1 0 + |y.1 3| + (![y.1 1, y.1 2, 0] k - low ![y.1 1, y.1 2, 0]), y.1 3),
    fun k => by
      have h := low_le ![y.1 1, y.1 2, 0] k
      have h0 : 0 ≤ y.1 0 := y.2
      dsimp only
      linarith⟩
  left_inv m := by
    obtain ⟨⟨r, t⟩, hm⟩ := m
    have h := low_add ![r 0 - r 2, r 1 - r 2, 0] (r 2)
    have h' : (fun k => ![r 0 - r 2, r 1 - r 2, 0] k + r 2) = r := by
      ext k; fin_cases k <;> simp
    rw [h'] at h
    refine Subtype.ext (Prod.ext (funext fun k => ?_) rfl)
    have hk := congrFun h' k
    show low r - |t| + |t| + (![r 0 - r 2, r 1 - r 2, 0] k - low ![r 0 - r 2, r 1 - r 2, 0]) = r k
    linarith
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    have h := low_add ![y 1, y 2, 0] (y 0 + |y 3| - low ![y 1, y 2, 0])
    have h' : (fun k => ![y 1, y 2, 0] k + (y 0 + |y 3| - low ![y 1, y 2, 0])) =
        fun k => y 0 + |y 3| + (![y 1, y 2, 0] k - low ![y 1, y 2, 0]) := by ext k; ring
    rw [h'] at h
    refine Subtype.ext (PiLp.ext fun k => ?_)
    fin_cases k
    · show low (fun k => y 0 + |y 3| + (![y 1, y 2, 0] k - low ![y 1, y 2, 0])) - |y 3| = y 0
      rw [h]; ring
    · simp
    · simp
    · simp
  continuous_toFun := by
    have h1 : Continuous fun m : Wedge => low m.1.1 :=
      continuous_low.comp (continuous_fst.comp continuous_subtype_val)
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k
    · exact h1.sub continuous_height.abs
    · exact (continuous_coord 0).sub (continuous_coord 2)
    · exact (continuous_coord 1).sub (continuous_coord 2)
    · exact continuous_height
  continuous_invFun := by
    have h (j : Fin 4) : Continuous fun y : EuclideanHalfSpace 4 => y.1 j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
    have h1 : Continuous fun y : EuclideanHalfSpace 4 => ![y.1 1, y.1 2, 0] := by
      refine continuous_pi fun k => ?_
      fin_cases k
      exacts [h 1, h 2, continuous_const]
    exact Continuous.subtype_mk ((continuous_pi fun k => ((h 0).add (h 3).abs).add
      (((continuous_apply k).comp h1).sub (continuous_low.comp h1))).prodMk (h 3)) _

/-- The boundary of the half space. -/
theorem toHalfSpace_zero (m : Wedge) : (toHalfSpace m).1 0 = low m.1.1 - |m.1.2| := rfl

/-- The points of the wedge that are points of a thick block without one coordinate. -/
structure IsSide (m : Wedge) : Prop where
  /-- The coordinate left out is at most `2 / 3`. -/
  le_sum : 1 / 3 ≤ m.sum
  /-- The coordinate left out bounds the height. -/
  abs_le : |m.1.2| ≤ 1 - m.sum
  /-- The other coordinates are at most `2 / 3`. -/
  le_two_thirds : ∀ k, m.1.1 k ≤ 2 / 3

/-- The point of the wedge with the coordinates of a point of a thick block but the `i`th. -/
def ofThick (i : Fin 4) (x : ThickBlock) : Wedge :=
  ⟨(fun k => x.1.1.1 (i.succAbove k), x.1.2), fun _ => x.2 _⟩

/-- The sum of the other coordinates. -/
theorem sum_ofThick (i : Fin 4) (x : ThickBlock) : (ofThick i x).sum = 1 - x.1.1.1 i := by
  have h := x.1.1.2.2
  rw [Fin.sum_univ_succAbove _ i] at h
  exact eq_sub_of_add_eq' h

/-- Leaving out a coordinate is continuous. -/
theorem continuous_ofThick (i : Fin 4) : Continuous (ofThick i) :=
  Continuous.subtype_mk ((continuous_pi fun _ => (FundamentalShadowLink.continuous_coord _).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _

/-- A thick block is a part of the wedge. -/
def sideHomeo (i : Fin 4) : ThickBlock ≃ₜ {m : Wedge // m.IsSide} where
  toFun x := ⟨ofThick i x, by
    refine ⟨?_, ?_, fun k => (x.1.1.2.1 _).2⟩
    · rw [sum_ofThick]
      linarith [(x.1.1.2.1 i).2]
    · rw [sum_ofThick, sub_sub_cancel]
      exact x.2 i⟩
  invFun m := ⟨(⟨i.insertNth (1 - m.1.sum) m.1.1.1, by
      have h0 := abs_nonneg m.1.1.2
      refine ⟨i.forall_iff_succAbove.2 ⟨?_, fun k => ?_⟩, ?_⟩
      · rw [Fin.insertNth_apply_same]
        exact ⟨h0.trans m.2.abs_le, by linarith [m.2.le_sum]⟩
      · rw [Fin.insertNth_apply_succAbove]
        exact ⟨h0.trans (m.1.2 k), m.2.le_two_thirds k⟩
      · rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
        simp only [Fin.insertNth_apply_succAbove, sum]
        ring⟩, m.1.1.2), i.forall_iff_succAbove.2 ⟨by
      show |m.1.1.2| ≤ Fin.insertNth (α := fun _ => ℝ) i (1 - m.1.sum) m.1.1.1 i
      rw [Fin.insertNth_apply_same]
      exact m.2.abs_le, fun k => by
      show |m.1.1.2| ≤ Fin.insertNth (α := fun _ => ℝ) i (1 - m.1.sum) m.1.1.1 (i.succAbove k)
      rw [Fin.insertNth_apply_succAbove]
      exact m.1.2 k⟩⟩
  left_inv x := by
    refine Subtype.ext (Prod.ext (Subtype.ext (funext (i.forall_iff_succAbove.2
      ⟨?_, fun k => ?_⟩))) rfl)
    · show Fin.insertNth (α := fun _ => ℝ) i (1 - (ofThick i x).sum) (ofThick i x).1.1 i = _
      rw [Fin.insertNth_apply_same, sum_ofThick, sub_sub_cancel]
    · show Fin.insertNth (α := fun _ => ℝ) i (1 - (ofThick i x).sum) (ofThick i x).1.1 (i.succAbove k) = _
      rw [Fin.insertNth_apply_succAbove]
      rfl
  right_inv m := Subtype.ext (Subtype.ext (Prod.ext (funext fun k =>
    Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i _ _ k) rfl))
  continuous_toFun := (continuous_ofThick i).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun m : {m : Wedge // m.IsSide} =>
        Fin.insertNth (α := fun _ => ℝ) i (1 - m.1.sum) m.1.1.1 :=
      Continuous.finInsertNth i (continuous_const.sub (continuous_sum.comp continuous_subtype_val))
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    exact Continuous.subtype_mk ((h.subtype_mk _).prodMk
      (continuous_height.comp continuous_subtype_val)) _

end Wedge

end FundamentalShadowLink
