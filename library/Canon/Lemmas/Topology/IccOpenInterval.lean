/-
The open interval inside the closed unit interval.
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The open interval inside the closed unit interval

The set of the points of `Set.Icc (0 : ℝ) 1` other than its two ends, as a subset of that space:
it is connected and dense, and as a space it is the open interval `Set.Ioo (0 : ℝ) 1`. These
facts are used for maps of the closed interval which are embeddings on the open interval.
-/

open Set

namespace Topology

/-- The points of `[0, 1]` strictly between `0` and `1` make up the open interval `(0, 1)`. -/
theorem image_val_setOf_pos_lt_one :
    (Subtype.val : Icc (0 : ℝ) 1 → ℝ) '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1} = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hx
    exact ⟨⟨x, hx.1.le, hx.2.le⟩, hx, rfl⟩

/-- The set of the points of `[0, 1]` strictly between `0` and `1` is connected. -/
theorem isConnected_setOf_pos_lt_one :
    IsConnected {t : Icc (0 : ℝ) 1 | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
  refine ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_val_setOf_pos_lt_one]
  exact isPreconnected_Ioo

/-- The set of the points of `[0, 1]` strictly between `0` and `1` is dense in `[0, 1]`. -/
theorem dense_setOf_pos_lt_one : Dense {t : Icc (0 : ℝ) 1 | 0 < (t : ℝ) ∧ (t : ℝ) < 1} := by
  intro t
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, image_val_setOf_pos_lt_one,
    closure_Ioo zero_ne_one]
  exact t.2

/-- The open interval `(0, 1)` as the space of the points of `[0, 1]` strictly between `0` and
`1`. -/
def homeomorphSetOfPosLtOne :
    Ioo (0 : ℝ) 1 ≃ₜ {t : Icc (0 : ℝ) 1 // 0 < (t : ℝ) ∧ (t : ℝ) < 1} where
  toFun x := ⟨⟨x, x.2.1.le, x.2.2.le⟩, x.2⟩
  invFun t := ⟨t, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

end Topology
