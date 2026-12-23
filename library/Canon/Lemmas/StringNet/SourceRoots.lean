import Canon.Lemmas.StringNet.Weights
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.PivotalDim
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Square roots of the dimensions, normalised as in the Turaev–Viro state sum

The Turaev–Viro state sum of Balsam and Kirillov is written with a choice of square roots of
the dimensions of the simple objects of a spherical fusion category, fixed once and for all,
such that the root of the unit object is `1` and dual objects have the same root. This file
shows that such a choice exists over an algebraically closed field.

## Main results

* `StringNet.exists_sq_smul_id_eq_dim_and_unit_and_dual`: square roots of the dimensions of the
  classes of simple objects with the value `1` on the class of the unit object and the same
  value on a class and its dual class.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- In a spherical fusion category over an algebraically closed field the dimensions of the
simple objects have square roots that are `1` on the unit object and agree on dual objects. -/
theorem exists_sq_smul_id_eq_dim_and_unit_and_dual :
    ∃ r : SimpleClass C → k, (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i := by
  classical
  have hunit := IsFusion.unit_end (k := k) (C := C)
  -- a square root of every scalar, equal to `1` at `1`
  have hs : ∀ x : k, ∃ y : k, y ^ 2 = x ∧ (x = 1 → y = 1) := fun x => by
    by_cases hx : x = 1
    · exact ⟨1, by rw [hx, one_pow], fun _ => rfl⟩
    · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
      exact ⟨y, hy, fun h => absurd h hx⟩
  choose s hs1 hs2 using hs
  refine ⟨fun i => s (PivotalCategoryB.scalarDim k i.out), fun i => ?_, ?_, fun i => ?_⟩
  · rw [hs1, scalarDim_smul_id]
  · obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    exact hs2 _ ((PivotalCategoryB.scalarDim_eq_of_iso k e).trans
      (PivotalCategoryB.scalarDim_unit k hunit))
  · obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k i (i.outᘁ : C)
    change s (PivotalCategoryB.scalarDim k (SimpleClass.dual k i).out) = _
    rw [PivotalCategoryB.scalarDim_eq_of_iso k e,
      PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit]

end StringNet
