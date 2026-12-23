/-
Multiples of a set by the units of a field, as a basis of a filter.
-/
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Order.Filter.Bases.Basic

/-!
# Multiples of a set by the units of a field

The multiples `a • S` of a set `S` by the units `a` of a field `k` are its multiples by the
non-zero elements of `k`; so they form a basis of a filter when indexed by the group `kˣ` exactly
when they do so when indexed by the elements `a ≠ 0` of `k`.
-/

open Pointwise

/-- The sets `a • S`, `a` a unit of the field `k`, form a basis of the filter `l` exactly when the
sets `a • S`, `a ≠ 0` in `k`, do. -/
theorem Filter.hasBasis_units_smul_iff {k R : Type*} [DivisionRing k] [SMul k R] {l : Filter R}
    {S : Set R} :
    l.HasBasis (fun _ : kˣ => True) (fun a => (a : k) • S) ↔
      l.HasBasis (fun a : k => a ≠ 0) fun a => a • S :=
  ⟨fun h => h.to_hasBasis (fun a _ => ⟨a, a.ne_zero, subset_rfl⟩)
      fun a ha => ⟨Units.mk0 a ha, trivial, subset_rfl⟩,
    fun h => h.to_hasBasis (fun a ha => ⟨Units.mk0 a ha, trivial, subset_rfl⟩)
      fun a _ => ⟨a, a.ne_zero, subset_rfl⟩⟩
