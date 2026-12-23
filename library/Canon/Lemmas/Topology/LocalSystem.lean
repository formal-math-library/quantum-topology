/-
Local systems for a group and principal bundles with discrete structure group.
-/
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Topology.LocalSystem

/-!
# Local systems and quotient coverings

An `H`-local system on a space `X` (`Topology.LocalSystem H X`) is given by local trivialisations
which carry the right action of `H` to right multiplication.  The principal bundles with
discrete structure group of finite gauge theory (`FiniteGauge.PrincipalBundleB H X`) are given
by a projection which is the quotient map of a free and properly discontinuous action.  The two
structures have the same objects: this file gives the two passages and proves that they are
inverse to each other.

## Main results

* `Topology.LocalSystem.isQuotientCoveringMap_proj`: the projection of a local system is a
  quotient covering map for the action of `Hᵐᵒᵖ`.
* `Topology.LocalSystem.toPrincipalBundleB`, `Topology.LocalSystem.ofPrincipalBundleB`,
  `Topology.LocalSystem.equivPrincipalBundleB`: local systems are principal bundles with
  discrete structure group, and conversely, on the same total space with the same action and
  the same projection.
-/

universe u v

namespace Topology

namespace LocalSystem

open MulOpposite

variable {H : Type v} [Group H] {X : Type u} [TopologicalSpace X]

/-- The projection of a local system is the quotient map of a free and properly discontinuous
action of the group, a quotient covering map in the sense of Mathlib. -/
theorem isQuotientCoveringMap_proj (L : LocalSystem H X) :
    IsQuotientCoveringMap L.proj Hᵐᵒᵖ := by
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  have : ContinuousInv H := ⟨continuous_of_discreteTopology⟩
  have h : IsPrincipalBundle Hᵐᵒᵖ L.proj := by
    intro x
    obtain ⟨e, hx, he⟩ := L.exists_trivialization x
    refine ⟨e.transFiberHomeomorph ((Homeomorph.inv H).trans opHomeomorph), hx,
      fun p hp g => ?_⟩
    have hp' : p ∈ e.source := hp
    obtain ⟨hgp, heq⟩ := he p hp' g.unop
    rw [op_unop] at hgp heq
    refine ⟨hgp, ?_⟩
    rw [Bundle.Trivialization.transFiberHomeomorph_apply,
      Bundle.Trivialization.transFiberHomeomorph_apply, heq]
    refine Prod.ext rfl ?_
    change op ((e p).2 * g.unop)⁻¹ = op (e p).2⁻¹ * g⁻¹
    rw [mul_inv_rev, op_mul, op_inv, op_inv, op_unop]
  exact h.isQuotientCoveringMap

/-- A local system, seen as a principal bundle with discrete structure group: the same total
space, with the same action and the same projection. -/
def toPrincipalBundleB (L : LocalSystem H X) : FiniteGauge.PrincipalBundleB H X where
  TotalSpace := L.TotalSpace
  proj := L.proj
  isQuotientCoveringMap := L.isQuotientCoveringMap_proj

/-- A principal bundle with discrete structure group, seen as a local system: the same total
space, with the same action and the same projection. -/
def ofPrincipalBundleB (P : FiniteGauge.PrincipalBundleB H X) : LocalSystem H X where
  TotalSpace := P.TotalSpace
  proj := P.proj
  exists_trivialization := by
    let _ : TopologicalSpace H := ⊥
    have : DiscreteTopology H := ⟨rfl⟩
    have : ContinuousInv H := ⟨continuous_of_discreteTopology⟩
    intro b
    obtain ⟨e, hb, he⟩ := P.isQuotientCoveringMap.isPrincipalBundle b
    refine ⟨e.transFiberHomeomorph (opHomeomorph.symm.trans (Homeomorph.inv H)), hb,
      fun p hp g => ?_⟩
    have hp' : p ∈ e.source := hp
    obtain ⟨hgp, heq⟩ := he p hp' (op g)
    refine ⟨hgp, ?_⟩
    rw [Bundle.Trivialization.transFiberHomeomorph_apply,
      Bundle.Trivialization.transFiberHomeomorph_apply, heq]
    refine Prod.ext rfl ?_
    change (unop ((e p).2 * (op g)⁻¹))⁻¹ = (unop (e p).2)⁻¹ * g
    rw [unop_mul, unop_inv, unop_op, mul_inv_rev, inv_inv]

/-- The principal bundle of the local system of a principal bundle `P` with discrete structure group
is `P`. -/
@[simp]
theorem toPrincipalBundleB_ofPrincipalBundleB (P : FiniteGauge.PrincipalBundleB H X) :
    (ofPrincipalBundleB P).toPrincipalBundleB = P :=
  rfl

/-- The local system of the principal bundle of a local system `L` is `L`. -/
@[simp]
theorem ofPrincipalBundleB_toPrincipalBundleB (L : LocalSystem H X) :
    ofPrincipalBundleB L.toPrincipalBundleB = L :=
  rfl

variable (H X) in
/-- The `H`-local systems on `X` are the principal `H`-bundles over `X` with discrete structure
group. -/
def equivPrincipalBundleB : LocalSystem H X ≃ FiniteGauge.PrincipalBundleB H X where
  toFun := toPrincipalBundleB
  invFun := ofPrincipalBundleB
  left_inv := ofPrincipalBundleB_toPrincipalBundleB
  right_inv := toPrincipalBundleB_ofPrincipalBundleB

end LocalSystem

end Topology
