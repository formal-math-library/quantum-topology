import Canon.Lemmas.SurfaceSubgroups.Pocset.Action
import Canon.Lemmas.SurfaceSubgroups.Pocset.Contractible
import Canon.Lemmas.SurfaceSubgroups.Pocset.NonpositivelyCurved
import Canon.Lemmas.Topology.CubeComplex.Combinatorial
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Cubical actions on CAT(0) complexes from pocsets

The dual complex of a pocset of bounded dimension is a CAT(0) cube complex on which the group
acts cubically. A free action is properly discontinuous, and finitely many orbits of maximal
crossing families make the orbit space compact.

## Main results

* `SurfaceSubgroups.Pocset.isCATZero`: the dual complex is CAT(0).
* `SurfaceSubgroups.Pocset.isCubicalAction`: the action is cubical.
* `SurfaceSubgroups.Pocset.properlyDiscontinuousSMul`: free actions are properly discontinuous.
* `SurfaceSubgroups.Pocset.compactSpace_quotient`: the orbit space is compact.
-/

universe u v

open Set
open scoped Pointwise

namespace SurfaceSubgroups.Pocset

variable {P : Type u} [PartialOrder P] [Compl P] [IsPocset P] {o : Base P} (hb : Bounded o)
  {G : Type v} [Group G] [MulAction G P] [hG : IsBaseAction G o]

/-- The dual complex of a pocset is a CAT(0) cube complex. -/
theorem isCATZero : (complex o hb).IsCATZero :=
  haveI := Point.contractibleSpace (o := o)
  ⟨inferInstance, isNonpositivelyCurved hb⟩

/-- The action on the dual complex is cubical. -/
theorem isCubicalAction : (complex o hb).IsCubicalAction G :=
  fun g _ c => exists_cell_smul g c

/-- A free action on the dual complex is cancellative. -/
theorem isCancelSMul (hfree : ∀ g : G, g ≠ 1 → ∀ p : Point o, g • p ≠ p) :
    IsCancelSMul G (Point o) where
  right_cancel' g h p he := by
    by_contra hne
    refine hfree (h⁻¹ * g) (fun e => hne (inv_mul_eq_one.1 e).symm) p ?_
    rw [mul_smul, he, inv_smul_smul]

include hb in
/-- A free action on the dual complex is properly discontinuous. -/
theorem properlyDiscontinuousSMul (hfree : ∀ g : G, g ≠ 1 → ∀ p : Point o, g • p ≠ p) :
    ProperlyDiscontinuousSMul G (Point o) :=
  (isCubicalAction hb).properlyDiscontinuousSMul_iff.2 fun p =>
    (Set.finite_singleton (1 : G)).subset fun g hg => by
      by_contra hne
      exact hfree g hne p hg

/-- With bounded dimension and finitely many orbits of maximal crossing families the orbit space
of the dual complex is compact. -/
theorem compactSpace_quotient (hb : Bounded o)
    (hfin : ∃ 𝒯 : Set (Set P), 𝒯.Finite ∧ ∀ T : Set P, IsMaxCrossing T → ∃ g : G, g • T ∈ 𝒯) :
    CompactSpace (MulAction.orbitRel.Quotient G (Point o)) := by
  obtain ⟨K, hK, hcov⟩ := exists_isCompact_iUnion_smul hb hfin
  refine ⟨?_⟩
  have : (Quotient.mk'' '' K : Set (MulAction.orbitRel.Quotient G (Point o))) = univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨p, rfl⟩ := Quotient.mk''_surjective x
    obtain ⟨g, q, hq, rfl⟩ := Set.mem_iUnion.1 (hcov.ge (mem_univ p))
    exact ⟨q, hq, (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g⁻¹, inv_smul_smul g q⟩))⟩
  rw [← this]
  exact hK.image continuous_quotient_mk'

end SurfaceSubgroups.Pocset
