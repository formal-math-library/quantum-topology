import Canon.Lemmas.MainEquivalence.Groups.DerivedLevi
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The index of the root lattice

The roots of a reductive group whose coroots generate the cocharacters of its torus have finite
index in the characters.

## Main results

* `MainEquivalence.finite_quotient_simpleRoots`: the index.
-/

noncomputable section

open HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The roots of a simply connected group have finite index** in the characters. -/
theorem finite_quotient_simpleRoots (h : IsReductive k H) (P : Pinning k H X)
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤) :
    Finite (X ⧸ AddSubgroup.closure P.simpleRoots) := by
  have : Algebra.Smooth k H := h.1
  obtain ⟨ι, _, R, b, _, hb, -⟩ := exists_triangularFrame h P
  have : AddGroup.FG X := Module.Finite.iff_addGroup_fg.1 ‹_›
  refine AddCommGroup.finite_of_fg_isAddTorsion _ fun y => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨n, hn, r, hr, hx⟩ := exists_smul_sub_mem (R := R.flip) x
  have hc (c : X →+ ℤ) : c (n • x - r) = 0 := by
    refine AddSubgroup.closure_induction (p := fun c _ => c (n • x - r) = 0) ?_ rfl
      (fun a b _ _ ha hb => ?_) (fun a _ ha => ?_) (hP ▸ AddSubgroup.mem_top c)
    · rintro c ⟨α, -, hc⟩
      obtain ⟨i, rfl⟩ := hb.range_root.ge hc.1
      rw [← (hb.isCoroot i).unique P.toBorelTorus hc]
      exact hx i
    · rw [AddMonoidHom.add_apply, ha, hb, add_zero]
    · rw [AddMonoidHom.neg_apply, ha, neg_zero]
  have hx' : n • x = r := sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℤ _).1
    fun f => hc f.toAddMonoidHom
  refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, hn, ?_⟩
  refine (QuotientAddGroup.eq_zero_iff (n • x)).2 ?_
  have hs : r ∈ Submodule.span ℤ (R.root '' b.support) := b.span_int_root_support.ge hr
  rwa [hb.image_support, ← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure,
    ← hx'] at hs

end MainEquivalence
