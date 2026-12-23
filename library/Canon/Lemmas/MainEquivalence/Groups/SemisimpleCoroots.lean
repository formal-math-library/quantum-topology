import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Groups.Sublattice
import Canon.Lemmas.MainEquivalence.Separated.ProperAttractor
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The coroots of a semisimple group

The simple coroots of a semisimple group span a subgroup of finite index in the cocharacters of its
maximal torus: a cocharacter has a multiple that differs from a sum of coroots by one on which all
roots vanish.

## Main results

* `SatakeTheory.MainEquivalence.finiteIndex_closure_isCoroot`
-/

universe u

open HopfAlgebra SatakeTheory.Parabolic

namespace SatakeTheory.MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [LieAlgebra.IsKilling k (PointDerivation k H)]

/-- **The coroots of a semisimple group** have finite index in the cocharacters. -/
theorem finiteIndex_closure_isCoroot (hH : IsReductive k H) (P : BorelTorus k H Λ) :
    (AddSubgroup.closure {c | ∃ β ∈ P.simpleRoots, P.IsCoroot β c}).FiniteIndex := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, -, -, -, -, hev, -, -, -, hb, -⟩ := P.exists_cellDatum hH
  set S := AddSubgroup.closure {c | ∃ β ∈ P.simpleRoots, P.IsCoroot β c}
  have hS : Submodule.span ℤ (Set.range D.P.coroot) ≤ S.toIntSubmodule := by
    refine b.span_int_coroot_support.ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    refine AddSubgroup.subset_closure ⟨D.P.root i, hb.image_support ▸ ⟨i, hi, rfl⟩, ?_⟩
    convert hb.isCoroot i
    exact AddMonoidHom.ext fun x => (hev x _).symm
  have hS' (y : Λ →+ ℤ) : ∃ n ≠ (0 : ℤ), n • y ∈ S := by
    obtain ⟨n, hn, c, hc, h⟩ := MainEquivalence.exists_smul_sub_mem (R := D.P) y
    have h₀ : n • y - c = 0 := by
      refine MainEquivalence.eq_zero_of_attractorIdeal_eq_bot hH P
        (((attractorIdeal_eq_iff F _ 0).2 fun i => ?_).trans (by simp [attractorIdeal]))
      rw [← hev]
      exact iff_of_true (h i).ge le_rfl
    exact ⟨n, hn, sub_eq_zero.1 h₀ ▸ hS hc⟩
  have : AddGroup.FG (Λ →+ ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  have : Finite ((Λ →+ ℤ) ⧸ S) := AddCommGroup.finite_of_fg_isAddTorsion _ <|
    isAddTorsion_iff_isTorsion_int.2 fun {y} => y.induction_on fun y =>
      let ⟨n, hn, hy⟩ := hS' y
      ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, (QuotientAddGroup.eq_zero_iff _).2 hy⟩
  exact AddSubgroup.finiteIndex_of_finite_quotient

end SatakeTheory.MainEquivalence
