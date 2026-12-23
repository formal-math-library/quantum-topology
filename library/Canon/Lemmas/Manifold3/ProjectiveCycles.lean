/-
The singular one-cycles of real projective three-space bound after multiplication.
-/
import Canon.Lemmas.Manifold3.ProjectiveLinking
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# One-cycles of real projective three-space

The first integral homology group of real projective three-space, the quotient of the unit
quaternions by the subgroup `{1, -1}`, is finite.  So a nonzero multiple of every singular
`1`-cycle, as a finite integral combination of singular simplices, is a boundary.

## Main results

* `AlgebraicTopology.exists_boundary_eq_zsmul_of_finite_homology`: in a space whose integral
  singular homology of degree `d` is finite, a nonzero multiple of every singular `d`-cycle is
  a boundary.
* `Manifold3.SphereQuotient.exists_boundary_eq_zsmul_signSubgroup`: the case of the `1`-cycles
  of real projective three-space.
-/

open CategoryTheory

namespace AlgebraicTopology

/-- **Finite homology makes multiples of cycles bound.**  If the integral singular homology of
a space, as Mathlib defines it, is finite in degree `d`, then a nonzero multiple of every
singular cycle of degree `d`, as a finite combination of singular simplices, is a boundary. -/
theorem exists_boundary_eq_zsmul_of_finite_homology {X : Type} [TopologicalSpace X] (d : ℕ)
    (h : Finite ((singularChainComplexB ℤ X).homology d)) {c : singularChain X d}
    (hc : singularChainBoundary X d c = 0) :
    ∃ (n : ℤ) (b : singularChain X (d + 1)), n ≠ 0 ∧
      singularChainBoundary X (d + 1) b = n • c := by
  have hN : Nat.card ((singularChainComplexB ℤ X).homology d) ≠ 0 := Nat.card_pos.ne'
  have hcyc := isCycle_singularChainLinearEquivFinsupp_symm c hc
  have hzero : singularChainBoundary X d (0 : singularChain X d) = 0 := map_zero _
  have hmul : singularChainBoundary X d
      ((Nat.card ((singularChainComplexB ℤ X).homology d) : ℤ) • c) = 0 := by
    rw [map_zsmul, hc, smul_zero]
  have hclass : cycleClass ℤ (singularChainComplexB ℤ X) d
      ((singularChainLinearEquivFinsupp ℤ X d).symm
        ((Nat.card ((singularChainComplexB ℤ X).homology d) : ℤ) • c)) =
      cycleClass ℤ (singularChainComplexB ℤ X) d
        ((singularChainLinearEquivFinsupp ℤ X d).symm 0) := by
    rw [map_zero, cycleClass_zero, map_zsmul, ← Int.cast_smul_eq_zsmul ℤ, Int.cast_id,
      cycleClass_smul ℤ d _ _ hcyc, Nat.cast_smul_eq_nsmul ℤ]
    exact card_nsmul_eq_zero'
  obtain ⟨b, hb⟩ := (cycleClass_symm_eq_iff _ _ hmul hzero).1 hclass
  exact ⟨_, b, Nat.cast_ne_zero.2 hN, by rw [hb, sub_zero]⟩

end AlgebraicTopology

namespace Manifold3

open AlgebraicTopology

/-- A nonzero multiple of every singular `1`-cycle of real projective three-space bounds. -/
theorem SphereQuotient.exists_boundary_eq_zsmul_signSubgroup
    {c : singularChain (SphereQuotient Quaternion.signSubgroup) 1}
    (hc : singularChainBoundary (SphereQuotient Quaternion.signSubgroup) 1 c = 0) :
    ∃ (n : ℤ) (d : singularChain (SphereQuotient Quaternion.signSubgroup) 2), n ≠ 0 ∧
      singularChainBoundary (SphereQuotient Quaternion.signSubgroup) 2 d = n • c :=
  exists_boundary_eq_zsmul_of_finite_homology 1 finite_homology_one_projective hc

end Manifold3
