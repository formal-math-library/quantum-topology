import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The saturation of a sublattice

The vectors of which a multiple lies in a sublattice form its saturation. Linear forms extend from
the saturation to the whole lattice.

## Main definitions

* `MainEquivalence.saturation`: the saturation.

## Main results

* `MainEquivalence.surjective_dualMap_saturation`: linear forms extend.
-/

open Module

namespace MainEquivalence

variable {Y : Type*} [AddCommGroup Y] (L : Submodule ℤ Y)

/-- The saturation of a sublattice. -/
def saturation : Submodule ℤ Y := (Submodule.torsion ℤ (Y ⧸ L)).comap L.mkQ

variable {L}

/-- A vector lies in the saturation if and only if a multiple lies in the sublattice. -/
theorem mem_saturation {y : Y} : y ∈ saturation L ↔ ∃ n ≠ (0 : ℤ), n • y ∈ L := by
  rw [saturation, Submodule.mem_comap, Submodule.mem_torsion_iff]
  refine ⟨fun ⟨n, hn⟩ => ⟨n, nonZeroDivisors.ne_zero n.2, ?_⟩, fun ⟨n, hn, h⟩ =>
    ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩⟩
  · exact (Submodule.Quotient.mk_eq_zero L).1 hn
  · exact (Submodule.Quotient.mk_eq_zero L).2 h

/-- Linear forms extend from the saturation of a sublattice to the whole lattice. -/
theorem surjective_dualMap_saturation [Module.Finite ℤ Y] :
    Function.Surjective (saturation L).subtype.dualMap := fun g => by
  have : IsTorsionFree ℤ (Y ⧸ saturation L) := by
    refine Submodule.isTorsionFree_iff_torsion_eq_bot.2 (eq_bot_iff.2 fun y hy => ?_)
    obtain ⟨y, rfl⟩ := (saturation L).mkQ_surjective y
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).1 hy
    obtain ⟨m, hm, h⟩ := mem_saturation.1 ((Submodule.Quotient.mk_eq_zero (saturation L)).1 hn)
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_saturation.2
      ⟨m * n, mul_ne_zero hm (nonZeroDivisors.ne_zero n.2), ?_⟩)
    rw [mul_smul]
    exact h
  obtain ⟨s, hs⟩ := projective_lifting_property (saturation L).mkQ .id (saturation L).mkQ_surjective
  let r : Y →ₗ[ℤ] saturation L := (LinearMap.id - s ∘ₗ (saturation L).mkQ).codRestrict _ fun y =>
    (Submodule.Quotient.mk_eq_zero _).1 ((map_sub (saturation L).mkQ _ _).trans
      (sub_eq_zero.2 (DFunLike.congr_fun hs _).symm))
  refine ⟨g ∘ₗ r, LinearMap.ext fun y => congrArg g (Subtype.ext ?_)⟩
  have h : (saturation L).mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).2 y.2
  exact (congrArg (fun z => y.1 - s z) h).trans (by rw [map_zero, sub_zero])

end MainEquivalence
