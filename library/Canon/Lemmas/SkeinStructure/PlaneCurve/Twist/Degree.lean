/-
The degree of the symmetric function of an operator.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Integral
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.BlockProd
import Canon.Lemmas.SkeinStructure.SchurDegree
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Degrees

The sizes of the Jordan blocks of an operator add up to the dimension, so a product over its
blocks of functions of the sizes as degrees has the dimension as degree.  Hence the symmetric
function of an operator with a covector is homogeneous of that degree.

## Main results

* `SkeinStructure.PlaneCurve.sum_blockSizes`
* `SkeinStructure.PlaneCurve.isWeightedHomogeneous_omega`
-/

open Set Module MvPolynomial
open SymmetricFunction (complete partWeight)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The blocks at `c` up to size `N`, and the longer ones cut at `N`, fill `ker (a - c) ^ N`. -/
theorem sum_blockSizes_add (a : End ℂ V) (c : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, k * (blocksAtLeast a c k - blocksAtLeast a c (k + 1))) +
      N * blocksAtLeast a c (N + 1) = finrank ℂ (LinearMap.ker ((a - c • 1) ^ N)) := by
  induction N with
  | zero => rw [pow_zero, End.one_eq_id, LinearMap.ker_id, finrank_bot]; simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_assoc, ← mul_add,
      Nat.sub_add_cancel (blocksAtLeast_succ_le a c (by omega)), Nat.add_one_mul]
    have hmono : finrank ℂ (LinearMap.ker ((a - c • 1) ^ N)) ≤
        finrank ℂ (LinearMap.ker ((a - c • 1) ^ (N + 1))) :=
      Submodule.finrank_mono fun v hv => by
        rw [LinearMap.mem_ker, pow_succ', End.mul_apply, LinearMap.mem_ker.1 hv, map_zero]
    have h : blocksAtLeast a c (N + 1) = finrank ℂ (LinearMap.ker ((a - c • 1) ^ (N + 1))) -
        finrank ℂ (LinearMap.ker ((a - c • 1) ^ N)) := rfl
    omega

/-- The sizes of the blocks at one scalar fill the generalised eigenspace. -/
theorem sum_blockSizes (a : End ℂ V) (c : ℂ) :
    ∑ k ∈ Finset.Icc 1 (finrank ℂ V), k * (blocksAtLeast a c k - blocksAtLeast a c (k + 1)) =
      a.charpoly.rootMultiplicity c := by
  have h := sum_blockSizes_add a c (finrank ℂ V)
  rw [blocksAtLeast_eq_zero_of_finrank_lt a c (Nat.lt_succ_self _), mul_zero, add_zero] at h
  rw [h, ← LinearMap.finrank_maxGenEigenspace_eq, End.maxGenEigenspace_eq_genEigenspace_finrank,
    End.genEigenspace_nat]

/-- A product over the blocks of functions of degree their sizes has the dimension as degree. -/
theorem isWeightedHomogeneous_blockProd {g : ℕ → MvPolynomial ℕ ℤ}
    (hg : ∀ k, IsWeightedHomogeneous partWeight (g k) k) (a : End ℂ V) :
    IsWeightedHomogeneous partWeight (blockProd g a) (finrank ℂ V) := by
  classical
  rw [blockProd, finprod_eq_prod_of_mulSupport_subset _ (s := a.charpoly.roots.toFinset) ?_]
  · have hsum : finrank ℂ V = ∑ c ∈ a.charpoly.roots.toFinset,
        ∑ k ∈ Finset.Icc 1 (finrank ℂ V),
          k * (blocksAtLeast a c k - blocksAtLeast a c (k + 1)) := by
      simp only [sum_blockSizes, ← Polynomial.count_roots]
      rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree,
        LinearMap.charpoly_natDegree]
    conv => arg 3; rw [hsum]
    refine IsWeightedHomogeneous.prod _ _ _ fun c _ =>
      IsWeightedHomogeneous.prod _ _ _ fun k _ => ?_
    have h := (hg k).pow (blocksAtLeast a c k - blocksAtLeast a c (k + 1))
    rwa [smul_eq_mul, mul_comm] at h
  · intro c hc
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots a.charpoly_monic.ne_zero]
    refine End.hasEigenvalue_iff_isRoot_charpoly a c |>.1 (by_contra fun h => hc ?_)
    refine Finset.prod_eq_one fun k hk => ?_
    rw [blocksAtLeast_eq_zero_of_not_hasEigenvalue a h (Finset.mem_Icc.1 hk).1, Nat.zero_sub,
      pow_zero]

/-- A complete function has its index as degree. -/
theorem isWeightedHomogeneous_completeFn (k : ℕ) :
    IsWeightedHomogeneous partWeight (complete ℤ (k : ℤ)) k := by
  rcases k with _ | k
  · rw [complete, if_neg (by omega), if_pos (by rfl)]
    exact isWeightedHomogeneous_one _ _
  · rw [complete, if_neg (by omega), if_neg (by omega)]
    have h := isWeightedHomogeneous_X ℤ partWeight k
    simpa [partWeight] using h

/-- An elementary function has its index as degree. -/
theorem isWeightedHomogeneous_elementary (k : ℕ) :
    IsWeightedHomogeneous partWeight (elementary k) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [elementary]
      exact isWeightedHomogeneous_one _ _
    · rw [elementary]
      refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
      have h := ((isWeightedHomogeneous_completeFn ((i : ℕ) + 1)).mul
        (ih (k - i) (by omega))).C_mul ((-1) ^ (i : ℕ))
      rw [show (i : ℕ) + 1 + (k - i) = k + 1 by omega, map_pow, map_neg, map_one,
        Nat.cast_add_one, ← mul_assoc] at h
      exact h

/-- The term of a subspace in `omega` has the dimension as degree. -/
theorem isWeightedHomogeneous_omegaTerm (a : End ℂ V) (U : Submodule ℂ V) :
    IsWeightedHomogeneous partWeight (omegaTerm a U) (finrank ℂ V) := by
  unfold omegaTerm
  split
  · next h =>
    rw [show ((-1) ^ finrank ℂ U : MvPolynomial ℕ ℤ) = C ((-1) ^ finrank ℂ U) by simp, mul_assoc,
      ← U.finrank_quotient_add_finrank, add_comm]
    exact ((isWeightedHomogeneous_blockProd isWeightedHomogeneous_elementary _).mul
      (isWeightedHomogeneous_blockProd isWeightedHomogeneous_completeFn _)).C_mul _
  · exact isWeightedHomogeneous_zero _ _ _

/-- A sum of homogeneous values over a set of subspaces is homogeneous. -/
theorem isWeightedHomogeneous_subspaceSum {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Submodule ℂ (ι → ℂ))} {φ : Submodule ℂ (ι → ℂ) → MvPolynomial ℕ ℤ} {d : ℕ}
    (h : ∀ W ∈ S, IsWeightedHomogeneous partWeight (φ W) d) :
    IsWeightedHomogeneous partWeight (subspaceSum S φ) d := by
  show subspaceSum S φ ∈ weightedHomogeneousSubmodule ℤ partWeight d
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) fun v => ?_
  rcases (S ∩ φ ⁻¹' {v}).eq_empty_or_nonempty with he | ⟨W, hW, hv⟩
  · rw [he, subspaceChi, image_empty, Constructible.chi_empty, zero_smul]
    exact Submodule.zero_mem _
  · exact (weightedHomogeneousSubmodule ℤ partWeight d).toAddSubgroup.zsmul_mem
      (show v ∈ weightedHomogeneousSubmodule ℤ partWeight d from
        (show φ W = v from hv) ▸ h W hW) _

/-- The symmetric function of an operator with a covector has the dimension as degree. -/
theorem isWeightedHomogeneous_omega (a : End ℂ V) (η : Dual ℂ V) :
    IsWeightedHomogeneous partWeight (omega a η) (finrank ℂ V) := by
  refine isWeightedHomogeneous_subspaceSum fun U _ => ?_
  simpa using isWeightedHomogeneous_omegaTerm
    (((Module.finBasis ℂ V).equivFun.toLinearMap ∘ₗ a ∘ₗ
      (Module.finBasis ℂ V).equivFun.symm.toLinearMap)) U

end SkeinStructure.PlaneCurve

end
