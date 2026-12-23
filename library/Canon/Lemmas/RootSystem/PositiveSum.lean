import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The pairings of the positive roots with a coroot

For a base `b` of a reduced root pairing over `ℤ`, the sum of the pairings `⟨α, β^∨⟩` over the
positive roots `α` is `2` when `β` is simple, and is even for every root `β`. Half of this sum is
`⟨ρ, β^∨⟩`, where `ρ` is half the sum of the positive roots.
-/

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Fintype ι]
  (b : P.Base)

open scoped Classical in
/-- In a reduced root pairing the pairings of the positive roots with a simple coroot add up to
`2`: the simple reflection permutes the other positive roots and changes the sign of their
pairings. -/
theorem sum_pairing_isPos_of_mem_support [P.IsReduced] {i : ι} (hi : i ∈ b.support) :
    ∑ j ∈ Finset.univ.filter b.IsPos, P.pairing j i = 2 := by
  have hipos : b.IsPos i := isPos_of_mem_support hi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hipos⟩), pairing_same]
  have hmem : ∀ j ∈ (Finset.univ.filter b.IsPos).erase i,
      P.reflectionPerm i j ∈ (Finset.univ.filter b.IsPos).erase i := by
    intro j hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    have hjpos : b.IsPos j := (Finset.mem_filter.1 hj).2
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hjpos.reflectionPerm hi hji⟩⟩
    have hj' : j = P.reflectionPerm i i := (P.reflectionPerm_self i j).symm.trans (congrArg _ h)
    have hneg : b.height (P.reflectionPerm i i) = -b.height i := b.height_reflectionPerm_self i
    rw [hj', isPos_iff, hneg, height_one_of_mem_support hi] at hjpos
    omega
  have hinv : ∑ j ∈ (Finset.univ.filter b.IsPos).erase i, P.pairing j i =
      ∑ j ∈ (Finset.univ.filter b.IsPos).erase i, P.pairing (P.reflectionPerm i j) i :=
    Finset.sum_nbij' (P.reflectionPerm i) (P.reflectionPerm i) hmem hmem
      (fun j _ => P.reflectionPerm_self i j) (fun j _ => P.reflectionPerm_self i j)
      (fun j _ => by rw [P.reflectionPerm_self])
  simp_rw [← P.pairing_reflectionPerm, pairing_reflectionPerm_self_right,
    Finset.sum_neg_distrib] at hinv
  omega

open scoped Classical in
/-- In a reduced root pairing the pairings of the positive roots with a coroot `β^∨` add up to
twice the sum of the coefficients of `β^∨` in the simple coroots; in particular to an even
number. -/
theorem exists_two_mul_eq_sum_pairing_isPos [P.IsReduced] (i : ι) :
    ∃ m : ℤ, 2 * m = ∑ j ∈ Finset.univ.filter b.IsPos, P.pairing j i := by
  obtain ⟨f, -, -, hf⟩ := b.flip.exists_root_eq_sum_int i
  replace hf : P.coroot i = ∑ k ∈ b.support, f k • P.coroot k := hf
  refine ⟨∑ k ∈ b.support, f k, ?_⟩
  have key : ∀ j, P.pairing j i = ∑ k ∈ b.support, f k * P.pairing j k := fun j => by
    rw [← P.root_coroot_eq_pairing j i, hf, map_sum]
    simp only [map_zsmul, smul_eq_mul, root_coroot_eq_pairing]
  simp_rw [key]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_sum, b.sum_pairing_isPos_of_mem_support hk, mul_comm]

end RootPairing.Base
