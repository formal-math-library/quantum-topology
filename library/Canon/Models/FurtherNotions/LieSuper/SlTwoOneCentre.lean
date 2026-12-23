import Canon.LieSuper.Classical.Sanity
import Canon.Lemmas.LieSuper.Kac.EvenPart

/-!
# The centre of the even part of `sl(2|1)`

The even part of `sl(2|1)` is the Lie algebra `gl(2)`, in the form of the block matrices with
blocks `A` and `tr A`.  The matrix with blocks `1` and `2` is central in it.

## Main results

* `ComparisonTheorems.BasicClassical.not_hasTrivialRadical_sl_two_one`: the radical of the even part is
  not zero.
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB LieSuperalgebraB.ClassicalSanity Matrix

variable (F : Type*) [Field F] [CharZero F]

/-- The radical of the even part of `sl(2|1)` is not zero: the block matrix with blocks `1` and `2`
is central in the even part. -/
theorem not_hasTrivialRadical_sl_two_one :
    ¬LieAlgebra.HasTrivialRadical F ((sl F 2 1).part 0) := by
  intro h
  let D : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) F := diagonal (Sum.elim (fun _ => 1) fun _ => 2)
  have hD : D ∈ LinearMap.ker (supertrace (R := F) (blockParity (Fin 2) (Fin 1))) := by
    rw [LinearMap.mem_ker, supertrace_apply]
    simp [D, blockParity, ZMod.val_one]
  have hD0 : (⟨D, hD⟩ : LinearMap.ker (supertrace (R := F) (blockParity (Fin 2) (Fin 1)))) ∈
      (sl F 2 1).part 0 :=
    (mem_sl_part_zero_iff F 2 1 _).2 ⟨fun a b => by simp [D], fun a b => by simp [D]⟩
  have hc : (⟨_, hD0⟩ : (sl F 2 1).part 0) ∈ LieAlgebra.center F ((sl F 2 1).part 0) := by
    refine (LieModule.mem_maxTrivSubmodule F _ _ _).2 fun X => Subtype.ext (Subtype.ext ?_)
    change ((sl F 2 1).bracket X.1 ⟨D, hD⟩).1 = 0
    rw [sl_bracket_of_mem F 2 1 X.1 ⟨D, hD⟩ X.2 hD0]
    obtain ⟨h1, h2⟩ := (mem_sl_part_zero_iff F 2 1 _).1 X.2
    ext (a | a) (b | b)
    · simp [D, mul_diagonal, diagonal_mul]
    · simp [D, mul_diagonal, diagonal_mul, h1]
    · simp [D, mul_diagonal, diagonal_mul, h2]
    · simp [D, mul_diagonal, diagonal_mul, mul_comm]
  have h0 := LieAlgebra.center_le_radical F _ hc
  rw [h.radical_eq_bot, LieSubmodule.mem_bot] at h0
  have h1 := congrFun (congrFun (congrArg (fun x => x.1.1) h0) (Sum.inl 0)) (Sum.inl 0)
  simp [D] at h1

end ComparisonTheorems.BasicClassical
