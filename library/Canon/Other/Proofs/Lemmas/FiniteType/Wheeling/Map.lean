import Canon.Other.Proofs.FiniteType.Wheeling.WheelingMap
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Legs
import Canon.Other.Proofs.Lemmas.FiniteType.Series.ModifiedBernoulli

/-!
# The wheeling map is unipotent for the leg filtration

The exponent of the wheeling map lowers the number of legs by two, so the wheeling map is
bijective and cutting its exponential series does no harm.
-/

namespace Canon.FiniteType

open JacobiDiagram

/-- Only the modified Bernoulli numbers with index two or more are non-zero. -/
theorem modifiedBernoulli_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : modifiedBernoulli n = 0 := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · simp [modifiedBernoulli]
  · simp [modifiedBernoulli, sinhHalfDivHalf]

noncomputable section

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : Type*} [DecidableEq C] {y : C}

/-- The series of wheels lowers the number of legs. -/
theorem wheelsLogOperator_mem_legsBelow {v : OpenJacobiSpace R C} {l : ℕ}
    (hv : v ∈ legsBelow R C l) : wheelsLogOperator R y v ∈ legsBelow R C (l - 2) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨D, hD, hl, rfl⟩ := hv
    rw [wheelsLogOperator, JacobiModule.legwise_mk, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [modifiedBernoulli_eq_zero_of_le_one (by omega)]
      simp
    · rw [LinearMap.smul_apply]
      refine Submodule.smul_mem _ _ (legsBelow_mono ?_
        (diagrammaticOperator_mem_legsBelow (wheel n) y (mk_mem_legsBelow hD hl)))
      change l - n ≤ l - 2
      omega
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- Its powers lower the number of legs by at least the exponent. -/
theorem wheelsLogOperator_pow_mem_legsBelow {v : OpenJacobiSpace R C} {l : ℕ}
    (hv : v ∈ legsBelow R C l) (j : ℕ) :
    (wheelsLogOperator R y ^ j) v ∈ legsBelow R C (l - 2 * j) := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, show l - 2 * (j + 1) = l - 2 * j - 2 by omega]
    exact wheelsLogOperator_mem_legsBelow ih

/-- Beyond the number of legs the powers of the exponent vanish, so the cut series is the
whole exponential. -/
theorem wheelsLogOperator_pow_eq_zero {D : JacobiDiagram (Skeleton.circles 0) C}
    (h : D.HasNoClosedComponent) {j : ℕ} (hj : D.numLegs < j) :
    (wheelsLogOperator R y ^ j) (JacobiModule.mk D h) = 0 := by
  have := wheelsLogOperator_pow_mem_legsBelow (R := R) (y := y)
    (mk_mem_legsBelow h (Nat.lt_succ_self _)) j
  rwa [show D.numLegs + 1 - 2 * j = 0 by omega, legsBelow_zero, Submodule.mem_bot] at this

/-- The wheeling map differs from the identity by a map that lowers the number of legs. -/
theorem wheelingMap_sub_mem_legsBelow {v : OpenJacobiSpace R C} {l : ℕ}
    (hv : v ∈ legsBelow R C l) : wheelingMap R y v - v ∈ legsBelow R C (l - 1) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨D, hD, hl, rfl⟩ := hv
    rw [wheelingMap, JacobiModule.legwise_mk, legRange, LinearMap.sum_apply,
      Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_one, pow_zero, one_smul,
      Module.End.one_apply, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ (legsBelow_mono ?_
      (wheelsLogOperator_pow_mem_legsBelow (mk_mem_legsBelow hD hl) (j + 1)))
    omega
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ ha

/-- The wheeling map is bijective. -/
theorem wheelingMap_bijective : Function.Bijective (wheelingMap R y : _ →ₗ[R]
    OpenJacobiSpace R C) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨l, hl⟩ := exists_mem_legsBelow v
    induction l with
    | zero => rwa [legsBelow_zero, Submodule.mem_bot] at hl
    | succ l ih =>
      refine ih ?_
      have := wheelingMap_sub_mem_legsBelow (y := y) hl
      rwa [hv, zero_sub, neg_mem_iff, Nat.add_sub_cancel] at this
  · intro v
    obtain ⟨l, hl⟩ := exists_mem_legsBelow v
    induction l generalizing v with
    | zero =>
      rw [legsBelow_zero, Submodule.mem_bot] at hl
      exact ⟨0, by rw [hl, map_zero]⟩
    | succ l ih =>
      obtain ⟨u, hu⟩ := ih (wheelingMap R y v - v)
        (by simpa using wheelingMap_sub_mem_legsBelow (y := y) hl)
      exact ⟨v - u, by rw [map_sub, hu, sub_sub_cancel]⟩

end

end Canon.FiniteType
