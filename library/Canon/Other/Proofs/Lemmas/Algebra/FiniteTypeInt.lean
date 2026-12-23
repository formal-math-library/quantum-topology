import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Rings of finite type over the integers

Their residue fields are finite, and a non-zero element of such a domain survives in one of them.
-/

noncomputable section

namespace Canon

/-- The integers form a Jacobson ring: only zero is divisible by every prime. -/
theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.2 fun P hP => ?_
  rcases eq_or_ne P ⊥ with rfl | hP0
  · refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨p, hxp, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hmem : x ∈ Ideal.span {(p : ℤ)} := by
      have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
      exact (Ideal.mem_sInf.1 hx) ⟨bot_le, hmax⟩
    exact Submodule.mem_bot _ |>.2 <| Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (Ideal.mem_span_singleton.1 hmem) (by simpa using Nat.lt_of_succ_le hxp)
  · have := IsPrime.to_maximal_ideal hP0
    exact Ideal.jacobson_eq_self_of_isMaximal

variable {R : Type*} [CommRing R] [Algebra.FiniteType ℤ R]

/-- A maximal ideal of a ring of finite type over the integers has finite residue field. -/
theorem finite_quotient_of_finiteType_int (m : Ideal R) [m.IsMaximal] : Finite (R ⧸ m) := by
  have := isJacobsonRing_int
  let := Ideal.Quotient.field m
  have hfin : Module.Finite ℤ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ (R ⧸ m)
  obtain ⟨p, hp⟩ := CharP.exists (R ⧸ m)
  have hp0 : p ≠ 0 := by
    rintro rfl
    have : CharZero (R ⧸ m) := CharP.charP_to_charZero _
    exact Int.not_isField ((Algebra.IsIntegral.isField_iff_isField (R := ℤ) (S := R ⧸ m)
      (FaithfulSMul.algebraMap_injective ℤ (R ⧸ m))).2 (Field.toIsField _))
  have : NeZero p := ⟨hp0⟩
  let : Algebra (ZMod p) (R ⧸ m) := ZMod.algebra _ p
  have : IsScalarTower ℤ (ZMod p) (R ⧸ m) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite (ZMod p) (R ⧸ m) := Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ZMod p)

/-- A non-zero element of a domain of finite type over the integers is not killed by every map
onto a finite field. -/
theorem exists_isMaximal_notMem [IsDomain R] {c : R} (hc : c ≠ 0) :
    ∃ m : Ideal R, m.IsMaximal ∧ c ∉ m := by
  have := isJacobsonRing_int
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℤ)
  by_contra! h
  refine hc ?_
  have hmem : c ∈ (⊥ : Ideal R).jacobson := Ideal.mem_sInf.2 fun {m} hm => h m hm.2
  rwa [IsJacobsonRing.out' ⊥ Ideal.isPrime_bot.isRadical, Ideal.mem_bot] at hmem

end Canon
