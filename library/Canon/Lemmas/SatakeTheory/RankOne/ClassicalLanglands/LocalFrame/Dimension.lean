import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Graded
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.CohenMacaulay.Regular
import Canon.Lemmas.RingTheory.KaehlerTrdeg
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular

/-!
# The symbol algebra of coordinates

A smooth algebra with `n` coordinates has dimension `n` on each component, so its symbol algebra
is regular and every prime `P` has height plus dimension `2 n`. This makes the componentwise
inequality for characteristic varieties unconditional.
-/

noncomputable section

universe u w

open MvPolynomial

namespace SatakeTheory.RankOne.DerivedGeometry.CoordinateSystem

open _root_.DerivedGeometry

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  {n : ℕ} (c : CoordinateSystem k A (Fin n))

include c in
/-- A smooth algebra with `n` coordinates has dimension `n` on each component. -/
theorem ringKrullDim_quotient_minimalPrime {q : Ideal A} (hq : q ∈ minimalPrimes A) :
    ringKrullDim (A ⧸ q) = n := by
  have := Ideal.IsMinimalPrime.isPrime hq
  have : IsRegularRing A := (Algebra.smooth_iff_isRegularRing k A).1 inferInstance
  let L := Localization.AtPrime q
  have : IsDomain L := IsRegularLocalRing.isDomain L
  have hL : IsField L := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    have h0 : (IsLocalRing.maximalIdeal L).height = 0 := by
      rw [← IsLocalization.height_under q.primeCompl,
        IsLocalization.AtPrime.under_maximalIdeal L q]
      exact Ideal.height_eq_zero_iff.2 hq
    exact Ideal.height_eq_zero_iff_eq_bot.1 h0
  have hbij : Function.Bijective (IsLocalRing.residue L) := by
    refine ⟨(RingHom.injective_iff_ker_eq_bot _).2 ?_, Ideal.Quotient.mk_surjective⟩
    rw [IsLocalRing.ker_residue, IsLocalRing.isField_iff_maximalIdeal_eq.1 hL]
  let K := q.ResidueField
  have : IsLocalization q.primeCompl K :=
    IsLocalization.isLocalization_of_algEquiv q.primeCompl
      (AlgEquiv.ofBijective (IsScalarTower.toAlgHom A L K) hbij)
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K q.primeCompl
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  have hK : Algebra.trdeg k K = n :=
    Algebra.trdeg_eq_of_kaehlerBasis k (c.localization q.primeCompl K).basis
  have : FaithfulSMul k (A ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have hB : Algebra.trdeg k (A ⧸ q) = n := by
    have : Algebra.IsAlgebraic (A ⧸ q) K := IsLocalization.isAlgebraic K (nonZeroDivisors (A ⧸ q))
    rw [← hK, ← trdeg_add_eq k (A ⧸ q) (A := K), trdeg_eq_zero (R := A ⧸ q), add_zero]
  exact Algebra.FiniteType.ringKrullDim_eq_of_trdeg_eq k hB

end SatakeTheory.RankOne.DerivedGeometry.CoordinateSystem
