import Canon.AlgebraicGeometry.GromovWitten.StableMap
import Canon.Lemmas.StatementNotions.GromovWitten.EtaleCharts
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The domain of a stable map is a reduced curve
-/

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace StatementNotions.GromovWitten

/-- The union of the axes is reduced. -/
instance isReduced_planeAxes : IsReduced planeAxes.left := by
  have hX (i : Fin 2) : Irreducible (X i : MvPolynomial (Fin 2) ℂ) := X_prime.irreducible
  have hsq : Squarefree (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) :=
    squarefree_mul_iff.2 ⟨(hX 0).isRelPrime_iff_not_dvd.2 fun h => by simp [X_dvd_X] at h,
      (hX 0).squarefree, (hX 1).squarefree⟩
  have : _root_.IsReduced (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) ℂ)}) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (isRadical_iff_span_singleton.1 hsq.isRadical)
  exact inferInstanceAs (IsReduced (Spec (CommRingCat.of _)))

/-- The union of the axes has dimension at most one. -/
theorem topologicalKrullDim_planeAxes_le : topologicalKrullDim planeAxes.left ≤ 1 := by
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le ?_
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) :
      (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) ∈ nonZeroDivisors _)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_fin, show ((2 : ℕ) : WithBot ℕ∞) = 1 + 1 by norm_num] at h
  exact ENat.WithBot.add_le_add_one_right_iff.1 h

variable {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left} {g d : ℕ}

/-- The domain of a stable map is reduced. -/
theorem IsStableMap.isReduced (h : IsStableMap φ g d) : IsReduced C :=
  have : IsLocallyNoetherian planeAxes.left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of _)))
  isReduced_of_forall_flat fun x =>
    let ⟨U, i, j, _, _, hx, _⟩ := h.exists_etale x
    ⟨U, i, inferInstance, isReduced_of_etale j, hx⟩

/-- The domain of a stable map has dimension at most one. -/
theorem IsStableMap.topologicalKrullDim_le (h : IsStableMap φ g d) :
    topologicalKrullDim C ≤ 1 :=
  topologicalKrullDim_le_of_forall_flat fun x =>
    let ⟨U, i, j, _, _, hx, _⟩ := h.exists_etale x
    ⟨U, planeAxes.left, i, j, inferInstance, locallyQuasiFinite_of_etale j,
      topologicalKrullDim_planeAxes_le, hx⟩

end StatementNotions.GromovWitten
