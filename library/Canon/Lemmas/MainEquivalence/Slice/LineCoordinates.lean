import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothPowers
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Localization.InvSubmonoid

/-!
# Open subsets of the affine line without the origin

They are smooth curves, and the coordinate of the line has derivative one there.

## Main results

* `MainEquivalence.exists_derivation_of_isLocalization`
-/

universe u

open scoped Polynomial

namespace MainEquivalence

/-- **Open subsets of the affine line** without the origin are smooth curves with a coordinate. -/
theorem exists_derivation_of_isLocalization {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    {p : k[X]} (hp : p ≠ 0) [Algebra (Localization.Away p) B]
    [IsScalarTower k (Localization.Away p) B]
    [IsLocalization.Away (algebraMap k[X] (Localization.Away p) .X) B] :
    IsDedekindDomain B ∧ Algebra.FiniteType k B ∧ ∃ δ : Derivation k B B,
      δ (algebraMap (Localization.Away p) B (algebraMap k[X] (Localization.Away p) .X)) = 1 := by
  let R := Localization.Away p
  let t := algebraMap k[X] R .X
  have h₁ : Submonoid.powers p ≤ nonZeroDivisors k[X] :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hp
  have : IsDomain R := IsLocalization.isDomain_localization h₁
  have : IsDedekindDomain R := IsLocalization.isDedekindDomain k[X] h₁ R
  have h₂ : Submonoid.powers t ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors fun h => Polynomial.X_ne_zero (R := k)
      (IsLocalization.injective R h₁ (h.trans (map_zero _).symm))
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B h₂
  let _ : Algebra k[X] B := ((algebraMap R B).comp (algebraMap k[X] R)).toAlgebra
  have : IsScalarTower k[X] R B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k[X] B := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k R B, IsScalarTower.algebraMap_apply k k[X] R]
    rfl
  have : Algebra.FormallySmooth k[X] R := .of_isLocalization (.powers p)
  have : Algebra.FormallySmooth R B := .of_isLocalization (.powers t)
  have : Algebra.FormallySmooth k[X] B := .comp k[X] R B
  obtain ⟨δ, hδ⟩ := SatakeTheory.exists_derivation_algebraMap (B := B)
    (Polynomial.derivative' (R := k))
  refine ⟨IsLocalization.isDedekindDomain R h₂ B, ?_, δ, (hδ .X).trans ?_⟩
  · have : Algebra.FiniteType k R := .trans (S := k[X]) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (.powers p) R)
    exact .trans (S := R) this (IsLocalization.finiteType_of_monoid_fg (.powers t) B)
  · simp [Polynomial.derivative']

end MainEquivalence
