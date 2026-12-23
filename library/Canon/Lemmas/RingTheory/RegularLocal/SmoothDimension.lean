/-
The projective dimension of modules over a smooth algebra.
-/
import Canon.Lemmas.RingTheory.RegularLocal.GlobalDimension
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Projective dimension over smooth algebras

A smooth algebra over a perfect field is regular of finite Krull dimension, so there is one bound
for the projective dimensions of all its finite modules.

## Main results

* `Algebra.Smooth.exists_hasProjectiveDimensionLE`: the bound.
-/

open CategoryTheory

/-- Finite modules over a smooth algebra over a perfect field have bounded projective dimension. -/
theorem Algebra.Smooth.exists_hasProjectiveDimensionLE (k : Type) [Field k] [PerfectField k]
    (R : Type) [CommRing R] [Algebra k R] [Algebra.Smooth k R] :
    ∃ d : ℕ, ∀ N : ModuleCat.{0} R, Module.Finite R N → HasProjectiveDimensionLE N d := by
  have hft : Algebra.FiniteType k R := inferInstance
  have : IsRegularRing R := (Algebra.smooth_iff_isRegularRing k R).1 inferInstance
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  refine ⟨m, fun N _ => IsRegularRing.hasProjectiveDimensionLE_of_ringKrullDim_le
    ((ringKrullDim_le_of_surjective f.toRingHom hf).trans (le_of_eq ?_)) N⟩
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, Nat.card_fin,
    zero_add]
