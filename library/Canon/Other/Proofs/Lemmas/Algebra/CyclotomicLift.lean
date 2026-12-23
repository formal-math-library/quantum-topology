import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Lifting roots of unity to characteristic zero

A root of unity of a field is the image of a complex root of unity of the same order under a ring
homomorphism from a domain inside the complex numbers.
-/

noncomputable section

open Polynomial

namespace Canon

/-- A root of unity of a field is the image of one of the same order in a subring of `ℂ`. -/
theorem exists_cyclotomic_lift {k : Type*} [Field k] {a : kˣ} (ha : IsOfFinOrder a) :
    ∃ (R : Type) (_ : CommRing R) (φ : R →+* ℂ) (ψ : R →+* k) (r : Rˣ),
      Function.Injective φ ∧ Units.map (ψ : R →* k) r = a ∧
        orderOf (Units.map (φ : R →* ℂ) r) = orderOf a := by
  have hn : 0 < orderOf a := ha.orderOf_pos
  have hζ := Complex.isPrimitiveRoot_exp (orderOf a) hn.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / orderOf a)
  let ev : ℤ[X] →+* ℂ := (aeval ζ).toRingHom
  have hker : ∀ p ∈ RingHom.ker ev, (aeval (a : k)).toRingHom p = 0 := fun p hp => by
    have hdvd : cyclotomic (orderOf a) ℤ ∣ p := by
      rw [cyclotomic_eq_minpoly hζ hn]
      exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) hp
    obtain ⟨q, rfl⟩ := hdvd
    have hroot : aeval (a : k) (cyclotomic (orderOf a) ℤ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf a)).isRoot_cyclotomic hn
    simp [hroot]
  let ψ : ℤ[X] ⧸ RingHom.ker ev →+* k := Ideal.Quotient.lift _ _ hker
  let φ : ℤ[X] ⧸ RingHom.ker ev →+* ℂ := RingHom.kerLift ev
  let x : ℤ[X] ⧸ RingHom.ker ev := Ideal.Quotient.mk _ X
  have hφx : φ x = ζ := (RingHom.kerLift_mk ev X).trans (aeval_X ζ)
  have hψx : ψ x = (a : k) := (Ideal.Quotient.lift_mk _ _ hker).trans (aeval_X (a : k))
  have hx : x * x ^ (orderOf a - 1) = 1 := (RingHom.kerLift_injective ev) (by
    show φ _ = φ 1
    rw [map_mul, map_pow, map_one, hφx, ← pow_succ', Nat.sub_add_cancel hn, hζ.pow_eq_one])
  refine ⟨_, inferInstance, φ, ψ, ⟨x, x ^ (orderOf a - 1), hx, (mul_comm _ _).trans hx⟩,
    RingHom.kerLift_injective ev, Units.ext hψx, ?_⟩
  rw [← orderOf_units, Units.coe_map]
  exact (congrArg orderOf hφx).trans hζ.eq_orderOf.symm

end Canon

end
