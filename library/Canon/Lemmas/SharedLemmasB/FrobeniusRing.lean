/-
Frobenius rings over the integers and Frobenius algebras over the prime fields.
-/
import Canon.Frobenius.NondegenerateTrace
import Canon.RingTheory.Frobenius.IntegerTrace
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Frobenius rings modulo the primes

Let `A` be a ring whose additive group is free of finite rank, and let `θ : A → ℤ` be additive.
Then `(A, θ)` is a Frobenius ring exactly when its reduction modulo every prime `p`, an algebra
over the field with `p` elements with a linear form, is a symmetric Frobenius algebra.

* `SharedLemmasB.isFrobeniusTrace_iff_forall_prime`: this equivalence.
-/

open TensorProduct

namespace SharedLemmasB

/-- A linear form on an algebra with a finite basis gives a perfect pairing exactly when the matrix
of its values on the products of basis elements has invertible determinant. -/
theorem bijective_mulLeft_iff_isUnit_det {R B ι : Type*} [CommRing R] [Ring B] [Algebra R B]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R B) (τ : B →ₗ[R] R) :
    Function.Bijective (fun a : B => (τ ∘ₗ LinearMap.mulLeft R a : Module.Dual R B)) ↔
      IsUnit (Matrix.of fun i j => τ (b j * b i)).det := by
  have h : LinearMap.toMatrix b b.dualBasis ((LinearMap.mul R B).compr₂ τ) =
      Matrix.of fun i j => τ (b j * b i) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr]
    rfl
  rw [← h]
  refine ⟨fun hb => LinearEquiv.isUnit_det (LinearEquiv.ofBijective
    ((LinearMap.mul R B).compr₂ τ) hb) b b.dualBasis, fun hu => ?_⟩
  exact (LinearEquiv.ofIsUnitDet hu).bijective

variable {A : Type*} [Ring A]

/-- The reduction of an additive map to the integers modulo `p`, a linear form on the reduction
of the ring. -/
noncomputable def reduceForm (θ : A →+ ℤ) (p : ℕ) : ZMod p ⊗[ℤ] A →ₗ[ZMod p] ZMod p :=
  (AlgebraTensorModule.rid ℤ (ZMod p) (ZMod p)).toLinearMap ∘ₗ
    θ.toIntLinearMap.baseChange (ZMod p)

theorem reduceForm_tmul (θ : A →+ ℤ) (p : ℕ) (c : ZMod p) (a : A) :
    reduceForm θ p (c ⊗ₜ a) = θ a * c := by
  simp [reduceForm]

/-- An integer is invertible exactly when it is not zero modulo any prime. -/
private theorem isUnit_iff_forall_prime (d : ℤ) :
    IsUnit d ↔ ∀ (p : ℕ) [Fact p.Prime], (d : ZMod p) ≠ 0 := by
  refine ⟨fun h p _ => (h.map (Int.castRingHom (ZMod p))).ne_zero, fun h => ?_⟩
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (mt Int.isUnit_iff_natAbs_eq.2 hd)
  have : Fact p.Prime := ⟨hp⟩
  exact h p ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).2 (Int.natCast_dvd.2 hpd))

/-- A ring `A` whose additive group is free of finite rank, with an additive map `θ` to the
integers, is a Frobenius ring exactly when its reduction modulo every prime is a symmetric
Frobenius algebra with the reduced form. -/
theorem isFrobeniusTrace_iff_forall_prime [Module.Free ℤ A] [Module.Finite ℤ A] (θ : A →+ ℤ) :
    θ.IsFrobeniusTrace ↔
      ∀ (p : ℕ) [Fact p.Prime], Frobenius.IsNondegenerateTrace (reduceForm θ p) := by
  classical
  set b := Module.Free.chooseBasis ℤ A
  have h0 : Function.Bijective ((AddMonoidHom.compHom θ).comp AddMonoidHom.mul) ↔
      IsUnit (Matrix.of fun i j => θ (b j * b i)).det := by
    refine Iff.trans ?_ (bijective_mulLeft_iff_isUnit_det b θ.toIntLinearMap)
    exact ((addMonoidHomLequivInt (A := A) (B := ℤ) ℤ).toEquiv.comp_bijective _).symm
  have hp : ∀ (p : ℕ) [Fact p.Prime], Function.Bijective (fun a : ZMod p ⊗[ℤ] A =>
      (reduceForm θ p ∘ₗ LinearMap.mulLeft (ZMod p) a : Module.Dual (ZMod p) (ZMod p ⊗[ℤ] A))) ↔
        ((Matrix.of fun i j => θ (b j * b i)).det : ZMod p) ≠ 0 := fun p _ => by
    rw [bijective_mulLeft_iff_isUnit_det (Algebra.TensorProduct.basis (ZMod p) b),
      isUnit_iff_ne_zero]
    refine not_congr (Eq.congr ?_ rfl)
    refine Eq.trans (congrArg Matrix.det ?_) ((Int.castRingHom (ZMod p)).map_det _).symm
    ext i j
    simp [reduceForm_tmul]
  constructor
  · intro h p _
    refine ⟨fun x y => ?_, (hp p).2 ((isUnit_iff_forall_prime _).1 (h0.1 h.bijective_adjoint) p)⟩
    rw [map_sub, sub_eq_zero]
    induction x with
    | zero => simp
    | add x x' hx hx' => rw [add_mul, mul_add, map_add, map_add, hx, hx']
    | tmul c a =>
      induction y with
      | zero => simp
      | add y y' hy hy' => rw [add_mul, mul_add, map_add, map_add, hy, hy']
      | tmul d a' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          reduceForm_tmul, reduceForm_tmul, h.map_mul_comm, mul_comm c]
  · intro h
    refine ⟨fun a a' => ?_,
      h0.2 ((isUnit_iff_forall_prime _).2 fun p _ => (hp p).1 (h p).bijective)⟩
    obtain ⟨p, hlt, hpp⟩ := Nat.exists_infinite_primes ((θ (a * a') - θ (a' * a)).natAbs + 1)
    have : Fact p.Prime := ⟨hpp⟩
    have e := (h p).map_commutator (1 ⊗ₜ a) (1 ⊗ₜ a')
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_sub,
      reduceForm_tmul, reduceForm_tmul, mul_one, mul_one, mul_one, ← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at e
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd e (by
      rw [Int.abs_eq_natAbs]
      omega))

end SharedLemmasB
