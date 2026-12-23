import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerFrame
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Homogeneous
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Square roots of units

A unit of a smooth domain over a field of characteristic zero becomes a square on an étale extension
of degree at most two.  This is again a smooth domain, and a form is exact if it is so there.

## Main results

* `QuadraticAlgebra.etale`: square roots of units are étale.
* `SatakeTheory.exists_isSquare_algebraMap`: the extension.
-/

noncomputable section

universe u

open Polynomial DerivedGeometry
open KaehlerDifferential (D)

/-- **Square roots of units are étale** where `2` is invertible. -/
theorem QuadraticAlgebra.etale {R : Type*} [CommRing R] (h : IsUnit (2 : R)) (b : Rˣ) :
    Algebra.Etale R (QuadraticAlgebra R (b : R) 0) := by
  obtain ⟨c, hc⟩ := (h.mul b.isUnit).exists_right_inv
  let P : StandardEtalePair R :=
    { f := X ^ 2 - C (b : R)
      monic_f := monic_X_pow_sub_C _ two_ne_zero
      g := 1
      cond := ⟨X * C c, C (-2 * c), 1, by
        have h₁ : C (2 : R) * C (b : R) * C c = 1 := by rw [← map_mul, ← map_mul, hc, map_one]
        have h₂ : derivative (X ^ 2 - C (b : R)) = C 2 * X := by
          rw [map_sub, derivative_X_pow, derivative_C, sub_zero]
          norm_num
        rw [h₂, map_mul, map_neg, pow_one]
        linear_combination h₁⟩ }
  have h₁ : P.HasMap (omega : QuadraticAlgebra R (b : R) 0) :=
    ⟨by simp [P, sq, omega_mul_omega_eq_algebraMap], by simp [P]⟩
  have h₂ : P.X * P.X = (b : R) • 1 + (0 : R) • P.X := by
    have := (StandardEtalePair.hasMap_X (P := P)).1
    simpa [P, sub_eq_zero, sq, Algebra.algebraMap_eq_smul_one] using this
  exact .of_equiv (AlgEquiv.ofAlgHom (P.lift _ h₁) (lift ⟨P.X, h₂⟩) (by ext <;> simp)
    (P.hom_ext (by simp)))

/-- The square roots of an element of a normal domain that is no square form a domain. -/
theorem QuadraticAlgebra.isDomain_of_forall_ne {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] {b : R} (h : ∀ r, r ^ 2 ≠ b) : IsDomain (QuadraticAlgebra R b 0) := by
  have h₀ (z : QuadraticAlgebra R b 0) (hz : z.norm = 0) : z = 0 := by
    have h₁ : z.re ^ 2 = b * z.im ^ 2 := by
      have := z.norm_def
      rw [hz] at this
      linear_combination -this
    have h₂ : z.im = 0 := by
      by_contra h₂
      obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1
        (show z.im ^ 2 ∣ z.re ^ 2 from ⟨b, by rw [h₁, mul_comm]⟩)
      refine h c (mul_right_cancel₀ (pow_ne_zero 2 h₂) ?_)
      rw [← h₁, hc]
      ring
    exact QuadraticAlgebra.ext (by simpa [h₂] using h₁) h₂
  have : NoZeroDivisors (QuadraticAlgebra R b 0) := ⟨fun {x y} hxy => by
    have h₁ : x.norm * y.norm = 0 := by rw [← map_mul, hxy, norm_zero]
    exact (mul_eq_zero.1 h₁).imp (h₀ x) (h₀ y)⟩
  exact NoZeroDivisors.to_isDomain _

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **A unit becomes a square** on an étale extension on which no more forms are exact. -/
theorem exists_isSquare_algebraMap {B : Type u} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.Smooth k B] (d : CoordinateSystem k B (Fin 1)) (b : Bˣ) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra k C) (_ : Algebra.Smooth k C)
      (_ : Algebra B C) (_ : IsScalarTower k B C) (_ : Nonempty (CoordinateSystem k C (Fin 1)))
      (r : Cˣ), algebraMap B C b = r ^ 2 ∧ Function.Injective (algebraMap B C) ∧
        ∀ ω : Ω[B⁄k], (∃ q : C, KaehlerDifferential.map k k B C ω = D k C q) →
          ∃ q, ω = D k B q := by
  have h2 : IsUnit (2 : B) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.2 (two_ne_zero (α := k))).map (algebraMap k B)
  by_cases hb : ∃ r : B, r ^ 2 = b
  · obtain ⟨r, hr⟩ := hb
    have hr' : IsUnit r := (isUnit_pow_iff two_ne_zero).1 (hr ▸ b.isUnit)
    refine ⟨B, _, ‹_›, _, ‹_›, Algebra.id B, inferInstance, ⟨d⟩, hr'.unit, by simp [hr],
      Function.injective_id, fun ω ⟨q, hq⟩ => ⟨q, ?_⟩⟩
    have h : KaehlerDifferential.map k k B B = .id := d.basis.ext fun i => by simp [d.basis_apply]
    rw [← hq, h, LinearMap.id_apply]
  · push Not at hb
    have := FurtherTheory.GinzburgKazhdan.isIntegrallyClosed_of_smooth k B
    have hC := QuadraticAlgebra.isDomain_of_forall_ne hb
    have he := QuadraticAlgebra.etale h2 b
    have hs : Algebra.Smooth k (QuadraticAlgebra B (b : B) 0) := .comp k B _
    let d' := d.ofFormallyEtale (QuadraticAlgebra B (b : B) 0)
    have h (ω : Ω[B⁄k]) : d'.basis.repr (KaehlerDifferential.map k k B _ ω) 0 =
        algebraMap B _ (d.basis.repr ω 0) := by
      conv_lhs => rw [← d.basis.sum_repr ω, Fin.sum_univ_one, map_smul, d.basis_apply,
        KaehlerDifferential.map_D, ← algebraMap_smul (QuadraticAlgebra B (b : B) 0), map_smul]
      rw [show D k _ (algebraMap B _ (d.coord 0)) = d'.basis 0 from (d'.basis_apply 0).symm]
      simp [Algebra.algebraMap_eq_smul_one]
    let t : QuadraticAlgebra B (b : B) 0 := .omega
    have ht : t * t = algebraMap B _ b := by
      simp [t, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    have ht' : t * (algebraMap B _ ↑b⁻¹ * t) = 1 := by
      rw [mul_left_comm, ht, ← map_mul, Units.inv_mul, map_one]
    refine ⟨_, _, hC, _, hs, _, inferInstance, ⟨d'⟩, .mk t _ ht' ((mul_comm _ _).trans ht'),
      ht.symm.trans (sq t).symm, QuadraticAlgebra.algebraMap_injective,
      fun ω ⟨q, hq⟩ => ⟨q.re, ?_⟩⟩
    have h₁ (r : B) : d'.deriv 0 (algebraMap B _ r) = algebraMap B _ (d.deriv 0 r) := by
      rw [d'.deriv_apply, ← KaehlerDifferential.map_D k k B, h]
      rfl
    have h₂ : (d'.deriv 0 t).re = 0 := by
      have := congrArg (fun z => (d'.deriv 0 z).im) ht
      simp only [Derivation.leibniz, smul_eq_mul, h₁] at this
      exact h2.mul_right_eq_zero.1 ((two_mul _).trans (by simpa [t] using this))
    have h₃ : q = algebraMap B _ q.re + algebraMap B _ q.im * t := by ext <;> simp [t]
    have h₄ := congrArg QuadraticAlgebra.re ((h ω).symm.trans (congrArg (d'.basis.repr · 0) hq))
    change _ = (d'.deriv 0 q).re at h₄
    rw [h₃, map_add, Derivation.leibniz, h₁, h₁] at h₄
    refine d.basis.repr.injective (Finsupp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    simpa [h₂, t, d.deriv_apply] using h₄

end SatakeTheory

end
