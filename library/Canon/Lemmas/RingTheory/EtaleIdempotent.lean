/-
Idempotents of a finite algebra in étale neighbourhoods.
-/
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# Idempotents in étale neighbourhoods

An element `x` of a finite algebra `E` over `A` that acts as a projector on a module over one fibre
of `E` becomes an idempotent near this fibre: over an étale algebra `A₁` with a point over the
given one, some polynomial in `x` is idempotent and acts on that module as `x` does.

## Main results

* `Algebra.exists_etale_isIdempotentElem_aeval`: the polynomial `g`, with value `0` at `0` and `1`
  at `1` over the point.
-/

open Polynomial
open scoped TensorProduct

universe u

/-- **Idempotents in étale neighbourhoods.**  For an element `x` of a finite algebra `E` over `A`
and a point of `A` with values in a field there are an étale algebra `A₁` with a point over it and
a polynomial `g` over `A₁` that is `0` at `0` and `1` at `1` over this point, such that `g x` is
idempotent. -/
theorem Algebra.exists_etale_isIdempotentElem_aeval {A : Type u} {E k : Type*} [CommRing A]
    [Ring E] [Algebra A E] [Module.Finite A E] [Field k] [Algebra A k] (x : E) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (φ : A₁ →ₐ[A] k) (g : A₁[X]),
      Algebra.Etale A A₁ ∧ IsIdempotentElem (aeval ((1 : A₁) ⊗ₜ[A] x) g) ∧
      φ (g.eval 0) = 0 ∧ φ (g.eval 1) = 1 := by
  let p : Ideal A := RingHom.ker (algebraMap A k)
  have hp : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hf, hfx, hf0, hf1⟩ :
      ∃ f : A[X], f.Monic ∧ aeval x f = 0 ∧ f.eval 0 = 0 ∧ f.eval 1 = 0 :=
    ⟨X * (X - C 1) * minpoly A x, (monic_X.mul (monic_X_sub_C (1 : A))).mul
      (minpoly.monic (Algebra.IsIntegral.isIntegral x)), by simp, by simp, by simp⟩
  let κ := p.ResidueField
  obtain ⟨q, hq, hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (f.map (algebraMap A κ))
    (hf.map _).ne_zero 0
  rw [C_0, sub_zero] at hq hq'
  have hqm : q.Monic := by
    have := congr(leadingCoeff $hq)
    rw [(hf.map _).leadingCoeff, leadingCoeff_mul, leadingCoeff_X_pow, one_mul] at this
    exact this.symm
  have hm : rootMultiplicity 0 (f.map (algebraMap A κ)) ≠ 0 :=
    (rootMultiplicity_pos (hf.map _).ne_zero).mpr (by
      rw [IsRoot.def, ← map_zero (algebraMap A κ), eval_map_algebraMap, aeval_algebraMap_apply,
        coe_aeval_eq_eval, hf0, map_zero]) |>.ne'
  have hq1 : q.eval 1 = 0 := by
    have := congr(eval 1 $hq)
    rw [eval_mul, eval_pow, eval_X, one_pow, one_mul] at this
    rw [← this, ← map_one (algebraMap A κ), eval_map_algebraMap, aeval_algebraMap_apply,
        coe_aeval_eq_eval, hf1, map_zero]
  obtain ⟨A₁, _, _, _, P, _, _, a, b, hP, -, -, hab, ⟨c, d, hcd⟩, ha, hb⟩ :=
    Algebra.exists_etale_bijective_residueFieldMap_and_map_eq_mul_and_isCoprime p f (X ^ _) q hf
      (monic_X.pow _) hqm hq (by
        simpa [IsCoprime.pow_left_iff hm.bot_lt, (prime_X (R := κ)).irreducible.coprime_iff_not_dvd]
          using hq')
  let ψ : P.ResidueField →ₐ[A] k := (Ideal.ResidueField.liftₐ p (Algebra.ofId A k) le_rfl (by
      simp [SetLike.le_def, IsUnit.mem_submonoid_iff, p])).comp
    (AlgEquiv.ofBijective _ hP).symm.toAlgHom
  have hψ (h : A₁[X]) (t : A₁) : ψ (algebraMap A₁ _ (h.eval t)) =
      ψ ((h.map (algebraMap A₁ P.ResidueField)).eval (algebraMap A₁ _ t)) := by
    rw [eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  refine ⟨A₁, inferInstance, inferInstance, ψ.comp (IsScalarTower.toAlgHom A A₁ P.ResidueField),
    c * a, inferInstance, ?_, ?_, ?_⟩
  · have h : aeval ((1 : A₁) ⊗ₜ[A] x) f = 0 := by
      rw [← Algebra.TensorProduct.includeRight_apply, aeval_algHom_apply, hfx, map_zero]
    rw [IsIdempotentElem]
    nth_rw 2 [eq_sub_iff_add_eq.mpr hcd]
    rw [← map_mul, mul_sub, mul_one, mul_mul_mul_comm, ← hab, map_sub, map_mul _ (c * d),
      aeval_map_algebraMap, h, mul_zero, sub_zero]
  · change ψ (algebraMap A₁ _ _) = 0
    rw [eval_mul, map_mul, map_mul, hψ a, ← ha]
    simp [hm]
  · change ψ (algebraMap A₁ _ _) = 1
    rw [eq_sub_iff_add_eq.mpr hcd, eval_sub, eval_one, map_sub, map_sub, map_one, map_one, eval_mul,
      map_mul, map_mul, hψ b, ← hb, map_one, eval_one_map, hq1, map_zero, map_zero, mul_zero,
      sub_zero]
