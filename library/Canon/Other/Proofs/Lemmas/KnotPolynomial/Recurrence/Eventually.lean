import Canon.Other.Proofs.KnotPolynomial.AJProperty
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Division

/-!
# The relations of a recurrence polynomial at the colours

The recurrence polynomial of an integral sequence gives an integral linear relation between
consecutive values at all but finitely many colours, as a nonzero polynomial in `M` vanishes at
only finitely many powers of `t`.

## Main results

* `Canon.eventually_sum_eq_zero`
-/

noncomputable section

open Polynomial LaurentPolynomial Filter

namespace Canon

open QuantumTorus

/-- At all but finitely many colours a recurrence polynomial relates the values of the
sequence. -/
theorem eventually_sum_eq_zero {J : ℤ → ℤ[T;T⁻¹]} {α : (ℤ[T;T⁻¹])[X][X]}
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (J n)) α) :
    ∀ᶠ n : ℤ in cofinite, ∑ j ∈ α.support, (α.coeff j).eval (T (2 * n)) * J (n + j) = 0 := by
  classical
  obtain ⟨g, P, hg, hP, hPE⟩ := (mem_extendedRecurrenceIdeal_iff variableSquare _ _).1
    (hα.span_eq ▸ Ideal.mem_span_singleton_self
      (toLocalized variableSquare (normalOrdered variableSquare laurentComplexification α)))
  have hinj : Function.Injective laurentComplexification := fun a b hab => by
    ext i
    simpa [laurentComplexification] using congrArg (fun p : ℂ[T;T⁻¹] => p.coeff i) hab
  have hpow : ∀ n : ℤ, ((variableSquare ^ n : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = T (2 * n) := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, variableSquare, IsUnit.unit_spec, ← T_add,
        mul_add, mul_one]
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, ih, Units.mul_inv_eq_iff_eq_mul, variableSquare,
        IsUnit.unit_spec, ← T_add]
      ring_nf
  have hv : Function.Injective fun n : ℤ => (T (2 * n) : ℂ[T;T⁻¹]) := fun a b hab => by
    have := congrArg LaurentPolynomial.degree hab
    simp only [LaurentPolynomial.degree_T, WithBot.coe_inj] at this
    omega
  rw [eventually_cofinite]
  refine (g.roots.toFinset.finite_toSet.preimage hv.injOn).subset fun n hn => ?_
  by_contra hn'
  refine hn (hinj ?_)
  have e := congrFun hP n
  rw [toLocalized_injective variableSquare (show toLocalized variableSquare P =
      toLocalized variableSquare (term variableSquare (toLaurent g) 0 *
        normalOrdered variableSquare laurentComplexification α) by
    rw [hPE, map_mul, toLocalized_polynomial]), map_mul, Module.End.mul_apply, act_term, add_zero,
    LaurentPolynomial.eval₂_toLaurent, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at e
  have e' := e.resolve_left fun e0 => hn' (by
    rw [hpow] at e0
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg]
    exact e0)
  rw [normalOrdered, Polynomial.sum_def, map_sum, LinearMap.sum_apply, Finset.sum_apply] at e'
  rw [map_sum, map_zero, ← e']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [act_term, LaurentPolynomial.eval₂_toLaurent, smul_eq_mul, map_mul, Polynomial.eval₂_map,
    RingHom.id_comp, ← Polynomial.eval₂_at_apply]
  congr 2
  rw [hpow, laurentComplexification, T, T, AddMonoidAlgebra.mapRingHom_single, map_one]

end Canon

end
