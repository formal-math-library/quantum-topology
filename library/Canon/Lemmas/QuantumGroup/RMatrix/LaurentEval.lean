/-
Laurent polynomials inside Laurent series, and their evaluation at one.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.Series

/-!
# Evaluating an identity of Laurent series at `z = 1`

For a ring `B`, not necessarily commutative, the Laurent polynomials `AddMonoidAlgebra B ℤ` embed
into the Laurent series `HahnSeries ℤ B` (`QuantumGroup.polyToSeries`) and can be evaluated at
`z = 1` (`QuantumGroup.polyEval`), both by ring homomorphisms.  A series
`QuantumGroup.scaledSeries d t` with only finitely many non-zero terms is a Laurent polynomial
(`scaledSeries_eq_polyToSeries`), so a commutation relation between Laurent polynomials and a
product of such series can be evaluated at `z = 1`
(`list_prod_sum_mul_eq_of_scaledSeries`).
-/

namespace QuantumGroup

open HahnSeries

variable (B : Type*) [Ring B]

/-- The ring homomorphism from the Laurent polynomials over `B` to the Laurent series over `B`:
it sends `b z^a` to the monomial `single a b`. -/
noncomputable def polyToSeries : AddMonoidAlgebra B ℤ →+* HahnSeries ℤ B :=
  AddMonoidAlgebra.liftNCRingHom (C : B →+* HahnSeries ℤ B)
    (laurentMonomial B (AddMonoidHom.id ℤ)) (fun b a => by
      change C b * single _ 1 = single _ 1 * C b
      rw [C_apply, single_mul_single, single_mul_single, zero_add, add_zero, mul_one, one_mul])

/-- The evaluation of a Laurent polynomial over `B` at `z = 1`: the sum of its coefficients, a
ring homomorphism. -/
noncomputable def polyEval : AddMonoidAlgebra B ℤ →+* B :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id B) (1 : Multiplicative ℤ →* B)
    (fun _ _ => Commute.one_right _)

variable {B}

/-- The Laurent series of the monomial `b z^a`. -/
theorem polyToSeries_single (a : ℤ) (b : B) :
    polyToSeries B (AddMonoidAlgebra.single a b) = single a b := by
  change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single a b) = _
  rw [AddMonoidAlgebra.liftNC_single]
  change C b * single a 1 = _
  rw [C_apply, single_mul_single, zero_add, mul_one]

/-- The coefficients of the Laurent series of a Laurent polynomial are its coefficients. -/
theorem coeff_polyToSeries (P : AddMonoidAlgebra B ℤ) (a : ℤ) :
    (polyToSeries B P).coeff a = P.coeff a := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, coeff_add, hx, hy, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | single c b =>
    rw [polyToSeries_single, coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a = c
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm]

/-- The Laurent polynomials embed into the Laurent series. -/
theorem polyToSeries_injective : Function.Injective (polyToSeries B) := fun P Q h =>
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun a => by
    rw [← coeff_polyToSeries, h, coeff_polyToSeries])

/-- The value at `z = 1` of the monomial `b z^a` is `b`. -/
theorem polyEval_single (a : ℤ) (b : B) : polyEval B (AddMonoidAlgebra.single a b) = b := by
  change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single a b) = _
  rw [AddMonoidAlgebra.liftNC_single]
  simp

/-- A series `∑_n t n z^(d n)` whose terms vanish from `T` on is a Laurent polynomial. -/
theorem scaledSeries_eq_polyToSeries {d : ℤ} (hd : 0 < d) (t : ℕ → B) (T : ℕ)
    (ht : ∀ n, T ≤ n → t n = 0) :
    scaledSeries d t =
      polyToSeries B (∑ n ∈ Finset.range T, AddMonoidAlgebra.single (d * n) (t n)) := by
  ext m
  rw [map_sum, coeff_sum]
  by_cases hm : ∃ n : ℕ, m = d * n
  · obtain ⟨n, rfl⟩ := hm
    rw [coeff_scaledSeries_mul hd]
    by_cases hn : n < T
    · rw [Finset.sum_eq_single n]
      · rw [polyToSeries_single, coeff_single_same]
      · intro n' _ hn'
        rw [polyToSeries_single, coeff_single_of_ne]
        intro h
        exact hn' (by exact_mod_cast (mul_left_cancel₀ hd.ne' h).symm)
      · intro h
        exact absurd (Finset.mem_range.mpr hn) h
    · rw [ht n (not_lt.mp hn)]
      refine (Finset.sum_eq_zero fun n' hn' => ?_).symm
      rw [polyToSeries_single, coeff_single_of_ne]
      intro h
      have : n = n' := by exact_mod_cast mul_left_cancel₀ hd.ne' h
      exact hn (this ▸ Finset.mem_range.mp hn')
  · rw [coeff_scaledSeries_eq_zero hd t fun n hn => hm ⟨n, hn⟩]
    refine (Finset.sum_eq_zero fun n' _ => ?_).symm
    rw [polyToSeries_single, coeff_single_of_ne]
    intro h
    exact hm ⟨n', h⟩

/-- **Evaluation at `z = 1` of a commutation relation.**  If the Laurent polynomials `P`, `P'`
satisfy `P * ∏_r (∑_n t_r n z^(d_r n)) = ∏_r (∑_n t_r n z^(d_r n)) * P'` in the Laurent series,
where `d_r > 0` and the terms `t_r n` vanish from `T` on, then
`P(1) * ∏_r (∑_(n < T) t_r n) = ∏_r (∑_(n < T) t_r n) * P'(1)`. -/
theorem list_prod_sum_mul_eq_of_scaledSeries {N : ℕ} (d : Fin N → ℤ) (hd : ∀ r, 0 < d r)
    (t : Fin N → ℕ → B) (T : ℕ) (ht : ∀ r n, T ≤ n → t r n = 0) (P P' : AddMonoidAlgebra B ℤ)
    (h : polyToSeries B P * (List.ofFn fun r => scaledSeries (d r) (t r)).prod =
      (List.ofFn fun r => scaledSeries (d r) (t r)).prod * polyToSeries B P') :
    polyEval B P * (List.ofFn fun r => ∑ n ∈ Finset.range T, t r n).prod =
      (List.ofFn fun r => ∑ n ∈ Finset.range T, t r n).prod * polyEval B P' := by
  set Q : AddMonoidAlgebra B ℤ := (List.ofFn fun r =>
    ∑ n ∈ Finset.range T, AddMonoidAlgebra.single (d r * n) (t r n)).prod with hQ
  have h1 : polyToSeries B Q = (List.ofFn fun r => scaledSeries (d r) (t r)).prod := by
    rw [hQ, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
    exact (scaledSeries_eq_polyToSeries (hd r) (t r) T (ht r)).symm
  have h2 : polyEval B Q = (List.ofFn fun r => ∑ n ∈ Finset.range T, t r n).prod := by
    rw [hQ, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
    rw [Function.comp_apply, map_sum]
    exact Finset.sum_congr rfl fun n _ => polyEval_single _ _
  rw [← h1, ← map_mul, ← map_mul] at h
  rw [← h2, ← map_mul, ← map_mul, polyToSeries_injective h]

end QuantumGroup
