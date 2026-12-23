/-
The expansion of the rational functions of Elias and Hogancamp in the gradings `Q`, `A`, `T`.
-/
import Canon.Lemmas.Soergel.TorusInduction.Series
import Canon.Lemmas.Soergel.TorusInduction.PairSeries

/-!
# The expansion of the family of Elias and Hogancamp

The rational function `f_v(q, a, t)` of a binary sequence `v` is an element of `ℚ(q, t, a)`, and
`HogancampMellit.expansionCoeff` reads its coefficients in the gradings `Q`, `A`, `T` after the
substitution `q = Q²`, `t = T²Q⁻²`, `a = AQ⁻²`, with `(1 - q)⁻¹` expanded as the sum of all powers
of `q`. The same three rules define the power series `EliasHogancamp.series v` in `q` over
`ℤ[a, t]`, whose coefficients in the same gradings are read by `EliasHogancamp.qatCoeff`. The two
agree: `EliasHogancamp.expansionCoeff_family`.
-/

namespace EliasHogancamp

open HogancampMellit (q expansionCoeff)

/-- **The expansion of `f_v`.** For every binary sequence `v`, the coefficient of
`Q ^ i * A ^ j * T ^ k` in the expansion of the rational function `f_v` of Elias and Hogancamp is
the coefficient of the same monomial in the power series `series v`: the series `series v` is the
expansion of `f_v` in powers of `q`. The proof is an induction along the order of Elias and
Hogancamp; on a zero sequence both sides satisfy the same recursion along the exponent of `Q`
and vanish for small exponents. -/
theorem expansionCoeff_family (v : List Bool) (i j k : ℤ) :
    expansionCoeff (family v) i j k = (qatCoeff (series v) i j k : ℚ) := by
  induction v using append_induction generalizing i j k with
  | nil =>
    rw [family_nil, series_nil, HogancampMellit.expansionCoeff_one, qatCoeff_one]
    split_ifs <;> simp
  | append_true u ih =>
    rw [family_append_true, series_append_true, HogancampMellit.expansionCoeff_t_pow_add_a_mul,
      qatCoeff_C_mul, ih, ih, Int.cast_add]
  | append_false u _ ih₀ ih₁ =>
    rw [family_append_false, series_append_false, HogancampMellit.expansionCoeff_add,
      HogancampMellit.expansionCoeff_q_mul, qatCoeff_add, qatCoeff_X_mul, ih₀, ih₁, Int.cast_add]
  | zeros u hu ih =>
    rw [family_append_false_of_not_mem hu, series_append_false_of_not_mem hu, mul_comm]
    refine HogancampMellit.eq_of_sub_two
      (r := fun i => expansionCoeff (family (true :: u) * (1 - q)⁻¹) i j k)
      (r' := fun i => ((qatCoeff (PowerSeries.mk 1 * series (true :: u)) i j k : ℤ) : ℚ))
      (fun i => ?_) ?_ ⟨-2 * j - k, fun i hi => ?_⟩ i
    · show expansionCoeff (family (true :: u) * (1 - q)⁻¹) i j k -
          expansionCoeff (family (true :: u) * (1 - q)⁻¹) (i - 2) j k =
        ((qatCoeff (PowerSeries.mk 1 * series (true :: u)) i j k : ℤ) : ℚ) -
          ((qatCoeff (PowerSeries.mk 1 * series (true :: u)) (i - 2) j k : ℤ) : ℚ)
      rw [HogancampMellit.expansionCoeff_mul_inv_one_sub_q, qatCoeff_mk_one_mul _ i j k, ih,
        Int.cast_add]
      ring
    · obtain ⟨i₀, hi₀⟩ :=
        HogancampMellit.exists_forall_lt_expansionCoeff_eq_zero (family (true :: u) * (1 - q)⁻¹)
      exact ⟨i₀, fun i hi => hi₀ i hi j k⟩
    · show ((qatCoeff (PowerSeries.mk 1 * series (true :: u)) i j k : ℤ) : ℚ) = 0
      rw [qatCoeff_eq_zero_of_lt _ hi, Int.cast_zero]

end EliasHogancamp
