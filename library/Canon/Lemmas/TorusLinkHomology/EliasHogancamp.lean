/-
The rules of the Elias–Hogancamp family, its uniqueness, and its expansion in powers of `q`.
-/
import Canon.TorusLinkHomology.EliasHogancamp
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination

/-!
# The rules of the Elias–Hogancamp family

The rational functions `EliasHogancamp.family v` satisfy the three rules of Elias and Hogancamp,
and any assignment of rational functions to binary sequences that satisfies the rules agrees with
them. The same rules have exactly one solution among the power series in `q` over `ℤ[a, t]`, the
series `EliasHogancamp.series v`: the expansion of `f_v` in powers of `q`.

## Main definitions

* `EliasHogancamp.series`: the power series in `q` over `ℤ[a, t]` that satisfy the rules, with
  `a = X 0`, `t = X 1` in `MvPolynomial (Fin 2) ℤ` and `q` the variable of the power series ring.
-/

namespace EliasHogancamp

open HogancampMellit (q t a)

/-! ### The family of rational functions -/

/-- The family of Elias and Hogancamp satisfies their three rules. -/
theorem isFamily_family : IsFamily family :=
  (Classical.choose_spec existsUnique_isFamily).1

/-- An assignment of rational functions to binary sequences that satisfies the three rules of
Elias and Hogancamp is their family. -/
theorem IsFamily.eq_family {g : List Bool → FractionRing (MvPolynomial (Fin 3) ℚ)}
    (hg : IsFamily g) : g = family :=
  (Classical.choose_spec existsUnique_isFamily).2 g hg

/-- Rule (i): the rational function of the empty sequence is `1`. -/
theorem family_nil : family [] = 1 :=
  isFamily_family.1

/-- Rule (ii): `f_{v·1} = (t ^ |v| + a) f_v`. -/
theorem family_append_true (v : List Bool) :
    family (v ++ [true]) = (t ^ v.count true + a) * family v :=
  isFamily_family.2.1 v

/-- Rule (iii): `f_{v·0} = q f_{0·v} + f_{1·v}`, for every sequence `v`. -/
theorem family_append_false (v : List Bool) :
    family (v ++ [false]) = q * family (false :: v) + family (true :: v) :=
  isFamily_family.2.2 v

/-- The third rule solved on a zero sequence, equation (4.10) of Elias and Hogancamp:
`f_{v·0} = (1 - q)⁻¹ f_{1·v}` when `v` has no one. -/
theorem family_append_false_of_not_mem {v : List Bool} (hv : true ∉ v) :
    family (v ++ [false]) = (1 - q)⁻¹ * family (true :: v) := by
  have h := family_append_false v
  rw [cons_false_eq_append_false hv] at h
  rw [eq_inv_mul_iff_mul_eq₀ HogancampMellit.one_sub_q_ne_zero]
  linear_combination h

/-- The family of Elias and Hogancamp is the solution of their rules by recursion along their
order on binary sequences. -/
theorem family_eq_solution :
    family = solution (fun v => t ^ v.count true + a) q (1 - q)⁻¹ :=
  (IsFamily.eq_family ⟨solution_nil _ _ _, solution_append_true _ _ _,
    solution_append_false _ (inv_mul_cancel₀ HogancampMellit.one_sub_q_ne_zero)⟩).symm

/-! ### The expansion in powers of `q` -/

open PowerSeries

/-- The series `f_v(q, a, t)` of a binary sequence `v`, a power series in `q` over `ℤ[a, t]`: the
solution of the three rules of Elias and Hogancamp in that ring, where the inverse of `1 - q` is
the geometric series. -/
noncomputable def series (v : List Bool) : PowerSeries (MvPolynomial (Fin 2) ℤ) :=
  solution (fun u => C (MvPolynomial.X 1 ^ u.count true + MvPolynomial.X 0)) X (mk 1) v

/-- Rule (i): the series of the empty sequence is `1`. -/
theorem series_nil : series [] = 1 :=
  solution_nil _ _ _

/-- Rule (ii): `f_{v·1} = (t ^ |v| + a) f_v`. -/
theorem series_append_true (v : List Bool) :
    series (v ++ [true]) = C (MvPolynomial.X 1 ^ v.count true + MvPolynomial.X 0) * series v :=
  solution_append_true _ _ _ v

/-- The third rule solved on a zero sequence: `f_{v·0} = (∑ k, q ^ k) f_{1·v}` when `v` has no
one. -/
theorem series_append_false_of_not_mem {v : List Bool} (hv : true ∉ v) :
    series (v ++ [false]) = mk 1 * series (true :: v) :=
  solution_append_false_of_not_mem _ _ _ hv

/-- Rule (iii): `f_{v·0} = q f_{0·v} + f_{1·v}`, for every sequence `v`. -/
theorem series_append_false (v : List Bool) :
    series (v ++ [false]) = X * series (false :: v) + series (true :: v) :=
  solution_append_false _ (mk_one_mul_one_sub_eq_one (MvPolynomial (Fin 2) ℤ)) v

/-- An assignment of power series to binary sequences that satisfies the three rules of Elias
and Hogancamp is the assignment `series`. -/
theorem eq_series_of_rules {g : List Bool → PowerSeries (MvPolynomial (Fin 2) ℤ)}
    (h₁ : g [] = 1)
    (h₂ : ∀ v, g (v ++ [true]) = C (MvPolynomial.X 1 ^ v.count true + MvPolynomial.X 0) * g v)
    (h₃ : ∀ v, g (v ++ [false]) = X * g (false :: v) + g (true :: v)) :
    g = series :=
  eq_of_rules (mk_one_mul_one_sub_eq_one (MvPolynomial (Fin 2) ℤ)) h₁ h₂ h₃ series_nil
    series_append_true series_append_false

end EliasHogancamp
