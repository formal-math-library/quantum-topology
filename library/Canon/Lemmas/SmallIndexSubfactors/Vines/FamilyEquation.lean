import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.ChainParameter
import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.TranslateBound
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.CoeffLists

/-!
# From the relation at the end of a chain to the equation of a family of translates

A finished graph behind a chain of depths `0, …, n` gives `σ(d) S (n + 1) = τ(d) S n` with
integer polynomials `σ`, `τ` and the Chebyshev values `S`. With `d = q + q⁻¹` and `x = q ^ 2`
this is `x ^ (n + 2) g(x) = g'(x)`, `g'` the reversed `g`, after a factor that is positive for
`q > 1` is cancelled. One check of coefficient lists establishes this for all `n` at once, so the
theorem on families of translates bounds `n` when `d ^ 2` is cyclotomic.

## Main definitions

* `SmallIndexSubfactors.Vines.equationCheck`: the check of `σ`, `τ`, `g` and the factor.
* `SmallIndexSubfactors.Vines.familyLengths`: the lengths that a family leaves open.

## Main results

* `SmallIndexSubfactors.Vines.equation_of_chain_relation`: the equation.
* `SmallIndexSubfactors.Vines.mem_familyLengths`: the bound on the length.
-/

open Polynomial GapArithmetic

namespace SmallIndexSubfactors

namespace Vines

/-- A coefficient list with zeros between the entries. -/
def spreadCoeffs : List ℤ → List ℤ
  | [] => []
  | c :: l => c :: 0 :: spreadCoeffs l

/-- A coefficient list filled up with zeros. -/
def padCoeffs (k : ℕ) (l : List ℤ) : List ℤ :=
  l ++ List.replicate (k - l.length) 0

/-- Two coefficient lists give one polynomial. -/
def sameCoeffs (l m : List ℤ) : Bool :=
  (addCoeffs l (m.map Neg.neg)).all (· == 0)

/-- The check that `σ`, `τ` lead to the equation of `g`: in `q`, with `A`, `B` the symmetrised
`σ`, `τ`, it is `q A - B = q c G` and `A - q B = c G'` with `G`, `G'` the values of `g` and its
reverse at `q ^ 2`, and the expansion of `c` at `q = 1` has no negative and some positive
coefficient. -/
def equationCheck (σ τ g c : List ℤ) : Bool :=
  let k := max σ.length τ.length
  let A := Translates.symCoeffs (padCoeffs k σ)
  let B := Translates.symCoeffs (padCoeffs k τ)
  sameCoeffs (addCoeffs (0 :: A) (B.map Neg.neg)) (0 :: mulCoeffs c (spreadCoeffs g)) &&
    sameCoeffs (addCoeffs A ((0 :: B).map Neg.neg)) (mulCoeffs c (spreadCoeffs g.reverse)) &&
    ((compCoeffs c [1, 1]).all (fun e => decide (0 ≤ e)) &&
      (compCoeffs c [1, 1]).any fun e => decide (0 < e))

/-- The lengths of the parity of a family, from `r` on, that its check leaves open: those before
the first translate and those of the listed translates. -/
def familyLengths (F : Translates.Family) (r : ℕ) : List ℕ :=
  (((List.range F.m₀).filter fun n => n % 2 == F.m₀ % 2) ++
    F.exc.map fun j => F.m₀ + 2 * j).filter fun n => decide (r ≤ n)

/-- The value of a spread list. -/
theorem aeval_spreadCoeffs {R : Type*} [CommRing R] (x : R) : ∀ l,
    aeval x (coeffPoly (spreadCoeffs l)) = aeval (x ^ 2) (coeffPoly l)
  | [] => by simp [spreadCoeffs, coeffPoly]
  | c :: l => by
    simp [spreadCoeffs, coeffPoly, aeval_spreadCoeffs x l]
    ring

/-- Padding does not change the polynomial. -/
theorem coeffPoly_padCoeffs (k : ℕ) (l : List ℤ) : coeffPoly (padCoeffs k l) = coeffPoly l := by
  rw [padCoeffs]
  induction l generalizing k with
  | nil =>
    exact Translates.coeffPoly_eq_zero _ fun c hc => List.eq_of_mem_replicate (by simpa using hc)
  | cons a l ih =>
    rw [List.cons_append, coeffPoly, coeffPoly, show k - (a :: l).length = k - 1 - l.length by
      simp only [List.length_cons]; omega, ih]

/-- Lists that pass `sameCoeffs` have one value. -/
theorem aeval_eq_of_sameCoeffs {R : Type*} [CommRing R] {l m : List ℤ}
    (h : sameCoeffs l m = true) (x : R) : aeval x (coeffPoly l) = aeval x (coeffPoly m) := by
  have h0 := Translates.coeffPoly_eq_zero _ fun c hc => beq_iff_eq.1 (List.all_eq_true.1 h c hc)
  rw [coeffPoly_addCoeffs, coeffPoly_map_neg, add_neg_eq_zero] at h0
  rw [h0]

/-- A list without negative and with a positive entry is positive at positive numbers. -/
theorem aeval_coeffPoly_pos {x : ℝ} (hx : 0 < x) : ∀ {l : List ℤ}, (∀ e ∈ l, 0 ≤ e) →
    (∃ e ∈ l, 0 < e) → 0 < aeval x (coeffPoly l) := by
  have hnn : ∀ l : List ℤ, (∀ e ∈ l, 0 ≤ e) → 0 ≤ aeval x (coeffPoly l) := by
    intro l
    induction l with
    | nil => simp [coeffPoly]
    | cons a l ih =>
      intro h
      have h1 := ih fun e he => h e (List.mem_cons_of_mem _ he)
      have h2 : (0 : ℝ) ≤ a := Int.cast_nonneg (h a List.mem_cons_self)
      simp only [coeffPoly, eq_intCast, map_add, map_intCast, map_mul, aeval_X, ge_iff_le]
      positivity
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h ⟨e, he, hpos⟩
    have h' := fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [coeffPoly, map_add, map_mul, aeval_X, eq_intCast, map_intCast]
    rcases List.mem_cons.1 he with rfl | he
    · exact add_pos_of_pos_of_nonneg (Int.cast_pos.2 hpos) (mul_nonneg hx.le (hnn l h'))
    · exact add_pos_of_nonneg_of_pos (Int.cast_nonneg (h a List.mem_cons_self))
        (mul_pos hx (ih h' ⟨e, he, hpos⟩))

/-- **The equation of a family.** Checked coefficient lists turn the relation at the end of a
chain of depths `0, …, n` into `x ^ (n + 2) g(x) = g'(x)` for `x = q ^ 2`. -/
theorem equation_of_chain_relation {σ τ g c : List ℤ} (h : equationCheck σ τ g c = true) {q : ℝ}
    (hq : 1 < q) {n : ℕ}
    (hrel : aeval (q + q⁻¹) (coeffPoly σ) * cheb (q + q⁻¹) (n + 1) =
      aeval (q + q⁻¹) (coeffPoly τ) * cheb (q + q⁻¹) n) :
    (q ^ 2) ^ (n + 2) * aeval (q ^ 2) (coeffPoly g) = aeval (q ^ 2) (coeffPoly g.reverse) := by
  have hq0 : 0 < q := by linarith
  simp only [equationCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, hnn, hp⟩ := h
  have e1 := aeval_eq_of_sameCoeffs h1 q
  have e2 := aeval_eq_of_sameCoeffs h2 q
  simp only [coeffPoly_addCoeffs, coeffPoly_map_neg, coeffPoly_mulCoeffs, coeffPoly, map_add,
    map_mul, map_neg, aeval_X, map_zero, zero_add, aeval_spreadCoeffs] at e1 e2
  have hlen : ∀ l : List ℤ, l.length ≤ max σ.length τ.length →
      q * aeval q (coeffPoly (Translates.symCoeffs (padCoeffs (max σ.length τ.length) l))) =
        q ^ max σ.length τ.length * aeval (q + q⁻¹) (coeffPoly l) := fun l hl => by
    rw [Translates.aeval_symCoeffs hq0.ne', coeffPoly_padCoeffs, padCoeffs, List.length_append,
      List.length_replicate, Nat.add_sub_cancel' hl]
  have hA := hlen σ (le_max_left _ _)
  have hB := hlen τ (le_max_right _ _)
  have hc : 0 < aeval q (coeffPoly c) := by
    have := aeval_coeffPoly_pos (x := q - 1) (by linarith) hnn hp
    rwa [aeval_coeffPoly_compCoeffs, show aeval (q - 1) (coeffPoly [1, 1]) = q by
      simp [coeffPoly]] at this
  refine mul_left_cancel₀ (mul_pos hq0 hc).ne' ?_
  have c1 := pow_mul_cheb hq0.ne' (n + 1)
  have c0 := pow_mul_cheb hq0.ne' n
  generalize aeval q (coeffPoly c) = C at *
  generalize aeval q (coeffPoly (Translates.symCoeffs
    (padCoeffs (max σ.length τ.length) σ))) = A at *
  generalize aeval q (coeffPoly (Translates.symCoeffs
    (padCoeffs (max σ.length τ.length) τ))) = B at *
  generalize aeval (q + q⁻¹) (coeffPoly σ) = s at *
  generalize aeval (q + q⁻¹) (coeffPoly τ) = t at *
  generalize q ^ max σ.length τ.length = P at *
  have key : A * ((q ^ 2) ^ (n + 2) - 1) = B * q * ((q ^ 2) ^ (n + 1) - 1) := by
    refine mul_left_cancel₀ hq0.ne' ?_
    linear_combination ((q ^ 2) ^ (n + 2) - 1) * hA - q * ((q ^ 2) ^ (n + 1) - 1) * hB -
      P * s * c1 + q * P * t * c0 + P * q ^ (n + 2) * (q - q⁻¹) * hrel
  linear_combination q * key - (q ^ 2) ^ (n + 2) * e1 + q * e2

/-- **A family bounds the length of the chain.** If checked lists lead from the relation to the
equation of a checked family of the parity of `n` and `d ^ 2` is cyclotomic, then `n` is among
the open lengths. -/
theorem mem_familyLengths {F : Translates.Family} (hF : F.check = true) {σ τ c : List ℤ}
    (h : equationCheck σ τ F.g c = true) {d : ℝ} (hd : 2 < d) {n r : ℕ} (hr : r ≤ n)
    (hpar : n % 2 = F.m₀ % 2)
    (hrel : aeval d (coeffPoly σ) * cheb d (n + 1) = aeval d (coeffPoly τ) * cheb d n)
    (hcyc : ((d ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ) : n ∈ familyLengths F r := by
  obtain ⟨q, hq, rfl⟩ := exists_eq_add_inv_self hd
  have heq := equation_of_chain_relation h hq hrel
  rw [familyLengths, List.mem_filter, List.mem_append, List.mem_filter, List.mem_range,
    decide_eq_true_eq, beq_iff_eq]
  refine ⟨?_, hr⟩
  by_contra hn
  rw [not_or, List.mem_map] at hn
  have hlt : F.m₀ ≤ n := Nat.le_of_not_lt fun hlt => hn.1 ⟨hlt, hpar⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = F.m₀ + 2 * j := ⟨(n - F.m₀) / 2, by omega⟩
  have hj : j ∉ F.exc := fun hj => hn.2 ⟨j, hj, rfl⟩
  refine F.sq_notMem_maxCyclotomic hF hj (one_lt_pow₀ hq two_ne_zero) ?_ ?_
  · rwa [show F.m₀ + 2 * (j + 1) = F.m₀ + 2 * j + 2 by ring]
  · have hq0 : q ≠ 0 := by linarith
    rwa [show (q + q⁻¹) ^ 2 = q ^ 2 + 2 + (q ^ 2)⁻¹ by field_simp; ring] at hcyc

end Vines

end SmallIndexSubfactors
