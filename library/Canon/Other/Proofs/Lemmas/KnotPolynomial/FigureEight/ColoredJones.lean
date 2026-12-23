import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Trefoil.ColoredJones

/-!
# The coloured Jones function of the figure eight

The figure eight is the closure of `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹`, whose cut state sum is a double sum. A
transformation of its inner sum and one summation of Chu–Vandermonde type turn it into Habiro's
sum: times `A² - A⁻²` it is `∑ₖ ∏ᵢ (A^(2i) - A^(-2i))`, `i` running from `n - k` to `n + k`.

## Main results

* `Canon.FigureEight.innerSum_eq`, `Canon.FigureEight.outerSum_eq`
* `Canon.FigureEight.qSub_one_mul_coloredJones`
-/

noncomputable section

open LaurentPolynomial Finset

namespace Canon.FigureEight

open Trefoil (qSub)

/-- The parameter `A²` of the Gaussian binomials, in the bracket variable. -/
abbrev twoUnit : (ℤ[T;T⁻¹])ˣ := (isUnit_T 2).unit

theorem val_twoUnit_zpow (k : ℤ) : ((twoUnit ^ k : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (2 * k) := by
  rw [show twoUnit = laurentVariable ^ (2 : ℤ) from
    Units.ext (QHolonomicity.val_laurentVariable_zpow 2).symm, ← zpow_mul,
    QHolonomicity.val_laurentVariable_zpow]

/-- The product of `A^(2i) - A^(-2i)` over the `k` integers `i` from `m` on. -/
def qProd (m : ℤ) (k : ℕ) : ℤ[T;T⁻¹] := ∏ i ∈ range k, qSub (m + i)

theorem qProd_zero (m : ℤ) : qProd m 0 = 1 := prod_range_zero _

theorem qProd_succ (m : ℤ) (k : ℕ) : qProd m (k + 1) = qProd m k * qSub (m + k) :=
  prod_range_succ _ k

theorem qProd_succ' (m : ℤ) (k : ℕ) : qProd m (k + 1) = qSub m * qProd (m + 1) k := by
  rw [qProd, prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  refine congrArg _ (prod_congr rfl fun i _ => congrArg qSub ?_)
  push_cast
  ring

theorem qProd_add (m : ℤ) (a b : ℕ) : qProd m (a + b) = qProd m a * qProd (m + a) b := by
  rw [qProd, prod_range_add]
  exact congrArg _ (prod_congr rfl fun i _ => congrArg qSub (by push_cast; ring))

/-- The summand of index `a` of the inner sum, with parameters `N` and `s`. -/
def innerTerm (b : ℕ) (N s : ℤ) (a : ℕ) : ℤ[T;T⁻¹] :=
  (-1) ^ a * T (-(a : ℤ) ^ 2 - a * (2 * N + 2 * b - 1 + 4 * s)) * qBinom twoUnit b a *
    qProd (N - b) (b - a)

/-- The summand of index `j` of the transformed inner sum. -/
def transformedTerm (b : ℕ) (N s : ℤ) (j : ℕ) : ℤ[T;T⁻¹] :=
  (-1) ^ (b + j) *
      T (((b : ℤ) - j) * ((b : ℤ) - j + 1 - 2 * N) - 2 * (j : ℤ) ^ 2 - 2 * s * j) *
    qBinom twoUnit b j * qProd (N + s) j

theorem sum_innerTerm_succ (b : ℕ) (N s : ℤ) :
    ∑ a ∈ range (b + 2), innerTerm (b + 1) N s a =
      qSub (N - b - 1) * ∑ a ∈ range (b + 1), innerTerm b N s a -
        T (-2 * N - 4 * b - 4 * s - 2) * ∑ a ∈ range (b + 1), innerTerm b (N - 1) (s + 1) a := by
  have h0 : innerTerm (b + 1) N s 0 = qSub (N - b - 1) * innerTerm b N s 0 := by
    simp only [innerTerm, Nat.sub_zero, qProd_succ', qBinom_zero_right, Nat.cast_zero,
      Nat.cast_succ, sub_add_eq_sub_sub, sub_add_cancel]
    ring_nf
  have hs : ∀ a ∈ range (b + 1), innerTerm (b + 1) N s (a + 1) =
      qSub (N - b - 1) * innerTerm b N s (a + 1) -
        T (-2 * N - 4 * b - 4 * s - 2) * innerTerm b (N - 1) (s + 1) a := fun a ha => by
    have hab : a ≤ b := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have e₁ : qBinom twoUnit b (a + 1) * qProd (N - b - 1) (b - a) =
        qBinom twoUnit b (a + 1) * (qSub (N - b - 1) * qProd (N - b) (b - (a + 1))) := by
      rcases hab.eq_or_lt with rfl | hlt
      · rw [qBinom_eq_zero_of_lt _ (Nat.lt_succ_self a), zero_mul, zero_mul]
      · rw [show b - a = b - (a + 1) + 1 by omega, qProd_succ', sub_add_cancel]
    simp only [innerTerm, qBinom_succ_succ, val_twoUnit_zpow, Nat.cast_succ, Nat.succ_sub_succ,
      pow_succ (-1 : ℤ[T;T⁻¹])]
    rw [show N - ((b : ℤ) + 1) = N - b - 1 by ring, show N - 1 - (b : ℤ) = N - b - 1 by ring]
    set x := -((a : ℤ) + 1) ^ 2 - ((a : ℤ) + 1) * (2 * N + 2 * ((b : ℤ) + 1) - 1 + 4 * s)
    have t₁ : (T x : ℤ[T;T⁻¹]) * T (2 * ((a : ℤ) + 1)) =
        T (-((a : ℤ) + 1) ^ 2 - ((a : ℤ) + 1) * (2 * N + 2 * b - 1 + 4 * s)) := by
      rw [← T_add]; congr 1; ring
    have t₂ : (T x : ℤ[T;T⁻¹]) * T (2 * ((a : ℤ) - b)) = T (-2 * N - 4 * b - 4 * s - 2) *
        T (-(a : ℤ) ^ 2 - a * (2 * (N - 1) + 2 * b - 1 + 4 * (s + 1))) := by
      rw [← T_add, ← T_add]; congr 1; ring
    linear_combination -((-1 : ℤ[T;T⁻¹]) ^ a * qBinom twoUnit b (a + 1) *
        qProd (N - b - 1) (b - a)) * t₁ -
      ((-1 : ℤ[T;T⁻¹]) ^ a * qBinom twoUnit b a * qProd (N - b - 1) (b - a)) * t₂ -
      ((-1 : ℤ[T;T⁻¹]) ^ a *
        T (-((a : ℤ) + 1) ^ 2 - ((a : ℤ) + 1) * (2 * N + 2 * b - 1 + 4 * s))) * e₁
  have hz : innerTerm b N s (b + 1) = 0 := by simp [innerTerm, qBinom_eq_zero_of_lt]
  rw [sum_range_succ', sum_congr rfl hs, h0, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_range_succ' (innerTerm b N s) b, mul_add, sum_range_succ (fun a => innerTerm b N s (a + 1)),
    hz, add_zero]
  ring

theorem sum_transformedTerm_succ (b : ℕ) (N s : ℤ) :
    ∑ j ∈ range (b + 2), transformedTerm (b + 1) N s j =
      qSub (N - b - 1) * ∑ j ∈ range (b + 1), transformedTerm b N s j -
        T (-2 * N - 4 * b - 4 * s - 2) *
          ∑ j ∈ range (b + 1), transformedTerm b (N - 1) (s + 1) j := by
  let u : ℕ → ℤ[T;T⁻¹] := fun j => T (2 * b + 2 - 2 * N) * transformedTerm b N s j
  let v : ℕ → ℤ[T;T⁻¹] := fun j => T (2 * N - 2 * b - 2) * transformedTerm b N s j -
    T (-2 * N - 4 * b - 4 * s - 2) * transformedTerm b (N - 1) (s + 1) j
  have h0 : transformedTerm (b + 1) N s 0 = -u 0 := by
    simp only [u, transformedTerm, add_zero, pow_succ (-1 : ℤ[T;T⁻¹]), qBinom_zero_right,
      Nat.cast_succ,
      Nat.cast_zero, qProd_zero, mul_one]
    have t : (T (2 * b + 2 - 2 * N) : ℤ[T;T⁻¹]) *
        T (((b : ℤ) - 0) * ((b : ℤ) - 0 + 1 - 2 * N) - 2 * 0 ^ 2 - 2 * s * 0) =
          T (((b : ℤ) + 1 - 0) * ((b : ℤ) + 1 - 0 + 1 - 2 * N) - 2 * 0 ^ 2 - 2 * s * 0) := by
      rw [← T_add]; congr 1; ring
    linear_combination (-1 : ℤ[T;T⁻¹]) ^ b * t
  have hs : ∀ j, transformedTerm (b + 1) N s (j + 1) = -u (j + 1) + v j := fun j => by
    simp only [u, v, transformedTerm, qBinom_succ_succ, val_twoUnit_zpow, Nat.cast_succ,
      qProd_succ, show b + 1 + (j + 1) = b + j + 1 + 1 by omega,
      show b + (j + 1) = b + j + 1 by omega, pow_succ (-1 : ℤ[T;T⁻¹])]
    rw [show N - 1 + (s + 1) = N + s by ring]
    set x := ((b : ℤ) + 1 - ((j : ℤ) + 1)) * ((b : ℤ) + 1 - ((j : ℤ) + 1) + 1 - 2 * N) -
      2 * ((j : ℤ) + 1) ^ 2 - 2 * s * ((j : ℤ) + 1)
    have t₁ : (T x : ℤ[T;T⁻¹]) * T (2 * ((j : ℤ) + 1)) = T (2 * b + 2 - 2 * N) *
        T (((b : ℤ) - ((j : ℤ) + 1)) * ((b : ℤ) - ((j : ℤ) + 1) + 1 - 2 * N) -
          2 * ((j : ℤ) + 1) ^ 2 - 2 * s * ((j : ℤ) + 1)) := by
      rw [← T_add, ← T_add]; congr 1; ring
    have t₂ : (T x : ℤ[T;T⁻¹]) * T (2 * ((j : ℤ) - b)) * T (2 * (N + s + j)) =
        T (2 * N - 2 * b - 2) * T (((b : ℤ) - j) * ((b : ℤ) - j + 1 - 2 * N) - 2 * (j : ℤ) ^ 2 -
          2 * s * j) := by
      rw [← T_add, ← T_add, ← T_add]; congr 1; ring
    have t₃ : (T x : ℤ[T;T⁻¹]) * T (2 * ((j : ℤ) - b)) * T (-2 * (N + s + j)) =
        T (-2 * N - 4 * b - 4 * s - 2) * T (((b : ℤ) - j) * ((b : ℤ) - j + 1 - 2 * (N - 1)) -
          2 * (j : ℤ) ^ 2 - 2 * (s + 1) * j) := by
      rw [← T_add, ← T_add, ← T_add]; congr 1; ring
    simp only [qSub]
    linear_combination ((-1 : ℤ[T;T⁻¹]) ^ (b + j) * qBinom twoUnit b (j + 1) * qProd (N + s) j *
        (T (2 * (N + s + j)) - T (-2 * (N + s + j)))) * t₁ +
      ((-1 : ℤ[T;T⁻¹]) ^ (b + j) * qBinom twoUnit b j * qProd (N + s) j) * (t₂ - t₃)
  have hz : u (b + 1) = 0 := by simp [u, transformedTerm, qBinom_eq_zero_of_lt]
  rw [sum_range_succ', sum_congr rfl fun j _ => hs j, h0, sum_add_distrib, sum_neg_distrib]
  calc -∑ j ∈ range (b + 1), u (j + 1) + ∑ j ∈ range (b + 1), v j + -u 0
      = -∑ j ∈ range (b + 1), u j + ∑ j ∈ range (b + 1), v j := by
        rw [sum_range_succ' u b, sum_range_succ (fun j => u (j + 1)), hz, add_zero]; ring
    _ = _ := by
        simp only [u, v, sum_sub_distrib, ← mul_sum, qSub]
        ring_nf

/-- The transformation of the inner sum. -/
theorem innerSum_eq : ∀ (b : ℕ) (N s : ℤ),
    ∑ a ∈ range (b + 1), innerTerm b N s a = ∑ j ∈ range (b + 1), transformedTerm b N s j
  | 0, N, s => by simp [innerTerm, transformedTerm, qProd_zero]
  | b + 1, N, s => by
    rw [sum_innerTerm_succ, sum_transformedTerm_succ, innerSum_eq b, innerSum_eq b]

/-- The summand of index `d` of the outer sum. -/
def outerTerm (M j d : ℕ) : ℤ[T;T⁻¹] :=
  (-1) ^ d * T ((d : ℤ) * (2 * M - 2 * j - 3) - (d : ℤ) ^ 2) * qBinom twoUnit (j + d) d *
    qProd ((M : ℤ) - d + 1) d

theorem sum_outerTerm_succ (M : ℕ) (j : ℕ) :
    ∑ d ∈ range (M + 2), outerTerm (M + 1) (j + 1) d = (∑ d ∈ range (M + 2), outerTerm (M + 1) j d)
      - T (2 * M - 4 * j - 6) * qSub ((M : ℤ) + 1) * ∑ d ∈ range (M + 1), outerTerm M (j + 1) d
        := by
  have h0 : outerTerm (M + 1) (j + 1) 0 = outerTerm (M + 1) j 0 := by
    simp [outerTerm, qProd_zero]
  have hs : ∀ d, outerTerm (M + 1) (j + 1) (d + 1) = outerTerm (M + 1) j (d + 1) -
      T (2 * M - 4 * j - 6) * qSub ((M : ℤ) + 1) * outerTerm M (j + 1) d := fun d => by
    simp only [outerTerm, show j + 1 + (d + 1) = j + 1 + d + 1 by omega,
      show j + (d + 1) = j + 1 + d by omega, qBinom_succ_succ, val_twoUnit_zpow,
      pow_succ (-1 : ℤ[T;T⁻¹]), Nat.cast_succ, qProd_succ]
    push_cast
    rw [show (M : ℤ) + 1 - ((d : ℤ) + 1) + 1 = M - d + 1 by ring,
      show (M : ℤ) - d + 1 + d = M + 1 by ring]
    set x := ((d : ℤ) + 1) * (2 * ((M : ℤ) + 1) - 2 * ((j : ℤ) + 1) - 3) - ((d : ℤ) + 1) ^ 2
    have t₁ : (T x : ℤ[T;T⁻¹]) * T (2 * ((d : ℤ) + 1)) =
        T (((d : ℤ) + 1) * (2 * ((M : ℤ) + 1) - 2 * j - 3) - ((d : ℤ) + 1) ^ 2) := by
      rw [← T_add]; congr 1; ring
    have t₂ : (T x : ℤ[T;T⁻¹]) * T (2 * ((d : ℤ) - ((j : ℤ) + 1 + d))) = T (2 * M - 4 * j - 6) *
        T ((d : ℤ) * (2 * M - 2 * ((j : ℤ) + 1) - 3) - (d : ℤ) ^ 2) := by
      rw [← T_add, ← T_add]; congr 1; ring
    linear_combination -((-1 : ℤ[T;T⁻¹]) ^ d * qProd ((M : ℤ) - d + 1) d * qSub ((M : ℤ) + 1)) *
      (qBinom twoUnit (j + 1 + d) (d + 1) * t₁ + qBinom twoUnit (j + 1 + d) d * t₂)
  rw [sum_range_succ', sum_congr rfl fun d _ => hs d, h0, sum_sub_distrib, ← mul_sum,
    sum_range_succ' (outerTerm (M + 1) j)]
  ring

/-- The outer sum. -/
theorem outerSum_eq : ∀ M j : ℕ,
    ∑ d ∈ range (M + 1), outerTerm M j d = T (-4 * M * ((j : ℤ) + 1))
  | 0, j => by simp [outerTerm, qProd_zero]
  | M + 1, j => by
    induction j with
    | zero =>
      have hs : ∀ d, outerTerm (M + 1) 0 (d + 1) =
          -(T (2 * M - 2) * qSub ((M : ℤ) + 1)) * outerTerm M 0 d := fun d => by
        simp only [outerTerm, zero_add, qBinom_self, mul_one, pow_succ (-1 : ℤ[T;T⁻¹]),
          Nat.cast_succ, qProd_succ, Nat.cast_zero]
        rw [show (M : ℤ) + 1 - ((d : ℤ) + 1) + 1 = M - d + 1 by ring,
          show (M : ℤ) - d + 1 + d = M + 1 by ring]
        have t : (T (((d : ℤ) + 1) * (2 * ((M : ℤ) + 1) - 2 * 0 - 3) - ((d : ℤ) + 1) ^ 2) :
            ℤ[T;T⁻¹]) = T (2 * M - 2) * T ((d : ℤ) * (2 * M - 2 * 0 - 3) - (d : ℤ) ^ 2) := by
          rw [← T_add]; congr 1; ring
        rw [t]
        ring
      rw [sum_range_succ', sum_congr rfl fun d _ => hs d, ← mul_sum, outerSum_eq M 0]
      simp only [outerTerm, qSub, qProd_zero, qBinom_zero_right, pow_zero, Nat.cast_zero,
        Nat.cast_succ, zero_mul, mul_one, one_mul, mul_sub, sub_mul, neg_mul, ← T_add]
      ring_nf
    | succ j ih =>
      rw [sum_outerTerm_succ, ih, outerSum_eq M (j + 1)]
      simp only [qSub, Nat.cast_succ, mul_sub, sub_mul, ← T_add]
      ring_nf

/-- The outer sum after the transformation of the inner one, with a weight `C` on the index of
the transformed sum. -/
theorem qSub_mul_sum_transformedTerm (n : ℕ) (C : ℕ → ℤ[T;T⁻¹]) :
    qSub n * ∑ b ∈ range n, T (4 * n - 4 + 4 * n * b - 2 * (b : ℤ) ^ 2 - 6 * b) *
        qProd ((n : ℤ) - b) b * ∑ j ∈ range (b + 1), C j * transformedTerm b n 1 j =
      ∑ j ∈ range n, qProd ((n : ℤ) - j) (2 * j + 1) * C j := by
  simp only [mul_sum]
  rw [sum_comm' (t' := range n) (s' := fun j => Ico j n) fun b j => by
    simp only [mem_range, mem_Ico]; omega]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 + j := ⟨n - 1 - j, by omega⟩
  rw [sum_Ico_eq_sum_range, show M + 1 + j - j = M + 1 by omega]
  have hterm : ∀ d ∈ range (M + 1), qSub ((M + 1 + j : ℕ) : ℤ) *
      (T (4 * ((M + 1 + j : ℕ) : ℤ) - 4 + 4 * ((M + 1 + j : ℕ) : ℤ) * ((j + d : ℕ) : ℤ) -
          2 * ((j + d : ℕ) : ℤ) ^ 2 - 6 * ((j + d : ℕ) : ℤ)) *
        qProd (((M + 1 + j : ℕ) : ℤ) - ((j + d : ℕ) : ℤ)) (j + d) *
          (C j * transformedTerm (j + d) ((M + 1 + j : ℕ) : ℤ) 1 j)) =
      C j * qProd ((M : ℤ) + 1) (2 * j + 1) * T (4 * M * ((j : ℤ) + 1)) * outerTerm M j d := by
    intro d _
    rw [transformedTerm, outerTerm, add_comm j d, qProd_add, show qBinom twoUnit (d + j) j =
      qBinom twoUnit (d + j) d by rw [← qBinom_symm twoUnit (Nat.le_add_right d j),
        Nat.add_sub_cancel_left]]
    push_cast
    rw [show (M : ℤ) + 1 + j - (d + j) = M - d + 1 by ring,
      show (M : ℤ) - d + 1 + d = M + 1 by ring,
      show 2 * j + 1 = j + (1 + j) by omega, qProd_add, qProd_add, show qProd ((M : ℤ) + 1 + j) 1 =
        qSub (M + 1 + j) by simp [qProd],
      show (-1 : ℤ[T;T⁻¹]) ^ (d + j + j) = (-1) ^ d by
        rw [add_assoc, pow_add, ← two_mul, pow_mul]; simp]
    have t : (T (4 * ((M : ℤ) + 1 + j) - 4 + 4 * ((M : ℤ) + 1 + j) * ((d : ℤ) + j) -
          2 * ((d : ℤ) + j) ^ 2 - 6 * ((d : ℤ) + j)) : ℤ[T;T⁻¹]) *
        T (((d : ℤ) + j - j) * ((d : ℤ) + j - j + 1 - 2 * ((M : ℤ) + 1 + j)) - 2 * (j : ℤ) ^ 2 -
          2 * j) =
        T (4 * M * ((j : ℤ) + 1)) * T ((d : ℤ) * (2 * M - 2 * j - 3) - (d : ℤ) ^ 2) := by
      rw [← T_add, ← T_add]; congr 1; ring
    push_cast
    linear_combination (C j * (-1 : ℤ[T;T⁻¹]) ^ d * qBinom twoUnit (d + j) d *
      qProd ((M : ℤ) + 1) j *
      qProd ((M : ℤ) - d + 1) d * qProd ((M : ℤ) + 1 + j + 1) j * qSub (M + 1 + j)) * t
  rw [sum_congr rfl hterm, ← mul_sum, outerSum_eq, mul_assoc, ← T_add]
  push_cast
  ring_nf
  simp [T_zero]

open MelvinMorton BraidWord

/-- The braid word `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹`. -/
abbrev word : BraidWord 3 :=
  [(⟨0, by omega⟩, true), (⟨1, by omega⟩, false), (⟨0, by omega⟩, true), (⟨1, by omega⟩, false)]

theorem reverse_figureEight_isIso_word :
    LinkDiagram.figureEight.reverse.IsIso word.closureDiagram :=
  ⟨by decide +kernel, show Fin 4 ≃ Fin 4 from Equiv.swap 1 3, by decide +kernel, by decide +kernel⟩

theorem word_isKnotDiagram : word.closureDiagram.IsKnotDiagram := by
  show word.closureDiagram.numComponents = 1
  decide +kernel

theorem word_isTouched (p : Fin 3) : word.IsTouched p := by
  revert p
  unfold BraidWord.IsTouched BraidWord.Touches
  decide

theorem word_isAscending : IsAscending word := fun a x b h => by
  match a, h with
  | [], h => exact .inl (by rw [← (List.cons.inj h).1])
  | y :: a, h =>
    obtain ⟨hy, -⟩ := List.cons.inj h
    exact .inr ⟨y, List.mem_cons_self, by subst hy; have := x.1.isLt; simp only; omega⟩

/-- The crossing of a letter. -/
abbrev cr (c : Fin 4) : Fin word.closureDiagram.numCrossings := ⟨c, c.isLt⟩

/-- The labelling of the summand `(a, b)`: `a` on the upper edge entering the first and the last
crossing and on the lower one entering the third, `b` on the lower edge entering the second and
the last. -/
def label (a b : ℕ) (v : Fin word.closureDiagram.numCrossings × Bool) : ℕ :=
  if v = (cr 1, false) ∨ v = (cr 3, false) then b
  else if v = (cr 0, true) ∨ v = (cr 2, false) ∨ v = (cr 3, true) then a else 0

theorem nextVisit_word :
    word.closureDiagram.nextVisit (cr 0, false) = (cr 1, true) ∧
      word.closureDiagram.nextVisit (cr 0, true) = (cr 2, false) ∧
      word.closureDiagram.nextVisit (cr 1, false) = (cr 2, true) ∧
      word.closureDiagram.nextVisit (cr 1, true) = (cr 3, false) ∧
      word.closureDiagram.nextVisit (cr 2, false) = (cr 3, true) ∧
      word.closureDiagram.nextVisit (cr 2, true) = (cr 0, false) ∧
      word.closureDiagram.nextVisit (cr 3, false) = (cr 0, true) ∧
      word.closureDiagram.nextVisit (cr 3, true) = (cr 1, false) := by
  decide +kernel

theorem label_values (a b : ℕ) :
    label a b (cr 0, false) = 0 ∧ label a b (cr 0, true) = a ∧ label a b (cr 1, false) = b ∧
      label a b (cr 1, true) = 0 ∧ label a b (cr 2, false) = a ∧ label a b (cr 2, true) = 0 ∧
      label a b (cr 3, false) = b ∧ label a b (cr 3, true) = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact if_pos (by decide)
    | exact (if_neg (by decide)).trans (if_pos (by decide))
    | exact (if_neg (by decide)).trans (if_neg (by decide))

theorem eq_label {l : Fin word.closureDiagram.numCrossings × Bool → ℕ}
    (hl : IsFlow word.closureDiagram l) (h0 : l (cr 0, false) = 0) :
    l (cr 0, true) ≤ l (cr 1, false) ∧ l = label (l (cr 0, true)) (l (cr 1, false)) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := nextVisit_word
  have h1 := hl (cr 0)
  have h2 := hl (cr 1)
  have h3 := hl (cr 2)
  have h4 := hl (cr 3)
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  rw [e5, e6] at h3
  rw [e7, e8] at h4
  refine ⟨by omega, funext fun ⟨c, o⟩ => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := label_values (l (cr 0, true)) (l (cr 1, false))
  obtain ⟨k, rfl⟩ : ∃ k, c = cr k := ⟨⟨c, c.isLt⟩, rfl⟩
  match k, o with
  | 0, false => rw [a1]; omega
  | 0, true => rw [a2]
  | 1, false => rw [a3]
  | 1, true => rw [a4]; omega
  | 2, false => rw [a5]; omega
  | 2, true => rw [a6]; omega
  | 3, false => rw [a7]; omega
  | 3, true => rw [a8]; omega

theorem edgeAt_word (hw : ∀ p, word.IsTouched p) : edgeAt hw 0 0 = (cr 0, false) := by
  have ht : Touches word (cr 0) 0 := by
    unfold BraidWord.Touches
    decide
  rw [edgeAt, crossingFrom_eq hw (c := cr 0) (Nat.zero_le _) ht fun j _ hj =>
    absurd hj (Nat.not_lt_zero _)]
  rfl

theorem axisTurning_word :
    axisTurning word (cr 0, true) = -1 ∧ axisTurning word (cr 1, false) = -1 ∧
      axisTurning word (cr 1, true) = 0 ∧ axisTurning word (cr 2, false) = 0 ∧
      axisTurning word (cr 2, true) = 0 ∧ axisTurning word (cr 3, false) = 0 ∧
      axisTurning word (cr 3, true) = 0 := by
  unfold axisTurning IsFirst
  refine ⟨if_pos ?_, if_pos ?_, if_neg ?_, if_neg ?_, if_neg ?_, if_neg ?_, if_neg ?_⟩ <;>
    (unfold BraidWord.Touches visitPos; decide +kernel)

/-- The product over `i < k` of the lowering factors as a product of consecutive differences. -/
theorem prod_loweringFactor (n : ℤ) (pos : Bool) (b k : ℕ) :
    ∏ i ∈ range k, loweringFactor laurentVariable (laurentVariable ^ n) pos b i =
      (if pos then 1 else (-1) ^ k) * qProd (n - b) k := by
  have h : ∀ i : ℕ, loweringFactor laurentVariable (laurentVariable ^ n) pos b i =
      (if pos then 1 else -1) * qSub (n - b + i) := fun i => by
    simp only [loweringFactor, ← zpow_mul, ← zpow_add, qSub,
      QHolonomicity.val_laurentVariable_zpow]
    ring_nf
  rw [prod_congr rfl fun i _ => h i, prod_mul_distrib, prod_const, card_range, qProd]
  cases pos <;> simp

/-- The summand of labels `(a, b)`. -/
theorem colourStateWeight_label (hw : ∀ p, word.IsTouched p) (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    colourStateWeight word.closureDiagram laurentVariable (laurentVariable ^ (n : ℤ))
        (axisTurning word) (edgeAt hw 0 0) (label a b) =
      T (4 * n - 4 + 4 * n * b - 2 * (b : ℤ) ^ 2 - 6 * b) * qProd ((n : ℤ) - b) b *
        innerTerm b n 1 a := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := nextVisit_word
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := label_values a b
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := axisTurning_word
  have hpos : word.closureDiagram.isPositive (cr 0) = true ∧
      word.closureDiagram.isPositive (cr 1) = false ∧
      word.closureDiagram.isPositive (cr 2) = true ∧
      word.closureDiagram.isPositive (cr 3) = false := by
    decide +kernel
  obtain ⟨p0, p1, p2, p3⟩ := hpos
  rw [edgeAt_word hw]
  unfold colourStateWeight LinkDiagram.stateWeight
  have hu : ∀ g : Fin word.closureDiagram.numCrossings → ℤ[T;T⁻¹],
      ∏ c, g c = g (cr 0) * g (cr 1) * g (cr 2) * g (cr 3) := fun g => Fin.prod_univ_four g
  have hu' : ∀ g : Fin word.closureDiagram.numCrossings × Bool → ℤ[T;T⁻¹], ∏ v, g v =
      g (cr 0, true) * g (cr 0, false) * (g (cr 1, true) * g (cr 1, false)) *
        (g (cr 2, true) * g (cr 2, false)) * (g (cr 3, true) * g (cr 3, false)) := fun g => by
    rw [Fintype.prod_prod_type, hu, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool,
      Fintype.prod_bool]
  rw [hu]
  erw [hu']
  simp only [p0, p1, p2, p3, e1, e2, e3, e4, e5, e6, e7, e8]
  have hne : ∀ k o, (k ≠ 0 ∨ o = true) →
      ((cr k, o) : Fin word.closureDiagram.numCrossings × Bool) ≠ (cr 0, false) := by decide
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, Function.update_self, Function.update_of_ne,
    hne 0 true (.inr rfl), hne 1 true (.inr rfl), hne 2 true (.inr rfl), hne 3 true (.inr rfl),
    hne 1 false (.inl (by decide)), hne 2 false (.inl (by decide)),
    hne 3 false (.inl (by decide)), ne_eq, not_false_eq_true, Pi.one_apply]
  erw [s1, s2, s3, s4, s5, s6, s7]
  have hu2 : laurentVariable ^ 2 = twoUnit := by
    rw [← zpow_natCast]
    exact Units.ext (QHolonomicity.val_laurentVariable_zpow 2)
  simp only [colourWeight, colourEntry, edgeWeight, leadingUnit, entryShift, prod_loweringFactor,
    hab, Nat.zero_le, zero_add, add_zero, le_refl, and_self, if_true, qBinom_self,
    qBinom_zero_right, Nat.sub_self, Nat.sub_zero, qProd_zero, pow_zero, mul_one, one_mul,
    Nat.add_comm b a, reduceIte, Bool.false_eq_true, hu2, qBinom_symm twoUnit hab, innerTerm,
    ← zpow_mul, ← zpow_add, QHolonomicity.val_laurentVariable_zpow, mul_zero, neg_zero, zpow_zero]
  have key : ∀ (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ : ℤ) (B P Q : ℤ[T;T⁻¹]),
      T x₁ * (T x₂ * ((-1) ^ b * P)) * T x₃ * (T x₄ * B * ((-1) ^ (b - a) * Q)) *
          (T x₅ * (T x₆ * T x₇) * (T x₈ * T x₉) * (T x₁₀ * T x₁₁)) =
        T (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉ + x₁₀ + x₁₁) * P *
          ((-1) ^ a * B * Q) := fun _ _ _ _ _ _ _ _ _ _ _ B P Q => by
    have h : (-1 : ℤ[T;T⁻¹]) ^ b * (-1) ^ (b - a) = (-1) ^ a := by
      rw [← pow_add, show b + (b - a) = a + 2 * (b - a) by omega, pow_add, pow_mul]
      simp
    simp only [T_add]
    rw [← h]
    ring
  rw [key]
  have t : ∀ {x y : ℤ} (B P Q : ℤ[T;T⁻¹]),
      x = 4 * n - 4 + 4 * n * b - 2 * (b : ℤ) ^ 2 - 6 * b + y →
      T x * P * ((-1) ^ a * B * Q) =
        T (4 * n - 4 + 4 * n * b - 2 * (b : ℤ) ^ 2 - 6 * b) * P * ((-1) ^ a * T y * B * Q) :=
    fun B P Q h => by rw [h, T_add]; ring
  refine t _ _ _ ?_
  push_cast [Nat.cast_sub hab]
  ring

theorem bracketQInt_mul (n : ℕ) : qSub 1 * bracketQInt (n : ℤ) = qSub n := by
  have hu : (isUnit_T (R := ℤ) 2).unit = laurentVariable ^ (2 : ℤ) :=
    Units.ext (QHolonomicity.val_laurentVariable_zpow 2).symm
  have h := sub_inv_mul_qNat (laurentVariable ^ (2 : ℤ)) n
  rw [← zpow_mul, ← zpow_mul, ← zpow_neg] at h
  simp only [QHolonomicity.val_laurentVariable_zpow] at h
  rw [qSub, qSub, bracketQInt, qInt_natCast, hu]
  convert h using 3 <;> ring_nf

/-- Habiro's sum for the figure eight in colour `n`, times `A² - A⁻²`. -/
def figureEightSum (n : ℕ) : ℤ[T;T⁻¹] := ∑ k ∈ range n, qProd ((n : ℤ) - k) (2 * k + 1)

/-- The figure eight in colour `n`. -/
theorem qSub_one_mul_coloredJones (n : ℕ) :
    qSub 1 * LinkDiagram.figureEight.coloredJones n = figureEightSum n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Nonempty LinkDiagram.figureEight.Component := Fintype.card_pos_iff.1 (by decide +kernel)
    rw [Nat.cast_zero, LinkDiagram.coloredJones, LinkDiagram.coloredBracket,
      LinkDiagram.decoratedBracket]
    simp [figureEightSum]
  rw [← LinkDiagram.coloredJones_reverse, reverse_figureEight_isIso_word.coloredJones_eq,
    coloredJones_closureDiagram (by norm_num : 2 ≤ 3) word_isKnotDiagram
      (kauffmanBracket_cable_closureDiagram word_isTouched (by norm_num) word_isAscending)
      (⟨0, hn⟩ : Fin n)]
  set hw := isTouched_of_isKnotDiagram (by norm_num : 2 ≤ 3) word_isKnotDiagram
  have hsum : ∑ l ∈ cutBox word.closureDiagram (edgeAt hw 0 0) n,
      colourStateWeight word.closureDiagram laurentVariable (laurentVariable ^ (n : ℤ))
        (axisTurning word) (edgeAt hw 0 0) l =
      ∑ p ∈ (range n).sigma fun b => range (b + 1),
        colourStateWeight word.closureDiagram laurentVariable (laurentVariable ^ (n : ℤ))
          (axisTurning word) (edgeAt hw 0 0) (label p.2 p.1) := by
    refine (sum_of_injOn (fun p : (_ : ℕ) × ℕ => label p.2 p.1)
      (fun p _ q _ h => ?_) (fun p hp => ?_) (fun l hl hl' => ?_) fun _ _ => rfl).symm
    · obtain ⟨-, a2, a3, -⟩ := label_values p.2 p.1
      obtain ⟨-, b2, b3, -⟩ := label_values q.2 q.1
      exact Sigma.ext (a3.symm.trans ((congrFun h _).trans b3))
        (heq_of_eq (a2.symm.trans ((congrFun h _).trans b2)))
    · obtain ⟨hb, ha⟩ := mem_sigma.1 hp
      rw [mem_range] at hb ha
      refine mem_cutBox.2 ⟨fun v => ?_, ?_⟩
      · refine lt_of_le_of_lt (?_ : label p.2 p.1 v ≤ p.1) hb
        unfold label
        split_ifs <;> omega
      · exact (congrArg (label p.2 p.1) (edgeAt_word hw)).trans (label_values p.2 p.1).1
    · refine colourStateWeight_eq_zero _ _ _ fun hflow => hl' ?_
      obtain ⟨h1, h2⟩ := mem_cutBox.1 hl
      obtain ⟨hle, he⟩ := eq_label hflow ((congrArg l (edgeAt_word hw)).symm.trans h2)
      exact ⟨⟨l (cr 1, false), l (cr 0, true)⟩,
        mem_sigma.2 ⟨mem_range.2 (h1 _), mem_range.2 (Nat.lt_succ_of_le hle)⟩, he.symm⟩
  erw [hsum]
  rw [sum_sigma, ← mul_assoc, bracketQInt_mul, sum_congr rfl fun b _ => (sum_congr rfl fun a ha =>
    colourStateWeight_label hw n (Nat.lt_succ_iff.1 (mem_range.1 ha))).trans ((mul_sum _ _
      _).symm.trans
      (congrArg _ (innerSum_eq b n 1)))]
  have h := qSub_mul_sum_transformedTerm n fun _ => 1
  simp only [one_mul, mul_one] at h
  exact h

end Canon.FigureEight

end
