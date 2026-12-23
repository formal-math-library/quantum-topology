/-
Spans of the series of marked trivalent graphs over the rational numbers.
-/
import Canon.Jacobi.LoopPart
import Canon.Lemmas.SkeinStructure.Interface.LoopGraph
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Spans of marked loop graphs

The rational labels of the loop expansion are collected in submodules of power series over the
rational numbers, and the sequences of open diagrams that are sums of expansions of graphs with
such labels form a monoid closed under rational multiples: a coefficient is absorbed by the mark
of one edge.

## Main definitions

* `SkeinStructure.LoopExpansion.loopGraphSpan n S`: the sums of the expansions of the graphs
  with `n` loops and marks in `S`.
* `SkeinStructure.LoopExpansion.laurentExp`: `p ↦ p (e ^ x)` on rational Laurent polynomials.
* `SkeinStructure.LoopExpansion.fractionMarks a`: the series `p (e ^ x) / a`.

## Main results

* `SkeinStructure.LoopExpansion.exists_family_of_mem_loopGraphSpan`: finite families.
* `SkeinStructure.LoopExpansion.exists_polynomial_fraction`: a fraction of Laurent polynomials
  regular at `1` is one of polynomials.
* `SkeinStructure.LoopExpansion.exists_polynomial_fraction_of_eval_one`: so the labels of
  the rationality theorem are labels of the loop expansion.
-/

noncomputable section

open Jacobi

namespace SkeinStructure.LoopExpansion

section Span

variable {k : Type*} [Field k] [CharZero k]

/-- The graph `M` with new marks. -/
def withMarks (M : MarkedOpenDiagram k) (f : M.E → PowerSeries k) : MarkedOpenDiagram k :=
  { M with series := f }

omit [CharZero k] in
/-- A connected trivalent graph with at least two loops has an edge. -/
theorem nonempty_edge {M : MarkedOpenDiagram k} {n : ℕ} (hn : 2 ≤ n) (hM : M.IsLoopGraph n) :
    Nonempty M.E := by
  obtain ⟨v⟩ : Nonempty M.V := Fintype.card_pos_iff.1 (by
    have := card_vertices_of_isLoopGraph hn hM
    omega)
  cases h : M.glue (Sum.inl (v, 0)) with
  | inl y => exact absurd h (M.glue_slot _ _)
  | inr y => exact ⟨y.1⟩

/-- Multiplying one mark by a scalar multiplies the expansion by it. -/
theorem expand_withMarks_smul (M : MarkedOpenDiagram k) (e : M.E) (c : k) (d : ℕ) :
    ((withMarks M (Function.update M.series e (c • M.series e))).expand.1 d : OpenSpace k) =
      c • (M.expand.1 d : OpenSpace k) := by
  have h1 : ((withMarks M (Function.update M.series e (c • M.series e))).expand.1 d :
      OpenSpace k) =
      ∑ n ∈ (Fintype.piFinset fun _ : M.E => Finset.range (d + 1)) with
        Fintype.card M.V / 2 + ∑ e, n e = d,
        (∏ e', PowerSeries.coeff (n e') (Function.update M.series e (c • M.series e) e')) •
          M.term n := rfl
  have h2 : (M.expand.1 d : OpenSpace k) =
      ∑ n ∈ (Fintype.piFinset fun _ : M.E => Finset.range (d + 1)) with
        Fintype.card M.V / 2 + ∑ e, n e = d,
        (∏ e', PowerSeries.coeff (n e') (M.series e')) • M.term n := rfl
  rw [h1, h2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_smul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
  congr 1
  rw [Function.update_self, map_smul, smul_eq_mul, mul_assoc]
  refine congrArg (fun y => c * (PowerSeries.coeff (n e) (M.series e) * y))
    (Finset.prod_congr rfl fun e' he' => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]

/-- The sums of the series that stand for connected trivalent graphs with `n` loops whose marks
lie in `S`; rational multiples are absorbed by the marks. -/
def loopGraphSpan (n : ℕ) (S : Submodule ℚ (PowerSeries k)) : AddSubmonoid (ℕ → OpenSpace k) :=
  AddSubmonoid.closure {f | ∃ M : MarkedOpenDiagram k,
    M.IsLoopGraph n ∧ (∀ e, M.series e ∈ S) ∧ f = fun d => (M.expand.1 d : OpenSpace k)}

/-- The expansion of a graph with allowed marks lies in the span. -/
theorem expand_mem_loopGraphSpan {n : ℕ} {S : Submodule ℚ (PowerSeries k)}
    {M : MarkedOpenDiagram k} (hM : M.IsLoopGraph n) (hS : ∀ e, M.series e ∈ S) :
    (fun d => (M.expand.1 d : OpenSpace k)) ∈ loopGraphSpan n S :=
  AddSubmonoid.subset_closure ⟨M, hM, hS, rfl⟩

/-- A rational multiple of a sequence in the span lies in the span. -/
theorem smul_mem_loopGraphSpan {n : ℕ} (hn : 2 ≤ n) {S : Submodule ℚ (PowerSeries k)}
    (c : ℚ) {f : ℕ → OpenSpace k} (hf : f ∈ loopGraphSpan n S) :
    (c : k) • f ∈ loopGraphSpan n S := by
  classical
  induction hf using AddSubmonoid.closure_induction with
  | mem f hf =>
    obtain ⟨M, hM, hS, rfl⟩ := hf
    obtain ⟨e⟩ := nonempty_edge hn hM
    have h := expand_mem_loopGraphSpan (S := S)
      (M := withMarks M (Function.update M.series e ((c : k) • M.series e)))
      (isLoopGraph_remark hM _)
      fun (x : M.E) => show Function.update M.series e ((c : k) • M.series e) x ∈ S by
        by_cases hx : x = e
        · rw [hx, Function.update_self, Rat.cast_smul_eq_qsmul]
          exact S.smul_mem _ (hS e)
        · rw [Function.update_of_ne hx]
          exact hS x
    convert h using 1
    funext d
    exact (expand_withMarks_smul M e (c : k) d).symm
  | zero =>
    rw [smul_zero]
    exact zero_mem _
  | add f g _ _ hf hg =>
    rw [smul_add]
    exact add_mem hf hg

/-- A sequence in the span is the sum of the expansions of finitely many graphs with allowed
marks. -/
theorem exists_family_of_mem_loopGraphSpan {n : ℕ} {S : Submodule ℚ (PowerSeries k)}
    {f : ℕ → OpenSpace k} (hf : f ∈ loopGraphSpan n S) :
    ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram k),
      (∀ i, (M i).IsLoopGraph n) ∧ (∀ i e, (M i).series e ∈ S) ∧
        ∀ d, f d = ∑ i, ((M i).expand.1 d : OpenSpace k) := by
  obtain ⟨l, hl, rfl⟩ := AddSubmonoid.exists_list_of_mem_closure hf
  choose M hM hS hval using fun i : Fin l.length => hl _ (l.get_mem i)
  refine ⟨l.length, M, hM, hS, fun d => ?_⟩
  have h : l.sum = ∑ i : Fin l.length, l.get i := by
    rw [← List.sum_ofFn, List.ofFn_get]
  rw [h, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrFun (hval i) d

end Span

section Marks

/-- The series `p (e ^ x)` of a rational Laurent polynomial `p`. -/
def laurentExp : LaurentPolynomial ℚ →+* PowerSeries ℂ :=
  LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ)) (PowerSeries.isUnit_exp ℂ).unit

/-- The series `s` with `s a = p (e ^ x)` for a Laurent polynomial `p`. -/
def fractionMarks (a : PowerSeries ℂ) : Submodule ℚ (PowerSeries ℂ) where
  carrier := {s | ∃ p : LaurentPolynomial ℚ, s * a = laurentExp p}
  add_mem' := by
    rintro s t ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, by rw [add_mul, hp, hq, map_add]⟩
  zero_mem' := ⟨0, by rw [zero_mul, map_zero]⟩
  smul_mem' := by
    rintro c s ⟨p, hp⟩
    exact ⟨LaurentPolynomial.C c * p, by
      rw [smul_mul_assoc, hp, map_mul, Algebra.smul_def, laurentExp, LaurentPolynomial.eval₂_C]⟩

/-- Membership. -/
theorem mem_fractionMarks {a s : PowerSeries ℂ} :
    s ∈ fractionMarks a ↔ ∃ p : LaurentPolynomial ℚ, s * a = laurentExp p :=
  Iff.rfl

/-- A polynomial keeps its values. -/
theorem laurentExp_toLaurent (p : Polynomial ℚ) :
    laurentExp (Polynomial.toLaurent p) = Polynomial.aeval (PowerSeries.exp ℂ) p := by
  rw [laurentExp, LaurentPolynomial.eval₂_toLaurent, Polynomial.aeval_def, IsUnit.unit_spec]

/-- An integral Laurent polynomial read as a rational one keeps its series. -/
theorem laurentExp_intCast (A : LaurentPolynomial ℤ) :
    ∃ B : LaurentPolynomial ℚ,
      LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
        (PowerSeries.isUnit_exp ℂ).unit A = laurentExp B ∧
      LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 B =
        ((LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 A : ℤ) : ℚ) := by
  induction A using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨B, hB, hB'⟩ := hp
    obtain ⟨C, hC, hC'⟩ := hq
    exact ⟨B + C, by rw [map_add, hB, hC, map_add], by
      rw [map_add, hB', hC', map_add, Int.cast_add]⟩
  | C_mul_T j a =>
    refine ⟨LaurentPolynomial.C (a : ℚ) * LaurentPolynomial.T j, ?_, ?_⟩
    · rw [laurentExp, map_mul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C,
        LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T]
      simp
    · simp

/-- A fraction of Laurent polynomials whose denominator does not vanish at `1` is a fraction of
polynomials whose denominator does not vanish at `1`. -/
theorem exists_polynomial_fraction {A : LaurentPolynomial ℚ}
    (hA : LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 A ≠ 0) {s : PowerSeries ℂ}
    (hs : s ∈ fractionMarks (laurentExp A)) :
    ∃ p q : Polynomial ℚ, q.eval 1 ≠ 0 ∧
      s * Polynomial.aeval (PowerSeries.exp ℂ) q = Polynomial.aeval (PowerSeries.exp ℂ) p := by
  obtain ⟨P, hP⟩ := hs
  obtain ⟨a, q₀, hq₀⟩ := LaurentPolynomial.exists_T_pow A
  obtain ⟨b, p₀, hp₀⟩ := LaurentPolynomial.exists_T_pow P
  refine ⟨p₀ * Polynomial.X ^ a, q₀ * Polynomial.X ^ b, ?_, ?_⟩
  · have h : LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (Polynomial.toLaurent q₀) =
        LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (A * LaurentPolynomial.T a) := by rw [hq₀]
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, LaurentPolynomial.eval₂_T] at h
    simp only [one_zpow, Units.val_one, mul_one] at h
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
      Polynomial.eval, h]
    exact hA
  · rw [← laurentExp_toLaurent, ← laurentExp_toLaurent]
    simp only [map_mul, map_pow, Polynomial.toLaurent_X, hq₀, hp₀, LaurentPolynomial.T_pow,
      mul_one]
    rw [← mul_assoc, ← mul_assoc, hP]
    ring

/-- Labels `p (e ^ x) / A (e ^ x)`, for an integral Laurent polynomial `A` with `A (1) = 1`, are
fractions of polynomials regular at `1`. -/
theorem exists_polynomial_fraction_of_eval_one {A : LaurentPolynomial ℤ}
    (hA : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 A = 1) {s : PowerSeries ℂ}
    {p : LaurentPolynomial ℚ}
    (hs : s * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
        (PowerSeries.isUnit_exp ℂ).unit A =
      LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ))
        (PowerSeries.isUnit_exp ℂ).unit p) :
    ∃ p q : Polynomial ℚ, q.eval 1 ≠ 0 ∧
      s * Polynomial.aeval (PowerSeries.exp ℂ) q = Polynomial.aeval (PowerSeries.exp ℂ) p := by
  obtain ⟨B, hB, hB'⟩ := laurentExp_intCast A
  refine exists_polynomial_fraction (A := B) ?_ ⟨p, ?_⟩
  · rw [hB', hA, Int.cast_one]
    exact one_ne_zero
  · rw [← hB]
    exact hs

end Marks

end SkeinStructure.LoopExpansion

end
