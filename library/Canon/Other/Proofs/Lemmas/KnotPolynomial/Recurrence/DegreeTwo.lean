import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateKnotSlopes
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Normalisation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesDegree
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Eventually
import Mathlib.Algebra.Polynomial.Reverse

/-!
# A recurrence polynomial of quadratic breadth has degree at least two

At the powers of `t` a polynomial in `M` has a breadth that is eventually affine in the exponent,
with the same slope in both directions. A recurrence of first order of an odd sequence can be read
in both directions, so the breadth of the sequence then grows at most affinely. For a non-trivial
knot with an adequate diagram it grows quadratically.

## Main results

* `Canon.exists_exponentBreadth_add_eq`
* `Canon.two_le_natDegree_of_isAdequate`
-/

noncomputable section

open Polynomial LaurentPolynomial Filter

namespace Canon

/-- The breadth of a Laurent polynomial, its highest less its lowest exponent. -/
def exponentBreadth (f : ℤ[T;T⁻¹]) : ℤ := f.degree.unbotD 0 + (invert f).degree.unbotD 0

/-- The breadth is four times the difference of the extreme degrees in `q`. -/
theorem exponentBreadth_eq (f : ℤ[T;T⁻¹]) :
    (exponentBreadth f : ℚ) = 4 * (maxQDegree f - minQDegree f) := by
  rw [exponentBreadth, maxQDegree, minQDegree]
  push_cast
  ring

/-- Breadths add in products. -/
theorem exponentBreadth_mul {f g : ℤ[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) :
    exponentBreadth (f * g) = exponentBreadth f + exponentBreadth g := by
  rw [exponentBreadth, exponentBreadth, exponentBreadth, map_mul, unbotD_degree_mul hf hg,
    unbotD_degree_mul (by simpa using hf) (by simpa using hg)]
  ring

/-- Negation keeps the breadth. -/
theorem exponentBreadth_neg (f : ℤ[T;T⁻¹]) : exponentBreadth (-f) = exponentBreadth f := by
  have h : ∀ g : ℤ[T;T⁻¹], (-g).degree = g.degree := fun g => by
    simp only [LaurentPolynomial.degree, AddMonoidAlgebra.coeff_neg, Finsupp.support_neg]
  rw [exponentBreadth, exponentBreadth, map_neg, h, h]

/-- Monomials have no breadth. -/
theorem exponentBreadth_T_mul (k : ℤ) {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) :
    exponentBreadth (T k * f) = exponentBreadth f := by
  rw [exponentBreadth_mul (isUnit_T k).ne_zero hf]
  simp [exponentBreadth]

/-- A nonzero polynomial at a high power of `t` has a top exponent affine in the power. -/
theorem exists_unbotD_degree_eval_T {p : (ℤ[T;T⁻¹])[X]} (hp : p ≠ 0) :
    ∃ (c : ℤ) (M : ℤ), ∀ m : ℤ, M ≤ m → p.eval (T m) ≠ 0 ∧
      (p.eval (T m)).degree.unbotD 0 = m * p.natDegree + c := by
  classical
  have htop : ∀ i, ∃ (e a : ℤ), (p.coeff i ≠ 0 → a ≠ 0) ∧ HasTopTerm (p.coeff i) e a := fun i => by
    rcases eq_or_ne (p.coeff i) 0 with h | h
    · exact ⟨0, 0, fun h' => absurd h h', by rw [h]; exact hasTopTerm_zero 0⟩
    · obtain ⟨a, ha, he⟩ := exists_hasTopTerm_of_ne_zero h
      exact ⟨_, a, fun _ => ha, he⟩
  choose e a ha he using htop
  obtain ⟨M, hM⟩ := ((Finset.range p.natDegree).image fun i => e i - e p.natDegree).bddAbove
  refine ⟨e p.natDegree, max M 0 + 1, fun m hm => ?_⟩
  have hlead : a p.natDegree ≠ 0 := ha _ (by simpa using hp)
  have hsum : HasTopTerm (p.eval (T m)) (e p.natDegree + p.natDegree * m)
      (∑ i ∈ Finset.range (p.natDegree + 1), if i = p.natDegree then a i else 0) := by
    rw [Polynomial.eval_eq_sum_range]
    refine hasTopTerm_sum _ fun i hi => ?_
    have h1 := (he i).mul (hasTopTerm_C_mul_T (1 : ℤ) ((i : ℤ) * m))
    rw [map_one, one_mul, mul_one] at h1
    rw [T_pow]
    rcases eq_or_ne i p.natDegree with rfl | hne
    · simpa using h1
    · rw [if_neg hne]
      refine h1.of_lt ?_
      have hi' : i < p.natDegree :=
        lt_of_le_of_ne (Finset.mem_range_succ_iff.1 hi) hne
      have h2 : e i - e p.natDegree ≤ M :=
        hM (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi'))
      have h3 : m ≤ ((p.natDegree : ℤ) - i) * m :=
        le_mul_of_one_le_left (by omega) (by omega)
      have := le_max_left M 0
      linarith [sub_mul (p.natDegree : ℤ) (i : ℤ) m]
  rw [Finset.sum_ite_eq', if_pos (Finset.self_mem_range_succ _)] at hsum
  refine ⟨hsum.ne_zero hlead, ?_⟩
  rw [hsum.degree_eq hlead, WithBot.unbotD_coe]
  ring

/-- The value at `T (-m)` is a monomial times that of the reversed polynomial at `T m`. -/
theorem eval_T_neg (p : (ℤ[T;T⁻¹])[X]) (m : ℤ) :
    p.eval (T (-m)) = T (-(m * p.natDegree)) * p.reverse.eval (T m) := by
  have : Invertible (T (-m) : ℤ[T;T⁻¹]) := ⟨T m, by rw [← T_add, add_neg_cancel, T_zero],
    by rw [← T_add, neg_add_cancel, T_zero]⟩
  have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id _) (T (-m) : ℤ[T;T⁻¹]) p
  rw [show ⅟(T (-m) : ℤ[T;T⁻¹]) = T m from invOf_eq_right_inv (by rw [← T_add, neg_add_cancel,
      T_zero]), T_pow] at h
  change p.reverse.eval (T m) * _ = p.eval (T (-m)) at h
  rw [← h, mul_comm]
  ring_nf

/-- At high powers of `t` the breadth of a nonzero polynomial is affine in the power, with slope
its span in `M`. -/
theorem exists_exponentBreadth_eval_T {p : (ℤ[T;T⁻¹])[X]} (hp : p ≠ 0) :
    ∃ (c : ℤ) (M : ℤ), ∀ m : ℤ, M ≤ m → p.eval (T m) ≠ 0 ∧
      exponentBreadth (p.eval (T m)) = m * ((p.natDegree : ℤ) - p.natTrailingDegree) + c := by
  set q := p.map (invert (R := ℤ)).toRingHom
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff (invert (R := ℤ)).injective).2 hp
  obtain ⟨c₁, M₁, h₁⟩ := exists_unbotD_degree_eval_T hp
  obtain ⟨c₂, M₂, h₂⟩ := exists_unbotD_degree_eval_T
    (mt Polynomial.reverse_eq_zero.1 hq : q.reverse ≠ 0)
  refine ⟨c₁ + c₂, max M₁ M₂, fun m hm => ?_⟩
  obtain ⟨hne, hd₁⟩ := h₁ m (le_of_max_le_left hm)
  obtain ⟨hne', hd₂⟩ := h₂ m (le_of_max_le_right hm)
  refine ⟨hne, ?_⟩
  have hinv : invert (p.eval (T m)) = T (-(m * q.natDegree)) * q.reverse.eval (T m) := by
    rw [← eval_T_neg, Polynomial.eval_map, ← invert_T]
    exact (Polynomial.eval₂_at_apply (invert (R := ℤ)).toRingHom (T m)).symm
  have hdeg : q.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (invert (R := ℤ)).injective _
  have htr : q.natTrailingDegree = p.natTrailingDegree := by
    rw [natTrailingDegree_eq_support_min' hq, natTrailingDegree_eq_support_min' hp]
    congr 1
    exact Polynomial.support_map_of_injective p (invert (R := ℤ)).injective
  rw [exponentBreadth, hinv, unbotD_degree_mul (isUnit_T _).ne_zero hne', hd₁, hd₂,
    LaurentPolynomial.degree_T, WithBot.unbotD_coe, Polynomial.reverse_natDegree, hdeg, htr,
    Nat.cast_sub (Polynomial.natTrailingDegree_le_natDegree p)]
  ring

/-- At low powers of `t` the breadth of a nonzero polynomial is affine in the power, with slope
minus its span in `M`. -/
theorem exists_exponentBreadth_eval_T_neg {p : (ℤ[T;T⁻¹])[X]} (hp : p ≠ 0) :
    ∃ (c : ℤ) (M : ℤ), ∀ m : ℤ, M ≤ m → p.eval (T (-m)) ≠ 0 ∧
      exponentBreadth (p.eval (T (-m))) = m * ((p.natDegree : ℤ) - p.natTrailingDegree) + c := by
  obtain ⟨c, M, h⟩ := exists_exponentBreadth_eval_T (mt Polynomial.reverse_eq_zero.1 hp : p.reverse
      ≠ 0)
  refine ⟨c, M, fun m hm => ?_⟩
  obtain ⟨hne, hs⟩ := h m hm
  rw [eval_T_neg]
  refine ⟨mul_ne_zero (isUnit_T _).ne_zero hne, ?_⟩
  rw [exponentBreadth_T_mul _ hne, hs, Polynomial.reverse_natDegree,
      Polynomial.natTrailingDegree_reverse,
    Nat.cast_sub (Polynomial.natTrailingDegree_le_natDegree p)]
  simp

/-- An odd sequence with a recurrence of first order has at large colours a breadth that grows by
a constant. -/
theorem exists_exponentBreadth_add_eq {J : ℤ → ℤ[T;T⁻¹]} {α : (ℤ[T;T⁻¹])[X][X]}
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (J n)) α)
    (hodd : ∀ n, J (-n) = -J n) (hne : ∀ n : ℕ, 1 ≤ n → J n ≠ 0) (hdeg : α.natDegree ≤ 1) :
    ∃ (N : ℕ) (c : ℤ), ∀ n : ℕ, N ≤ n → exponentBreadth (J (n + 1 : ℕ)) =
        exponentBreadth (J n) + c := by
  classical
  set a := α.coeff 1
  set b := α.coeff 0
  have hrel : ∀ᶠ n : ℤ in cofinite,
      a.eval (T (2 * n)) * J (n + 1) + b.eval (T (2 * n)) * J n = 0 := by
    filter_upwards [eventually_sum_eq_zero hα] with n hn
    have hsub : α.support ⊆ {0, 1} := fun j hj => by
      have := Polynomial.le_natDegree_of_mem_supp _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [Finset.sum_subset hsub fun j _ hj => by
        rw [Polynomial.notMem_support_iff.1 hj, Polynomial.eval_zero, zero_mul],
      Finset.sum_pair zero_ne_one] at hn
    simpa [a, b, add_comm] using hn
  have hpos : ∀ᶠ n : ℕ in atTop,
      a.eval (T (2 * (n : ℤ))) * J (n + 1) + b.eval (T (2 * (n : ℤ))) * J n = 0 :=
    Nat.cofinite_eq_atTop ▸ Nat.cast_injective.tendsto_cofinite.eventually hrel
  have hneg : ∀ᶠ n : ℕ in atTop,
      a.eval (T (-(2 * n + 2 : ℤ))) * J n + b.eval (T (-(2 * n + 2 : ℤ))) * J (n + 1) = 0 := by
    rw [← Nat.cofinite_eq_atTop]
    have hinj : Function.Injective fun n : ℕ => -(n : ℤ) - 1 := fun x y h => by
      simp only [sub_left_inj, neg_inj, Nat.cast_inj] at h
      exact h
    filter_upwards [hinj.tendsto_cofinite.eventually hrel] with n hn
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, hodd,
      show -(n : ℤ) - 1 = -((n : ℤ) + 1) by ring, hodd,
      show 2 * -((n : ℤ) + 1) = -(2 * n + 2) by ring] at hn
    linear_combination -hn
  have hb : b ≠ 0 := fun h => hα.coeff_zero_ne_zero (by rw [show α.coeff 0 = 0 from h,
    Polynomial.map_zero])
  have ha : a ≠ 0 := fun h => by
    obtain ⟨c, M, hbM⟩ := exists_exponentBreadth_eval_T hb
    obtain ⟨k, ⟨hk, hk1⟩, hkM⟩ := ((hpos.and (eventually_ge_atTop 1)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M))).exists
    rw [h, Polynomial.eval_zero, zero_mul, zero_add, mul_eq_zero] at hk
    exact (hbM _ (by omega)).1 (hk.resolve_right (hne k hk1))
  obtain ⟨ca, Ma, hA⟩ := exists_exponentBreadth_eval_T ha
  obtain ⟨cb, Mb, hB⟩ := exists_exponentBreadth_eval_T hb
  obtain ⟨ca', Ma', hA'⟩ := exists_exponentBreadth_eval_T_neg ha
  obtain ⟨cb', Mb', hB'⟩ := exists_exponentBreadth_eval_T_neg hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hpos.and hneg).and ((eventually_ge_atTop 1).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max (max Ma Mb) (max Ma' Mb'))))))
  set A := (a.natDegree : ℤ) - a.natTrailingDegree
  set B := (b.natDegree : ℤ) - b.natTrailingDegree
  have key : ∀ n : ℕ, N ≤ n → exponentBreadth (J (n + 1 : ℕ)) + (2 * n * A + ca) =
      exponentBreadth (J n) + (2 * n * B + cb) ∧
      exponentBreadth (J n) + ((2 * n + 2) * A + ca') = exponentBreadth (J (n + 1 : ℕ)) + ((2 * n +
          2) * B + cb') := by
    intro n hn
    obtain ⟨⟨h1, h2⟩, hn1, hM⟩ := hN n hn
    simp only [max_le_iff] at hM
    obtain ⟨hA0, hAs⟩ := hA (2 * n) (by omega)
    obtain ⟨hB0, hBs⟩ := hB (2 * n) (by omega)
    obtain ⟨hA0', hAs'⟩ := hA' (2 * n + 2) (by omega)
    obtain ⟨hB0', hBs'⟩ := hB' (2 * n + 2) (by omega)
    have hJ1 : J ((n : ℤ) + 1) ≠ 0 := by exact_mod_cast hne (n + 1) n.succ_pos
    have e1 := congrArg exponentBreadth (eq_neg_of_add_eq_zero_left h1)
    have e2 := congrArg exponentBreadth (eq_neg_of_add_eq_zero_left h2)
    rw [exponentBreadth_neg, exponentBreadth_mul hA0 hJ1, exponentBreadth_mul hB0 (hne n hn1), hAs,
        hBs] at e1
    rw [exponentBreadth_neg, exponentBreadth_mul hA0' (hne n hn1), exponentBreadth_mul hB0' hJ1,
        hAs', hBs'] at e2
    push_cast
    constructor <;> linarith
  have hAB : A = B := by
    obtain ⟨h1, h2⟩ := key N le_rfl
    obtain ⟨h3, h4⟩ := key (N + 1) N.le_succ
    push_cast at h1 h2 h3 h4
    linarith
  refine ⟨N, cb - ca, fun n hn => ?_⟩
  obtain ⟨h1, -⟩ := key n hn
  rw [hAB] at h1
  linarith

/-- The recurrence polynomial of a non-trivial knot with an adequate diagram has degree at least
two. -/
theorem two_le_natDegree_of_isAdequate {K : Knot} (hK : ¬K.1.IsUnknot) {D D₀ : LinkDiagram}
    (hD : D.Represents K.1) (hD₀ : D₀.Represents K.1) (had : D₀.IsAdequate)
    {α : (ℤ[T;T⁻¹])[X][X]}
    (hα : IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (D.coloredJones n)) α) :
    2 ≤ α.natDegree := by
  by_contra! hlt
  have hk := hD.isKnotDiagram_iff.2 K.2
  have hk₀ := hD₀.isKnotDiagram_iff.2 K.2
  have heq : ∀ n : ℤ, D.coloredJones n = D₀.coloredJones n :=
    LinkDiagram.coloredJones_eq_of_isIsotopic hD hD₀ (Link.isIsotopic_refl _) hk
  obtain ⟨N, c, hc⟩ := exists_exponentBreadth_add_eq hα (LinkDiagram.coloredJones_neg hk)
    (fun n hn => by rw [heq]; exact LinkDiagram.coloredJones_ne_zero_of_isAAdequate had.1 hn)
    (by omega)
  have hS : ∀ n : ℕ, 1 ≤ n → (exponentBreadth (D.coloredJones n) : ℚ) =
      4 * (((D₀.numPositive : ℚ) + D₀.numNegative) / 2 * (n : ℚ) ^ 2 +
        (((D₀.stateCircles Finset.univ : ℚ) - D₀.numCrossings) / 2 -
          ((D₀.numCrossings : ℚ) - D₀.stateCircles ∅) / 2) * n +
        (((D₀.numNegative : ℚ) - D₀.stateCircles Finset.univ) / 2 -
          ((D₀.stateCircles ∅ : ℚ) - D₀.numPositive) / 2)) := fun n hn => by
    rw [exponentBreadth_eq, heq, LinkDiagram.maxQDegree_coloredJones_of_isBAdequate had.2 hn,
      LinkDiagram.minQDegree_coloredJones_of_isAAdequate had.1 hn]
    ring
  have h0 := congrArg (Int.cast : ℤ → ℚ) (hc (N + 1) N.le_succ)
  have h1 := congrArg (Int.cast : ℤ → ℚ) (hc (N + 2) (by omega))
  rw [hS _ (by omega), Int.cast_add, hS _ (by omega)] at h0 h1
  have hpos : 0 < D₀.numCrossings := hD₀.numCrossings_pos K.2 hK
  have hsum : (D₀.numPositive : ℚ) + D₀.numNegative = D₀.numCrossings := by
    exact_mod_cast D₀.numPositive_add_numNegative
  have : (0 : ℚ) < D₀.numCrossings := by exact_mod_cast hpos
  push_cast at h0 h1
  nlinarith

end Canon

end
