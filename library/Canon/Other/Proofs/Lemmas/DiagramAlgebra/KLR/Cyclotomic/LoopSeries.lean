import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Algebra
import Mathlib.Algebra.Polynomial.Monic

/-!
# The unmixed part of a loop

A loop around `n + 1` strands is a loop around `n` strands between two crossings. Its unmixed part
is computed from that of the smaller one: a strand of another colour multiplies the series by
`Q i j (z, x)`, one of the same colour takes the quotient by `z - x` twice, with a sign.

## Main statements

* `Canon.KLR.SizeAlgebra.topProj_crossTwice`: one step of the recursion.
* `Canon.KLR.SizeAlgebra.coeff_loopSeries`: the top coefficient and the degree of the series.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped Classical
open Polynomial

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k}

lemma divXSub_map {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (f : A →ₐ[k] B)
    (x : A) (q : Polynomial A) :
    (divXSub (k := k) x q).map f.toRingHom = divXSub (k := k) (f x) (q.map f.toRingHom) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial p r => simp [divXSub_monomial, Polynomial.map_sum]

lemma coeff_divXSub {A : Type*} [Ring A] [Algebra k A] (x : A) (q : Polynomial A) (l : ℕ) :
    (divXSub (k := k) x q).coeff l =
      q.sum fun p r => if l < p then r * x ^ (p - 1 - l) else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, hp, hq, sum_add_index]
    · simp
    · intro p r s; split_ifs <;> simp [add_mul]
  | monomial p r =>
    rw [divXSub_monomial, finsetSum_coeff, sum_monomial_index r _ (by simp)]
    simp [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]

namespace SizeAlgebra

variable {n : ℕ} {a : I → Polynomial k}

/-- Two crossings around a diagram on one strand less. -/
def crossTwice (m : SizeAlgebra P (n + 1)) : SizeAlgebra P (n + 2) :=
  T P n * addStrand P (n + 1) m * T P n

lemma crossTwice_add (m m' : SizeAlgebra P (n + 1)) :
    crossTwice (m + m') = crossTwice m + crossTwice m' := by
  simp only [crossTwice, map_add, mul_add, add_mul]

lemma topProj_mixed_shape (r s : SizeAlgebra P (n + 1)) :
    topProj P (n + 1) (addStrand P (n + 1) r * T P n * addStrand P (n + 1) s) = 0 :=
  topProj_eq_zero_of_mem_mixed (Submodule.subset_span ⟨(r, s), rfl⟩)

/-- The series `(z ^ p - x ^ p) / (z - x)` on two strands of one colour. -/
lemma topColour_divXSub (p : ℕ) :
    topColour P (n + 1)
        (fun j => divXSub (k := k) (X P n) (monomial p 1) * C (colour P n j)) =
      (∑ l ∈ Finset.range p, X P (n + 1) ^ l * X P n ^ (p - 1 - l)) * sameColour P n := by
  simp only [topColour_apply, divXSub_monomial, sameColour, Finset.sum_mul, Finset.mul_sum,
    map_sum, monomial_mul_C, topHom_monomial, one_mul, map_mul, map_pow,
    addStrand_X (Nat.lt_succ_self n), addStrand_colour (Nat.lt_succ_self n)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [mul_assoc (X P (n + 1) ^ l), (((commute_X (n + 1) n).pow_pow l (p - 1 - l)).mul_right
    ((commute_X_colour (n + 1) n j).pow_left l)).eq]

/-- A dot power times the last crossing times old diagrams. -/
lemma topProj_X_pow_mul_T_mul (p : ℕ) (i : I) (s : SizeAlgebra P (n + 1)) :
    topProj P (n + 1) (X P (n + 1) ^ p * T P n * addStrand P (n + 1) s) i =
      -(divXSub (k := k) (X P n) (monomial p 1) * C (colour P n i * s)) := by
  have h := topProj_mixed_shape (P := P) 1 (X P n ^ p * s)
  rw [map_one, one_mul, map_mul (addStrand P (n + 1)), map_pow,
    addStrand_X (Nat.lt_succ_self n), ← mul_assoc] at h
  rw [X_pow_mul_T, sub_mul, map_sub, h, ← topColour_divXSub, topProj_mul_addStrand,
    topProj_topColour, zero_sub, Pi.neg_apply, map_mul, mul_assoc]

omit [Fintype I] in
/-- The square of the crossing of two strands, as a polynomial in the dots. -/
lemma T_mul_T_colours (i j : I) :
    T P n * T P n * (colour P n j * colour (n := n + 2) P (n + 1) i) =
      (P.Q i j).support.sum fun m => MvPolynomial.coeff m (P.Q i j) •
        (X P (n + 1) ^ m 0 * X P n ^ m 1) * (colour P n j * colour P (n + 1) i) := by
  rw [T_mul_T (by omega), ← Finset.sum_mul]
  congr 1
  rw [show P.Q j i = MvPolynomial.rename (Equiv.swap 0 1) (P.Q i j) from (P.Q_swap i j).symm,
    evalPair, MvPolynomial.support_rename_of_injective (Equiv.injective _),
    Finset.sum_image ((Finsupp.mapDomain_injective (Equiv.injective _)).injOn)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _),
    ((commute_X (n + 1) n).pow_pow _ _).eq]
  congr 3
  · exact Finsupp.mapDomain_apply (Equiv.injective _) m 1
  · exact Finsupp.mapDomain_apply (Equiv.injective _) m 0

/-- The unmixed part of two crossings around `δ r X ^ p`. -/
lemma topProj_crossTwice_top (i j : I) (p : ℕ) (r : SizeAlgebra P n) :
    topProj P (n + 1) (crossTwice (addStrand P n r * (X P n ^ p * colour P n i)) *
        addStrand P (n + 1) (colour P n j)) i =
      (if i = j then -divXSub (k := k) (X P n) (divXSub (k := k) (X P n)
          (monomial p (addStrand P n r))) else
        (P.Q i j).support.sum fun m => MvPolynomial.coeff m (P.Q i j) •
          (monomial (p + m 0) (addStrand P n r * X P n ^ m 1))) * C (colour P n j) := by
  have hi : T (n := n + 2) P n * colour P n i = colour P (n + 1) i * T P n := by
    rw [T_mul_colour (by omega), Equiv.swap_apply_left]
  have hi' : T (n := n + 2) P n * colour P (n + 1) i = colour P n i * T P n := by
    rw [T_mul_colour (by omega), Equiv.swap_apply_right]
  have hsq : T P n * colour (n := n + 2) P n i * T P n * colour P n j =
      T P n * T P n * (colour P n j * colour P (n + 1) i) := by
    rw [mul_assoc (T P n), ← hi', ← mul_assoc, mul_assoc _ (colour P (n + 1) i),
      (commute_colour (n + 1) n i j).eq]
  have hpull : crossTwice (addStrand P n r * (X P n ^ p * colour P n i)) =
      addStrand P (n + 1) (addStrand P n r) *
        (T P n * (X P n ^ p * (colour (n := n + 2) P n i * T P n))) := by
    rw [crossTwice, map_mul, map_mul, map_pow, addStrand_X (Nat.lt_succ_self n),
      addStrand_colour (Nat.lt_succ_self n), ← mul_assoc (T P n),
      ← (commute_addStrand_addStrand_T r).eq]
    simp only [mul_assoc]
  have hp : T (n := n + 2) P n * X P n ^ p = X P (n + 1) ^ p * T P n +
      topColour P (n + 1)
        (fun l => divXSub (k := k) (X P n) (monomial p 1) * C (colour P n l)) := by
    rw [topColour_divXSub, X_pow_mul_T, sub_add_cancel]
  rw [addStrand_colour (Nat.lt_succ_self n), hpull, mul_assoc, topProj_addStrand_mul]
  dsimp only
  rw [mul_assoc (T P n), mul_assoc (X P n ^ p), ← mul_assoc (T P n), hp, add_mul, map_add,
    Pi.add_apply]
  have hA : X P (n + 1) ^ p * T P n * (colour (n := n + 2) P n i * T P n * colour P n j) =
      X P (n + 1) ^ p * (T P n * T P n * (colour P n j * colour P (n + 1) i)) := by
    rw [← hsq]; simp only [mul_assoc]
  have hB : topColour P (n + 1)
        (fun l => divXSub (k := k) (X P n) (monomial p 1) * C (colour P n l)) *
          (colour (n := n + 2) P n i * T P n * colour P n j) =
      ∑ l ∈ Finset.range p, addStrand P (n + 1) (X P n ^ (p - 1 - l) * colour P n i) *
        (X P (n + 1) ^ l * T P n * addStrand P (n + 1) (colour P n i * colour P n j)) := by
    have hD : sameColour P n * colour (n := n + 2) P n i =
        colour P n i * colour P (n + 1) i := by
      rw [sameColour, Finset.sum_mul, Finset.sum_eq_single i]
      · rw [mul_assoc, (commute_colour (n + 1) n i i).eq, ← mul_assoc, colour_mul_self]
      · intro l _ hl
        rw [mul_assoc, (commute_colour (n + 1) n l i).eq, ← mul_assoc, colour_mul_colour,
          if_neg hl, zero_mul]
      · simp
    rw [topColour_divXSub, mul_assoc (Finset.sum _ _), ← mul_assoc (sameColour P n),
      ← mul_assoc (sameColour P n), hD, mul_assoc (colour P n i) (colour P (n + 1) i), ← hi,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, map_pow, addStrand_X (Nat.lt_succ_self n),
      addStrand_colour (Nat.lt_succ_self n), addStrand_colour (Nat.lt_succ_self n)]
    calc X P (n + 1) ^ l * X P n ^ (p - 1 - l) *
          (colour P n i * (T P n * colour P n i) * colour P n j)
        = X P (n + 1) ^ l * (X P n ^ (p - 1 - l) * colour P n i) *
            (T P n * (colour P n i * colour P n j)) := by simp only [mul_assoc]
      _ = _ := by
        rw [(((commute_X (n + 1) n).pow_pow l (p - 1 - l)).mul_right
          ((commute_X_colour (n + 1) n i).pow_left l)).eq]
        simp only [mul_assoc]
  rw [hA, hB, map_sum, Finset.sum_apply, colour_mul_colour]
  simp only [topProj_addStrand_mul, topProj_X_pow_mul_T_mul]
  have hC : Commute (colour (n := n + 1) P n i) (addStrand P n r) :=
    (commute_addStrand_colour r i).symm
  by_cases hij : i = j
  · subst hij
    have h0 : T P n * T P n * (colour P n i * colour (n := n + 2) P (n + 1) i) = 0 := by
      rw [T_mul_T_colours, P.Q_self]; simp
    rw [h0, mul_zero, map_zero, Pi.zero_apply, zero_add, if_pos rfl, if_pos rfl,
      divXSub_monomial, map_sum, neg_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [colour_mul_self, divXSub_monomial, divXSub_monomial]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [one_mul, monomial_mul_C, C_mul_monomial, ← map_neg, mul_neg]
    congr 1
    have hx : Commute (colour (n := n + 1) P n i) (X P n ^ (l - 1 - t)) :=
      ((commute_X_colour n n i).pow_left _).symm
    simp only [mul_assoc]
    rw [← mul_assoc (colour P n i), hx.eq, mul_assoc, colour_mul_self]
  · rw [if_neg hij, if_neg hij, Finset.sum_eq_zero (s := Finset.range p) (fun l _ => by
      simp [map_zero]), add_zero, T_mul_T_colours, Finset.mul_sum, map_sum, Finset.sum_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, map_smul, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
    congr 1
    have he : X P (n + 1) ^ p *
        (X P (n + 1) ^ m 0 * X P n ^ m 1 * (colour P n j * colour (n := n + 2) P (n + 1) i)) =
        topColour P (n + 1) (Pi.single i (monomial (p + m 0) (X P n ^ m 1 * colour P n j))) := by
      rw [topColour_single, topHom_monomial, map_mul, map_pow, addStrand_X (Nat.lt_succ_self n),
        addStrand_colour (Nat.lt_succ_self n)]
      calc X P (n + 1) ^ p *
            (X P (n + 1) ^ m 0 * X P n ^ m 1 * (colour P n j * colour P (n + 1) i))
          = X P (n + 1) ^ (p + m 0) * (X P n ^ m 1 * colour P n j) * colour P (n + 1) i := by
            rw [pow_add]; simp only [mul_assoc]
        _ = _ := by
          rw [(((commute_X (n + 1) n).pow_pow _ _).mul_right
            ((commute_X_colour (n + 1) n j).pow_left _)).eq]
    rw [he, topProj_topColour, Pi.single_eq_same, C_mul_monomial, monomial_mul_C, mul_assoc]

/-- The unmixed part of two crossings around a mixed diagram. -/
lemma topProj_crossTwice_mixed (i j : I) (r r' : SizeAlgebra P (n + 1)) :
    topProj P (n + 2) (crossTwice (addStrand P (n + 1) r * (T P n *
        (colour P n i * colour P (n + 1) i)) * addStrand P (n + 1) r') *
        addStrand P (n + 2) (colour P (n + 1) j)) i =
      (P.Q i j).support.sum fun m => MvPolynomial.coeff m (P.Q i j) •
        ((topProj P (n + 1) (X P (n + 1) ^ m 0 * (addStrand P (n + 1) r * (T P n *
          (colour P n i * colour P (n + 1) i)) * addStrand P (n + 1) r')) i).map
            (addStrand P (n + 1)).toRingHom * C (X P (n + 1) ^ m 1 * colour P (n + 1) j)) := by
  have hswap : T P n * (colour P n i * colour (n := n + 2) P (n + 1) i) =
      colour P n i * (T P n * colour P n i) := by
    rw [(commute_colour n (n + 1) i i).eq, ← mul_assoc, T_mul_colour (by omega),
      Equiv.swap_apply_right, mul_assoc]
  have hR (u : ℕ) : topProj P (n + 1) (X P (n + 1) ^ u * (addStrand P (n + 1) r * (T P n *
        (colour P n i * colour P (n + 1) i)) * addStrand P (n + 1) r')) i =
      C (r * colour P n i) * -(divXSub (k := k) (X P n) (monomial u 1) *
        C (colour P n i * (colour P n i * r'))) := by
    have h : X P (n + 1) ^ u * (addStrand P (n + 1) r * (T P n *
          (colour P n i * colour P (n + 1) i)) * addStrand P (n + 1) r') =
        addStrand P (n + 1) (r * colour P n i) *
          (X P (n + 1) ^ u * T P n * addStrand P (n + 1) (colour P n i * r')) := by
      rw [hswap, map_mul, map_mul, addStrand_colour (Nat.lt_succ_self n)]
      calc X P (n + 1) ^ u * (addStrand P (n + 1) r * (colour P n i * (T P n * colour P n i)) *
            addStrand P (n + 1) r')
          = X P (n + 1) ^ u * (addStrand P (n + 1) r * colour P n i) *
              (T P n * (colour P n i * addStrand P (n + 1) r')) := by simp only [mul_assoc]
        _ = _ := by
          rw [(((commute_addStrand_X r).symm.pow_left u).mul_right
            ((commute_X_colour (n + 1) n i).pow_left u)).eq]
          simp only [mul_assoc]
    rw [h, topProj_addStrand_mul]
    dsimp only
    rw [topProj_X_pow_mul_T_mul]
  simp only [hR]
  let Z : SizeAlgebra P (n + 3) := colour P n i * colour P (n + 1) j * colour P (n + 2) i
  have hpull : crossTwice (addStrand P (n + 1) r * (T P n *
        (colour P n i * colour P (n + 1) i)) * addStrand P (n + 1) r') *
        addStrand P (n + 2) (colour P (n + 1) j) =
      addStrand P (n + 2) (addStrand P (n + 1) r) *
        (T P (n + 1) * T P n * T P (n + 1) * Z) *
          addStrand P (n + 2) (addStrand P (n + 1) r') := by
    have hc : colour (n := n + 3) P n i * colour P (n + 1) i * T P (n + 1) *
        colour P (n + 1) j = T P (n + 1) * Z := by
      have h1 : colour (n := n + 3) P (n + 1) i * T P (n + 1) =
          T P (n + 1) * colour P (n + 2) i := by
        rw [T_mul_colour (by omega), Equiv.swap_apply_right]
      rw [mul_assoc (colour P n i) (colour P (n + 1) i), h1, ← mul_assoc,
        ← (commute_T_colour (by omega) (by omega) i).eq,
        show Z = colour P n i * (colour P (n + 1) j * colour P (n + 2) i) from mul_assoc _ _ _,
        (commute_colour (n + 1) (n + 2) j i).eq]
      simp only [mul_assoc]
    have hjr : Commute (addStrand P (n + 2) (colour P (n + 1) j))
        (addStrand P (n + 2) (addStrand P (n + 1) r')) :=
      ((commute_addStrand_colour r' j).symm).map _
    rw [crossTwice]
    simp only [map_mul]
    rw [← mul_assoc (T P (n + 1)), ← mul_assoc (T P (n + 1)),
      ← (commute_addStrand_addStrand_T r).eq,
      mul_assoc _ (addStrand P (n + 2) (addStrand P (n + 1) r')) (T P (n + 1)),
      (commute_addStrand_addStrand_T r').eq]
    simp only [mul_assoc]
    rw [← hjr.eq, addStrand_T (by omega), addStrand_colour (by omega), addStrand_colour (by omega),
      addStrand_colour (by omega), ← mul_assoc (colour P n i), ← mul_assoc (_ * colour P (n + 1) i),
      ← mul_assoc (_ * T P (n + 1)), hc]
    simp only [mul_assoc]
  have hbraid : T (n := n + 3) P (n + 1) * T P n * T P (n + 1) * Z =
      addStrand P (n + 2) (T P n * colour P (n + 1) i) * T P (n + 1) *
          addStrand P (n + 2) (T P n * (colour P n i * colour P (n + 1) j)) -
        (P.Q i j).support.sum fun m => MvPolynomial.coeff m (P.Q i j) •
          topColour P (n + 2) (Pi.single i (∑ t ∈ Finset.range (m 0), monomial (m 0 - 1 - t)
            (X P n ^ t * X P (n + 1) ^ m 1 * (colour P n i * colour P (n + 1) j)))) := by
    have hb : T (n := n + 3) P n * T P (n + 1) * T P n * Z -
        T P (n + 1) * T P n * T P (n + 1) * Z =
        dividedDiff (P.Q i j) (X P n) (X P (n + 1)) (X P (n + 2)) * Z := by
      rw [← sub_mul]
      exact (braid (by omega) i j i).trans (if_pos rfl)
    have hT : T (n := n + 3) P n * T P (n + 1) * T P n * Z =
        addStrand P (n + 2) (T P n * colour P (n + 1) i) * T P (n + 1) *
          addStrand P (n + 2) (T P n * (colour P n i * colour P (n + 1) j)) := by
      have h1 : colour (n := n + 3) P (n + 1) i * T P (n + 1) =
          T P (n + 1) * colour P (n + 2) i := by
        rw [T_mul_colour (by omega), Equiv.swap_apply_right]
      rw [map_mul, map_mul, map_mul, addStrand_T (by omega), addStrand_colour (by omega),
        addStrand_colour (by omega), addStrand_colour (by omega),
        mul_assoc (T P n) (colour P (n + 1) i), h1]
      have h2 : Commute (colour (n := n + 3) P (n + 2) i)
          (T P n * (colour P n i * colour P (n + 1) j)) :=
        (commute_T_colour (by omega) (by omega) i).symm.mul_right
          ((commute_colour _ _ i i).mul_right (commute_colour _ _ i j))
      rw [show Z = colour P n i * colour P (n + 1) j * colour P (n + 2) i from rfl,
        mul_assoc (T P n) (T P (n + 1) * colour P (n + 2) i),
        mul_assoc (T P (n + 1)) (colour P (n + 2) i), h2.eq]
      simp only [mul_assoc]
    rw [← hT, eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, hb, dividedDiff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_mul, topColour_single, map_sum, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    rw [topHom_monomial]
    simp only [map_mul, map_pow, addStrand_X (show n < n + 2 by omega),
      addStrand_X (show n + 1 < n + 2 by omega), addStrand_colour (show n < n + 2 by omega),
      addStrand_colour (show n + 1 < n + 2 by omega)]
    have h3 : Commute (X (n := n + 3) P (n + 2) ^ (m 0 - 1 - t))
        (X P (n + 1) ^ m 1 * (colour P n i * colour P (n + 1) j)) :=
      ((commute_X _ _).pow_pow _ _).mul_right
        (((commute_X_colour _ _ i).mul_right (commute_X_colour _ _ j)).pow_left _)
    symm
    calc X P n ^ t * X P (n + 2) ^ (m 0 - 1 - t) * X P (n + 1) ^ m 1 *
          (colour P n i * colour P (n + 1) j * colour P (n + 2) i)
        = X P n ^ t * (X P (n + 2) ^ (m 0 - 1 - t) * (X P (n + 1) ^ m 1 *
            (colour P n i * colour P (n + 1) j))) * colour P (n + 2) i := by
          simp only [mul_assoc]
      _ = _ := by rw [h3.eq]; simp only [mul_assoc]
  rw [hpull, hbraid, topProj_mul_addStrand]
  dsimp only
  rw [topProj_addStrand_mul]
  dsimp only
  rw [map_sub, topProj_mixed_shape, map_sum, Pi.sub_apply, Pi.zero_apply, zero_sub,
    Finset.sum_apply, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Pi.smul_apply, topProj_topColour, Pi.single_eq_same, ← smul_neg, mul_smul_comm,
    smul_mul_assoc]
  congr 1
  rw [divXSub_monomial, ← Finset.sum_range_reflect (fun l => monomial l
    ((1 : SizeAlgebra P (n + 1)) * X P n ^ (m 0 - 1 - l))) (m 0)]
  have hneg : ∀ a b : Polynomial (SizeAlgebra P (n + 2)),
      a * -b = -(a * b) ∧ -a * b = -(a * b) := fun a b => ⟨mul_neg a b, neg_mul a b⟩
  simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_sum, map_monomial, map_C,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.1 ht
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_pow, one_mul,
    addStrand_X (Nat.lt_succ_self n), addStrand_colour (Nat.lt_succ_self n),
    show m 0 - 1 - (m 0 - 1 - t) = t by omega, (hneg _ _).1, (hneg _ _).2]
  simp only [← map_mul, ← map_pow, C_mul_monomial, monomial_mul_C, mul_assoc]
  congr 2
  set c : SizeAlgebra P (n + 2) := colour P n i with hcdef
  set r₂' := addStrand P (n + 1) r'
  have hcx : Commute c (X P n ^ t) := ((commute_X_colour n n i).pow_left t).symm
  have hB : Commute r₂' (X P (n + 1) ^ m 1 * colour P (n + 1) j) :=
    ((commute_addStrand_X r').pow_right _).mul_right (commute_addStrand_colour r' j)
  have hcB : Commute (X P (n + 1) ^ m 1) c := (commute_X_colour (n + 1) n i).pow_left _
  have hcc : c * c = c := colour_mul_self n i
  congr 1
  calc X P n ^ t * (X P (n + 1) ^ m 1 * (c * (colour P (n + 1) j * r₂')))
      = X P n ^ t * (c * (X P (n + 1) ^ m 1 * colour P (n + 1) j * r₂')) := by
        rw [← mul_assoc _ c, hcB.eq]; simp only [mul_assoc]
    _ = c * (X P n ^ t * (c * (c * (r₂' * (X P (n + 1) ^ m 1 * colour P (n + 1) j))))) := by
        rw [hB.eq, ← mul_assoc c (X P n ^ t), hcx.eq]
        simp only [← mul_assoc]
        rw [mul_assoc (X P n ^ t) c c, hcc, mul_assoc (X P n ^ t) c c, hcc]

/-- A crossing between strands of one colour, between their colour idempotents. -/
lemma T_mul_colour_pair (i : I) :
    T P n * (colour P n i * colour (n := n + 2) P (n + 1) i) =
      addStrand P (n + 1) (colour P n i) * T P n * addStrand P (n + 1) (colour P n i) := by
  rw [addStrand_colour (Nat.lt_succ_self n), (commute_colour n (n + 1) i i).eq, ← mul_assoc,
    T_mul_colour (by omega), Equiv.swap_apply_right]

/-- The unmixed part of two crossings around a diagram with colour `i` on its last strand. -/
theorem topProj_crossTwice (i j : I) {m : SizeAlgebra P (n + 1)} (h₁ : colour P n i * m = m)
    (h₂ : m * colour P n i = m) :
    topProj P (n + 1) (crossTwice m * addStrand P (n + 1) (colour P n j)) i =
      if i = j then -divXSub (k := k) (X P n) (divXSub (k := k) (X P n)
          ((topProj P n m i).map (addStrand P n).toRingHom)) * C (colour P n j) else
        (P.Q i j).support.sum fun u => MvPolynomial.coeff u (P.Q i j) •
          ((topProj P n (X P n ^ u 0 * m) i).map (addStrand P n).toRingHom *
            C (X P n ^ u 1 * colour P n j)) := by
  let Good (m : SizeAlgebra P (n + 1)) : Prop :=
    topProj P (n + 1) (crossTwice m * addStrand P (n + 1) (colour P n j)) i =
      if i = j then -divXSub (k := k) (X P n) (divXSub (k := k) (X P n)
          ((topProj P n m i).map (addStrand P n).toRingHom)) * C (colour P n j) else
        (P.Q i j).support.sum fun u => MvPolynomial.coeff u (P.Q i j) •
          ((topProj P n (X P n ^ u 0 * m) i).map (addStrand P n).toRingHom *
            C (X P n ^ u 1 * colour P n j))
  have good_zero : Good 0 := by simp [Good, crossTwice]
  have good_add : ∀ u w, Good u → Good w → Good (u + w) := fun u w hu hw => by
    simp only [Good] at hu hw ⊢
    rw [crossTwice_add, add_mul, map_add, Pi.add_apply, hu, hw]
    split_ifs
    · simp only [map_add, Pi.add_apply, Polynomial.map_add, neg_add, add_mul]
    · simp only [mul_add, map_add, Pi.add_apply, Polynomial.map_add, add_mul, smul_add,
        Finset.sum_add_distrib]
  have good_smul : ∀ (c : k) u, Good u → Good (c • u) := fun c u hu => by
    simp only [Good] at hu ⊢
    rw [show crossTwice (c • u) = c • crossTwice u by
      simp only [crossTwice, map_smul, mul_smul_comm, smul_mul_assoc], smul_mul_assoc, map_smul,
      Pi.smul_apply, hu, smul_ite]
    have hmap (q : Polynomial (SizeAlgebra P n)) : (c • q).map (addStrand P n).toRingHom =
        c • q.map (addStrand P n).toRingHom :=
      map_smul (Polynomial.mapAlgHom (addStrand P n)) c q
    split_ifs
    · simp only [map_smul, Pi.smul_apply, hmap, ← smul_neg, smul_mul_assoc]
    · simp only [mul_smul_comm, map_smul, Pi.smul_apply, hmap, smul_mul_assoc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun u _ => smul_comm _ _ _
  suffices key : ∀ y, Good (colour P n i * y * colour P n i) by
    have h := key m
    rw [h₁, h₂] at h
    exact h
  intro y
  rw [← add_sub_cancel (topColour P n (topProj P n y)) y, mul_add, add_mul]
  refine good_add _ _ ?_ ?_
  · generalize topProj P n y = q
    have hq : colour P n i * topColour P n q * colour P n i =
        topHom P n (q i) * colour P n i := by
      rw [← topColour_single, show colour P n i = topColour P n (Pi.single i 1) by
        rw [topColour_single, map_one, one_mul], ← map_mul, ← map_mul]
      congr 1
      funext l
      rcases eq_or_ne l i with rfl | h <;> simp [*]
    rw [hq]
    induction q i using Polynomial.induction_on' with
    | add u w hu hw => rw [map_add, add_mul]; exact good_add _ _ hu hw
    | monomial p r =>
      rw [topHom_monomial, mul_assoc]
      simp only [Good]
      rw [topProj_crossTwice_top]
      have ht (u : ℕ) :
          topProj P n (X P n ^ u * (addStrand P n r * (X P n ^ p * colour P n i))) i =
            monomial (u + p) r := by
        rw [← mul_assoc, ← ((commute_addStrand_X r).pow_right u).eq, mul_assoc,
          ← mul_assoc (X P n ^ u), ← pow_add, ← mul_assoc, ← topHom_monomial, ← topColour_single,
          topProj_topColour, Pi.single_eq_same]
      have ht0 : topProj P n (addStrand P n r * (X P n ^ p * colour P n i)) i = monomial p r := by
        simpa using ht 0
      split_ifs with hij
      · rw [ht0, map_monomial]; rfl
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [ht, map_monomial, smul_mul_assoc, monomial_mul_C, monomial_mul_C, mul_assoc,
          add_comm p]
        rfl
  · have hy := sub_topColour_topProj_mem y
    generalize y - topColour P n (topProj P n y) = z at hy ⊢
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨r, r'⟩, rfl⟩ := hz
      rcases n with - | n
      · simpa [T_out (show 1 ≤ 0 + 1 by omega)] using good_zero
      have hm : colour P (n + 1) i * (addStrand P (n + 1) r * T P n * addStrand P (n + 1) r') *
            colour P (n + 1) i =
          addStrand P (n + 1) r * (T P n * (colour P n i * colour P (n + 1) i)) *
            addStrand P (n + 1) r' := by
        have h1 : colour (n := n + 2) P (n + 1) i * T P n = T P n * colour P n i := by
          rw [T_mul_colour (by omega), Equiv.swap_apply_left]
        rw [← mul_assoc, ← mul_assoc, ← (commute_addStrand_colour r i).eq,
          mul_assoc (addStrand P (n + 1) r), h1, mul_assoc _ (addStrand P (n + 1) r'),
          (commute_addStrand_colour r' i).eq]
        simp only [mul_assoc]
      show Good (colour P (n + 1) i * (addStrand P (n + 1) r * T P n * addStrand P (n + 1) r') *
        colour P (n + 1) i)
      rw [hm]
      simp only [Good]
      rw [topProj_crossTwice_mixed]
      have hπ : topProj P (n + 1) (addStrand P (n + 1) r * (T P n *
          (colour P n i * colour P (n + 1) i)) * addStrand P (n + 1) r') i = 0 := by
        rw [T_mul_colour_pair, ← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc, ← map_mul,
          topProj_mixed_shape, Pi.zero_apply]
      split_ifs with hij
      · subst hij
        rw [P.Q_self, hπ]
        simp
      · rfl
    | zero => simpa using good_zero
    | add u w _ _ hu hw => rw [mul_add, add_mul]; exact good_add _ _ hu hw
    | smul c u _ hu => rw [mul_smul_comm, smul_mul_assoc]; exact good_smul _ _ hu

/-! ### The degree of the series -/

omit [Fintype I] in
/-- The exponents of `u` in `Q i j (u, v)` are at most `-a i j`, and equal only in the pure
power. -/
lemma Q_exponent_le {i j : I} (h : i ≠ j) {m : Fin 2 →₀ ℕ} (hm : m ∈ (P.Q i j).support) :
    m 0 ≤ (-D.a i j).toNat ∧
      (m 0 = (-D.a i j).toNat → m = Finsupp.single 0 (-D.a i j).toNat) := by
  have hw := P.isWeightedHomogeneous h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul] at hw
  have hi : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
  have hj : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  have ha : ((-D.a i j).toNat : ℤ) = -D.a i j :=
    Int.toNat_of_nonneg (by have := D.a_nonpos h; omega)
  have key : (m 0 : ℤ) * D.d i + m 1 * D.d j = (-D.a i j).toNat * D.d i := by
    simp only [CartanDatum.dot, D.a_self] at hw
    rw [ha]
    linarith
  have hmn : (0 : ℤ) ≤ m 1 * D.d j := by positivity
  refine ⟨by
    have := le_of_mul_le_mul_right (show (m 0 : ℤ) * D.d i ≤
        ((-D.a i j).toNat : ℤ) * D.d i by linarith) hi
    omega, fun he => ?_⟩
  have h1 : (m 1 : ℤ) = 0 := by
    rw [he] at key
    rcases mul_eq_zero.1 (show (m 1 : ℤ) * D.d j = 0 by linarith) with h1 | h1
    · exact h1
    · omega
  refine Finsupp.ext fun q => ?_
  fin_cases q
  · simpa using he
  · simpa using Int.natCast_eq_zero.1 h1

variable (P n a) in
/-- The unmixed part of a loop of colour `i`, over the cyclotomic quotient. -/
def loopSeries (i : I) (g : Polynomial k) : Polynomial (CyclotomicAlgebra P n a) :=
  unmixedPart P n a (loop P n (a * Pi.single i g)) i

/-- A loop around `n + 1` strands is a loop around `n` strands between two crossings. -/
lemma loop_succ (f : I → Polynomial k) : loop P (n + 1) f = crossTwice (loop P n f) := by
  have h : fullCycle P (n + 1) = T P n * addStrand P (n + 1) (fullCycle P n) := by
    rw [fullCycle, fullCycle, cycle_succ, addStrand_cycle le_rfl (Nat.lt_succ_self n)]
  rw [crossTwice, loop, loop, h, reflect_mul, reflect_T, ← addStrand_reflect, map_mul, map_mul,
    addStrand_bottom n.succ_pos]
  simp only [mul_assoc]

lemma loop_mul_colour (i : I) (f : I → Polynomial k) :
    loop P n f * colour P n i = loop P n (Pi.single i 1 * f) := by
  rw [← reflect_loop (f := Pi.single i 1 * f), ← colour_mul_loop, reflect_mul, reflect_loop,
    reflect_colour]

/-- Powers of the last dot move to the bottom of a loop. -/
lemma X_pow_mul_loop_sub_mem (u : ℕ) (i : I) (g : Polynomial k) :
    X P n ^ u * loop P n (a * Pi.single i g) -
      loop P n (a * Pi.single i (Polynomial.X ^ u * g)) ∈ killed P n a := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h1 : X P n * (X P n ^ u * loop P n (a * Pi.single i g) -
        loop P n (a * Pi.single i (Polynomial.X ^ u * g))) ∈ killed P n a := by
      have h := topColour_mul_mem_killed (fun _ => Polynomial.X) ih
      rwa [topColour_X] at h
    have h2 := X_mul_loop_sub_mem (P := P) (n := n) (a := a)
      (Pi.single i (Polynomial.X ^ u * g))
    convert add_mem h1 h2 using 1
    rw [pow_succ', mul_assoc, mul_sub, sub_add_sub_cancel]
    congr 3
    funext l
    rcases eq_or_ne l i with rfl | hl <;> simp [*, pow_succ', mul_assoc]

/-- The series of a loop around no strands. -/
lemma loopSeries_zero (i : I) (g : Polynomial k) :
    loopSeries P 0 a i g = (a i * g).map (algebraMap k _) := by
  have hb (f : I → Polynomial k) : loop P 0 f = topColour P 0 fun l => (f l).map (algebraMap k _) := by
    rw [loop, show fullCycle P 0 = 1 from rfl, reflect_one, one_mul, mul_one, bottom,
      topColour_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    induction f l using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | monomial p c => rw [map_monomial, topHom_monomial, aeval_monomial, AlgHom.commutes]
  rw [loopSeries, hb, unmixedPart_apply, topProj_topColour, Pi.mul_apply, Pi.single_eq_same,
    Polynomial.map_map]
  congr 1

/-- One step of the recursion for the series of loops. -/
lemma loopSeries_succ (i j : I) (g : Polynomial k) :
    loopSeries P (n + 1) a i g * C (cyclotomicMk P (n + 1) a (colour P n j)) =
      if i = j then
        -divXSub (k := k) (cyclotomicMk P (n + 1) a (X P n))
          (divXSub (k := k) (cyclotomicMk P (n + 1) a (X P n))
            ((loopSeries P n a i g).map (addStrandQuot P n a).toRingHom)) *
          C (cyclotomicMk P (n + 1) a (colour P n j))
      else (P.Q i j).support.sum fun u => MvPolynomial.coeff u (P.Q i j) •
        ((loopSeries P n a i (Polynomial.X ^ u 0 * g)).map (addStrandQuot P n a).toRingHom *
          C (cyclotomicMk P (n + 1) a (X P n ^ u 1 * colour P n j))) := by
  have hfix : Pi.single i 1 * (a * Pi.single i g) = a * Pi.single i g := by
    funext l
    rcases eq_or_ne l i with rfl | hl <;> simp [*]
  have h1 : colour P n i * loop P n (a * Pi.single i g) = loop P n (a * Pi.single i g) := by
    rw [colour_mul_loop, hfix]
  have h2 : loop P n (a * Pi.single i g) * colour P n i = loop P n (a * Pi.single i g) := by
    rw [loop_mul_colour, hfix]
  have hmap (q : Polynomial (SizeAlgebra P n)) :
      (q.map (addStrand P n).toRingHom).map (cyclotomicMk P (n + 1) a).toRingHom =
        (q.map (cyclotomicMk P n a).toRingHom).map (addStrandQuot P n a).toRingHom := by
    rw [Polynomial.map_map, Polynomial.map_map]
    rfl
  rw [loopSeries, loop_succ, ← unmixedPart_mul_addStrand, unmixedPart_apply,
    topProj_crossTwice i j h1 h2]
  split_ifs with hij
  · rw [Polynomial.map_mul, Polynomial.map_neg, map_C, divXSub_map, divXSub_map, hmap]
    rfl
  · rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show ∀ (c : k) (q : Polynomial (SizeAlgebra P (n + 1))),
      (c • q).map (cyclotomicMk P (n + 1) a).toRingHom =
        c • q.map (cyclotomicMk P (n + 1) a).toRingHom from
      fun c q => map_smul (Polynomial.mapAlgHom (cyclotomicMk P (n + 1) a)) c q,
      Polynomial.map_mul, map_C, hmap, ← unmixedPart_apply,
      unmixedPart_eq_of_sub_mem_killed (X_pow_mul_loop_sub_mem (u 0) i g)]
    rfl

/-- The coefficients of `q` from `e` on vanish on `w`, except that at `e`, which is `c`. -/
def TopAt {A : Type*} [Semiring A] [SMul k A] (e : ℤ) (c : k) (w : A) (q : Polynomial A) : Prop :=
  ∀ l : ℕ, e ≤ l → q.coeff l * w = if (l : ℤ) = e then c • w else 0

lemma TopAt.map {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] {e : ℤ} {c : k}
    {w : A} {q : Polynomial A} (h : TopAt e c w q) (f : A →ₐ[k] B) :
    TopAt e c (f w) (q.map f.toRingHom) := fun l hl => by
  rw [coeff_map]
  show f (q.coeff l) * f w = _
  rw [← map_mul, h l hl]
  split_ifs <;> simp

lemma TopAt.mul_right {A : Type*} [Ring A] [Algebra k A] {e : ℤ} {c : k}
    {w v : A} {q : Polynomial A} (h : TopAt e c w q) : TopAt e c (w * v) q := fun l hl => by
  rw [← mul_assoc, h l hl]
  split_ifs <;> simp

/-- The quotient by `z - x` lowers the degree by one. -/
lemma TopAt.divXSub {A : Type*} [Ring A] [Algebra k A] {e : ℤ} {c : k} {w x : A}
    {q : Polynomial A} (h : TopAt e c w q) (hx : Commute x w) :
    TopAt (e - 1) c w (Canon.KLR.divXSub (k := k) x q) := fun l hl => by
  have hterm (p : ℕ) (hp : l < p) :
      q.coeff p * x ^ (p - 1 - l) * w = if (p : ℤ) = e then c • (w * x ^ (p - 1 - l)) else 0 := by
    rw [mul_assoc, (hx.pow_left _).eq, ← mul_assoc, h p (by omega)]
    split_ifs <;> simp
  rw [coeff_divXSub, sum_def, Finset.sum_mul]
  split_ifs with he
  · have hp : ((l + 1 : ℕ) : ℤ) = e := by push_cast; omega
    rw [Finset.sum_eq_single (l + 1)]
    · rw [if_pos (Nat.lt_succ_self l), hterm _ (Nat.lt_succ_self l), if_pos hp]
      simp
    · intro p _ hne
      split_ifs with hlp
      · rw [hterm p hlp, if_neg]
        omega
      · rw [zero_mul]
    · intro hns
      rw [notMem_support_iff.1 hns]
      simp
  · refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hlp
    · rw [hterm p hlp, if_neg]
      omega
    · rw [zero_mul]

omit [Fintype I] in
lemma weightIdem_mul_colour_eq_zero {ν : SizeWeight I n} {i : I} (h : ν.1 i = 0) (b : ℕ) :
    weightIdem P n ν * colour P b i = 0 := funext fun μ => by
  rw [Pi.mul_apply, weightIdem_apply]
  split_ifs with hμ
  · subst hμ
    rw [one_mul, colour]
    refine Finset.sum_eq_zero fun s _ => if_neg fun hs => ?_
    have hm : i ∈ (s.1 : Multiset I) := Multiset.mem_coe.2 (List.mem_of_getElem? hs)
    rw [s.2, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hm
    exact hm h
  · rw [zero_mul]; rfl

lemma loopLead_add (i j : I) (ν : I →₀ ℕ) :
    loopLead P i (ν + Finsupp.single j 1) = loopLead P i ν *
      (if i = j then -1 else MvPolynomial.coeff (Finsupp.single 0 (-D.a i j).toNat) (P.Q i j)) := by
  simp only [loopLead, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [Finsupp.single_eq_of_ne hl]
  · simp

/-- The series of the loop `a i z ^ m` around strands of weight `ν` has degree
`m + loopDegree D a i ν` and a unit as top coefficient. -/
theorem coeff_loopSeries {i : I} (hmonic : (a i).Monic) (ν : SizeWeight I n) (m : ℕ) :
    TopAt (m + loopDegree D a i ν.1) (loopLead P i ν.1)
      (cyclotomicMk P n a (weightIdem P n ν)) (loopSeries P n a i (Polynomial.X ^ m)) := by
  induction n generalizing m with
  | zero =>
    have hν : ν.1 = 0 := by
      have h := ν.2
      rw [size, Multiset.card_eq_zero] at h
      simpa using congrArg Multiset.toFinsupp h
    intro l hl
    rw [loopSeries_zero, coeff_map]
    simp only [loopDegree, loopLead, hν, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, sub_zero, pow_zero, Finset.prod_const_one, one_smul] at hl ⊢
    have hdeg : (a i * Polynomial.X ^ m).natDegree = (a i).natDegree + m := by
      rw [Monic.natDegree_mul hmonic (monic_X_pow m), natDegree_X_pow]
    split_ifs with he
    · have hl' : l = (a i * Polynomial.X ^ m).natDegree := by rw [hdeg]; omega
      rw [hl', (Monic.mul hmonic (monic_X_pow m)).coeff_natDegree, map_one, one_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), map_zero, zero_mul]
  | succ n ih =>
    intro l hl
    have hsum : (1 : CyclotomicAlgebra P (n + 1) a) =
        ∑ j, cyclotomicMk P (n + 1) a (colour P n j) := by
      rw [← map_sum, sum_colour (Nat.lt_succ_self n), map_one]
    have hgoal (j : I) : (loopSeries P (n + 1) a i (Polynomial.X ^ m)).coeff l *
        (cyclotomicMk P (n + 1) a (colour P n j) *
          cyclotomicMk P (n + 1) a (weightIdem P (n + 1) ν)) =
        if (l : ℤ) = m + loopDegree D a i ν.1 then loopLead P i ν.1 •
          (cyclotomicMk P (n + 1) a (colour P n j) *
            cyclotomicMk P (n + 1) a (weightIdem P (n + 1) ν)) else 0 := by
      rcases Nat.eq_zero_or_pos (ν.1 j) with hj | hj
      · rw [← map_mul, ← (commute_weightIdem ν _).eq, weightIdem_mul_colour_eq_zero hj]
        simp
      obtain ⟨μ, hμ⟩ : ∃ μ : I →₀ ℕ, μ + Finsupp.single j 1 = ν.1 :=
        ⟨ν.1 - Finsupp.single j 1,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hj)⟩
      have hsize : size μ = n := by
        have h := ν.2
        rw [← hμ] at h
        simp [size] at h ⊢
        omega
      let ν₀ : SizeWeight I n := ⟨μ, hsize⟩
      obtain rfl : ν = addWeight ν₀ j := Subtype.ext hμ.symm
      set W := cyclotomicMk P n a (weightIdem P n ν₀)
      set cj := cyclotomicMk P (n + 1) a (colour P n j)
      have hu : cj * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) (addWeight ν₀ j)) =
          addStrandQuot P n a W * cj := by
        rw [← map_mul, ← (commute_weightIdem _ _).eq, weightIdem_addWeight_mul_colour, map_mul]
        rfl
      rw [hu, show (addWeight ν₀ j).1 = μ + Finsupp.single j 1 from rfl, loopDegree_add,
        loopLead_add]
      have hcW : Commute cj (addStrandQuot P n a W) :=
        ((commute_addStrand_colour (weightIdem P n ν₀) j).map (cyclotomicMk P (n + 1) a)).symm
      have hxW : Commute (cyclotomicMk P (n + 1) a (X P n)) (addStrandQuot P n a W) :=
        ((commute_addStrand_X (weightIdem P n ν₀)).map (cyclotomicMk P (n + 1) a)).symm
      have hstep := congrArg (fun q => q.coeff l * addStrandQuot P n a W)
        (loopSeries_succ (P := P) (n := n) (a := a) i j (Polynomial.X ^ m))
      simp only [coeff_mul_C] at hstep
      rw [mul_assoc, hcW.eq] at hstep
      rw [hstep]
      rw [show (addWeight ν₀ j).1 = μ + Finsupp.single j 1 from rfl, loopDegree_add] at hl
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, D.a_self] at *
        have h : TopAt (m + loopDegree D a i μ - 1 - 1) (loopLead P i μ)
            (addStrandQuot P n a W) _ :=
          (((ih ν₀ m).map (addStrandQuot P n a)).divXSub hxW).divXSub hxW
        rw [coeff_mul_C, coeff_neg, neg_mul, neg_mul, mul_assoc, hcW.eq, ← mul_assoc,
            h l (by omega)]
        split_ifs with h1 h2 h2
        · simp
        all_goals first | omega | simp
      · have hQ := fun u (hu : u ∈ (P.Q i j).support) => Q_exponent_le hij hu
        have ha : ((-D.a i j).toNat : ℤ) = -D.a i j :=
          Int.toNat_of_nonneg (by have := D.a_nonpos hij; omega)
        rw [if_neg hij, if_neg hij, finsetSum_coeff, Finset.sum_mul]
        have hterm (u : Fin 2 →₀ ℕ) (hu : u 0 ≤ (-D.a i j).toNat) :
            (MvPolynomial.coeff u (P.Q i j) •
              ((loopSeries P n a i (Polynomial.X ^ u 0 * Polynomial.X ^ m)).map
                (addStrandQuot P n a).toRingHom *
                C (cyclotomicMk P (n + 1) a (X P n ^ u 1 * colour P n j)))).coeff l *
              addStrandQuot P n a W =
            if (l : ℤ) = (u 0 + m : ℕ) + loopDegree D a i μ then
              (MvPolynomial.coeff u (P.Q i j) * loopLead P i μ) • (addStrandQuot P n a W *
                cyclotomicMk P (n + 1) a (X P n ^ u 1 * colour P n j))
            else 0 := by
          have hc : Commute (cyclotomicMk P (n + 1) a (X P n ^ u 1 * colour P n j))
              (addStrandQuot P n a W) := by
            rw [map_mul, map_pow]
            exact (hxW.pow_left _).mul_left hcW
          have h := ((ih ν₀ (u 0 + m)).map (addStrandQuot P n a)) l (by
            have : (u 0 : ℤ) ≤ -D.a i j := by rw [← ha]; exact_mod_cast hu
            show ((u 0 + m : ℕ) : ℤ) + loopDegree D a i μ ≤ l
            push_cast
            omega)
          rw [coeff_smul, coeff_mul_C, smul_mul_assoc, mul_assoc, hc.eq, ← mul_assoc,
            ← pow_add, h]
          split_ifs with h1
          · rw [smul_mul_assoc, smul_smul]
          · rw [zero_mul, smul_zero]
        rw [Finset.sum_congr rfl fun u hu => hterm u (hQ u hu).1]
        split_ifs with he
        · rw [Finset.sum_eq_single (Finsupp.single 0 (-D.a i j).toNat)]
          · rw [if_pos (by simp only [Finsupp.single_eq_same]; push_cast; omega)]
            simp [cj, mul_comm]
          · intro u hu hne
            rw [if_neg]
            intro h
            refine hne ((hQ u hu).2 ?_)
            have := (hQ u hu).1
            omega
          · intro hns
            rw [MvPolynomial.notMem_support_iff.1 hns]
            simp
        · refine Finset.sum_eq_zero fun u hu => if_neg fun h => he ?_
          have := (hQ u hu).1
          omega
    calc (loopSeries P (n + 1) a i (Polynomial.X ^ m)).coeff l *
          cyclotomicMk P (n + 1) a (weightIdem P (n + 1) ν)
        = ∑ j, (loopSeries P (n + 1) a i (Polynomial.X ^ m)).coeff l *
            (cyclotomicMk P (n + 1) a (colour P n j) *
              cyclotomicMk P (n + 1) a (weightIdem P (n + 1) ν)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← hsum, one_mul]
      _ = _ := by
          rw [Finset.sum_congr rfl fun j _ => hgoal j]
          split_ifs
          · rw [← Finset.smul_sum, ← Finset.sum_mul, ← hsum, one_mul]
          · exact Finset.sum_const_zero

end SizeAlgebra

end Canon.KLR

end
