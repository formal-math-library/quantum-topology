/-
Virtual integrals of genus zero and small degree over the stable maps to the resolved conifold.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.GenusZeroIntegral
import Mathlib.Tactic.ComputeDegree

/-!
# Virtual integrals of genus zero and small degree

The sum over the localisation graphs of genus zero and degree `d` is a polynomial of degree less
than `d` in each of the weights of the two summands.  Its values are known for five families of
tori.  Up to degree four they determine it.

## Main results

* `StatementNotions.GromovWitten.virtualIntegral_small_degree`: up to degree four the virtual integral
  of genus zero is `1 / d ^ 3` for every torus.
-/

noncomputable section

open Finset GromovWitten Polynomial

namespace StatementNotions.GromovWitten

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The term of a graph of genus zero and degree `d` is a polynomial of degree less than `d` in the
weight of the first summand. -/
theorem exists_eval_eq_conifoldTerm {Γ : resolvedConifold.LocalizationGraph} {d : ℕ}
    (hg : Γ.totalGenus = 0) (hd : Γ.curveClass = conifoldClass d) (y : K) :
    ∃ p : K[X], p.natDegree ≤ d - 1 ∧ ∀ x, conifoldTerm 1 x y Γ = p.eval x := by
  have := algebraRat.charZero K
  have h1 := numVertices_le_numEdges_add_one Γ
  have h2 : (∑ v, Γ.genus v) + Γ.numEdges + 1 - Γ.numVertices = 0 := hg
  have hg' (v) : Γ.genus v = 0 :=
    sum_eq_zero_iff.1 (show ∑ v, Γ.genus v = 0 by omega) v (mem_univ v)
  have hv (v) : ∃ c : K, ∃ q : K[X], q.natDegree ≤ 1 ∧ ∀ x, markedVertexContribution (Γ.genus v)
      (conifoldWeight 1 x y (Γ.place v)) (fun j : Fin (Γ.flags v).length =>
        conifoldWeight 1 x y (Γ.place v) 0 / Γ.degree ((Γ.flags v).get j).1) 0 =
      (C c * q ^ ((Γ.flags v).length - 1)).eval x := by
    obtain ⟨s, hs, q, hq, h⟩ : ∃ s : K, s ≠ 0 ∧ ∃ q : K[X], q.natDegree ≤ 1 ∧ ∀ x,
        conifoldWeight 1 x y (Γ.place v) 0 = s ∧ ∏ i, conifoldWeight 1 x y (Γ.place v) i =
          q.eval x := by
      by_cases h : (Γ.place v : ℕ) = 0
      · refine ⟨1, one_ne_zero, C y * X, (natDegree_C_mul_le _ _).trans natDegree_X_le, fun x => ?_⟩
        rw [conifoldWeight, if_pos h, Fin.prod_univ_three, eval_mul, eval_C, eval_X]
        exact ⟨rfl, (by ring : 1 * x * y = y * x)⟩
      · refine ⟨-1, by simp, C (-(y + 1)) * (X + C 1), (natDegree_C_mul_le _ _).trans
          (natDegree_X_add_C _).le, fun x => ?_⟩
        rw [conifoldWeight, if_neg h, Fin.prod_univ_three, eval_mul, eval_C, eval_add, eval_X,
          eval_C]
        exact ⟨rfl, (by ring : -1 * (x + 1) * (y + 1) = -(y + 1) * (x + 1))⟩
    refine ⟨(∏ j : Fin (Γ.flags v).length, (s / Γ.degree ((Γ.flags v).get j).1)⁻¹) *
      (∑ j : Fin (Γ.flags v).length, (s / Γ.degree ((Γ.flags v).get j).1)⁻¹) ^
        (((Γ.flags v).length : ℤ) - 3), q, hq, fun x => ?_⟩
    simp only [(h x).1, hg']
    have hw := (h x).1
    rw [← hw, vertex_genus_zero _ (length_flags_pos Γ v) fun j => div_ne_zero (hw.trans_ne hs)
      (Nat.cast_ne_zero.2 (Γ.degree_pos _).ne'), (h x).2, mul_assoc, eval_mul, eval_C, eval_pow,
      mul_comm]
  choose c q hq hc using hv
  let r (e : Fin Γ.numEdges) : K[X] :=
    ∏ j ∈ Icc 1 (Γ.degree e - 1), (X + C (j * 1 / Γ.degree e : K))
  have hr (e) : (r e).natDegree ≤ Γ.degree e - 1 := (natDegree_prod_le _ _).trans (by
    simp only [natDegree_X_add_C, sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega)
  let p : K[X] := C ((∏ e, (Γ.degree e : K)⁻¹ *
      ((-1) ^ Γ.degree e * (Γ.degree e : K) ^ (2 * Γ.degree e) /
        ((Γ.degree e).factorial ^ 2 * 1 ^ (2 * Γ.degree e))) *
          lineBundleFactor 1 y (-1) (Γ.degree e)) * (∏ v, c v) /
      (Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ)) *
    ((∏ e, r e) * ∏ v, q v ^ ((Γ.flags v).length - 1))
  refine ⟨p, ?_, fun x => ?_⟩
  · have h3 : ∑ e, (Γ.degree e - 1) + Γ.numEdges = d := by
      rw [← sum_degree_eq hd, ← sum_congr rfl fun e _ => Nat.sub_add_cancel (Γ.degree_pos e)]
      simp [sum_add_distrib]
    have h4 : ∑ v, ((Γ.flags v).length - 1) + Γ.numVertices = 2 * Γ.numEdges := by
      rw [← sum_length_flags, ← sum_congr rfl fun v _ => Nat.sub_add_cancel (length_flags_pos Γ v)]
      simp [sum_add_distrib]
    have h5 : p.natDegree ≤ ∑ e, (Γ.degree e - 1) + ∑ v, ((Γ.flags v).length - 1) :=
      (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add
        ((natDegree_prod_le _ _).trans (sum_le_sum fun e _ => hr e))
        ((natDegree_prod_le _ _).trans (sum_le_sum fun v _ => natDegree_pow_le.trans
          ((Nat.mul_le_mul_left _ (hq v)).trans (mul_one _).le)))))
    omega
  · rw [conifoldTerm, prod_congr rfl fun v _ => hc v x]
    simp only [p, eval_mul, eval_C, eval_prod, eval_pow, prod_mul_distrib, r, eval_add, eval_X,
      edgeContribution, lineBundleFactor_neg_one]
    ring

/-- The sum over the graphs of genus zero and degree `d` is a polynomial of degree less than `d` in
the weight of the first summand. -/
theorem exists_eval_eq_conifoldSum (d : ℕ) (y : K) :
    ∃ p : K[X], p.natDegree ≤ d - 1 ∧ ∀ x, conifoldSum 1 0 d x y = p.eval x := by
  have := finite_conifoldGraphs 0 d
  have := Fintype.ofFinite {Γ : resolvedConifold.LocalizationGraph //
    Γ.totalGenus = 0 ∧ Γ.curveClass = conifoldClass d}
  choose p hp h using fun Γ : {Γ : resolvedConifold.LocalizationGraph //
    Γ.totalGenus = 0 ∧ Γ.curveClass = conifoldClass d} =>
      exists_eval_eq_conifoldTerm Γ.2.1 Γ.2.2 y
  refine ⟨∑ Γ, p Γ, natDegree_sum_le_of_forall_le _ _ fun Γ _ => hp Γ, fun x => ?_⟩
  rw [conifoldSum, finsum_eq_sum_of_fintype, eval_finsetSum]
  exact sum_congr rfl fun Γ _ => h Γ x

/-- **The graph sum of genus zero and degree at most four** does not depend on the torus. -/
theorem conifoldSum_small_degree {K : Type} [Field K] [Algebra ℚ K] {d : ℕ} (hd : 0 < d)
    (h4 : d ≤ 4) (x y : K) : conifoldSum 1 0 d x y = 1 / (d : K) ^ 3 := by
  classical
  have := algebraRat.charZero K
  have h0 {a b : K} (h : a = 0 ∨ b = 0 ∨ a + 1 = 0 ∨ b + 1 = 0) :
      conifoldSum 1 0 d a b - 1 / (d : K) ^ 3 = 0 :=
    sub_eq_zero.2 (conifoldSum_genus_zero one_ne_zero hd h)
  have hv {a b : K} (h : 1 + a + b = 0) : conifoldSum 1 0 d a b - 1 / (d : K) ^ 3 = 0 := by
    rw [conifoldSum_eq (hasHodgeNumbers_one.mono zero_le_one) hd one_ne_zero h,
      GopakumarVafa.conifoldNumber_zero]
    simp
  have hex (a b : K) : conifoldSum 1 0 d (-1 - a) (-1 - b) = conifoldSum 1 0 d a b := by
    rw [← conifoldSum_exchange 1]
    refine finsum_congr fun Γ => ?_
    rw [← conifoldTerm_smul (t := 1) (neg_ne_zero.2 one_ne_zero)]
    congr 1 <;> ring
  have key {b : K} (hb : b ≠ 0) (hb' : b + 1 ≠ 0) : ∃ c : K, ∀ a,
      conifoldSum 1 0 d a b - 1 / (d : K) ^ 3 = c * (a * (a + 1) * (a + 1 + b)) := by
    obtain ⟨p, hp, h⟩ := exists_eval_eq_conifoldSum d b
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, -1, -1 - b} : Finset K)
    simp only [mem_insert, mem_singleton, not_or] at hu
    obtain ⟨u0, u1, u2⟩ := hu
    have e1 : u + 1 ≠ 0 := fun h => u1 (by linear_combination h)
    have e2 : u + 1 + b ≠ 0 := fun h => u2 (by linear_combination h)
    set c := (p.eval u - 1 / (d : K) ^ 3) / (u * (u + 1) * (u + 1 + b))
    have hz : p - C (1 / (d : K) ^ 3) - C c * (X * (X + 1) * (X + 1 + C b)) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ {u, 0, -1, -1 - b} ?_ ?_
      · have hp (a : K) : p.eval a = conifoldSum 1 0 d a b := (h a).symm
        simp only [mem_insert, mem_singleton, eval_sub, eval_C, eval_mul, eval_X, eval_add,
          eval_one]
        rintro a (rfl | rfl | rfl | rfl)
        · simp only [c]
          field_simp
          ring
        · rw [hp, h0 (.inl rfl)]
          ring
        · rw [hp, h0 (.inr (.inr (.inl (by ring))))]
          ring
        · rw [hp, hv (by ring)]
          ring
      · have h1 : (-1 : K) ≠ -1 - b := fun h => hb (by linear_combination h)
        have h2 : (0 : K) ≠ -1 - b := fun h => hb' (by linear_combination h)
        rw [card_insert_of_notMem (by simp [u0, u1, u2]), card_insert_of_notMem (by simp [h2]),
          card_pair h1]
        refine Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
          (max_le (hp.trans (by omega)) ((natDegree_C _).trans_le (Nat.zero_le 3)))) ?_))
        compute_degree
    refine ⟨c, fun a => ?_⟩
    have := congrArg (eval a) hz
    simp only [eval_sub, eval_C, eval_mul, eval_X, eval_add, eval_one, eval_zero] at this
    rw [h]
    linear_combination this
  by_cases hy : y = 0 ∨ y + 1 = 0
  · exact sub_eq_zero.1 (h0 (by tauto))
  obtain ⟨y0, y1⟩ := not_or.1 hy
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, -1, -1 - y, y} : Finset K)
  simp only [mem_insert, mem_singleton, not_or] at hu
  obtain ⟨u0, u1, u2, u3⟩ := hu
  have e1 : u + 1 ≠ 0 := fun h => u1 (by linear_combination h)
  have e2 : u + 1 + y ≠ 0 := fun h => u2 (by linear_combination h)
  have e3 : u - y ≠ 0 := sub_ne_zero.2 u3
  obtain ⟨c, hc⟩ := key y0 y1
  obtain ⟨c', hc'⟩ := key (b := -1 - y) (fun h => y1 (by linear_combination -h))
    fun h => y0 (by linear_combination -h)
  obtain ⟨e, he⟩ := key u0 e1
  have h1 := he y
  have h2 := he (-1 - y)
  rw [conifoldSum_swap, hc] at h1
  rw [conifoldSum_swap, hc'] at h2
  have h3 := hc' (-1 - u)
  rw [hex, hc] at h3
  have h5 : c * (u * (u + 1)) = e * (y * (y + 1)) :=
    mul_right_cancel₀ e2 (by linear_combination h1)
  have h6 : c' * (u * (u + 1)) = e * (y * (y + 1)) :=
    mul_right_cancel₀ e3 (by linear_combination h2)
  have h7 : c * (u * (u + 1)) = -(c' * (u * (u + 1))) :=
    mul_right_cancel₀ e2 (by linear_combination h3)
  have h8 : c = 0 := by
    have : c * (u * (u + 1)) = 0 := by linear_combination (h5 - h6 + h7) / 2
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero u0 e1)
  exact sub_eq_zero.1 (by rw [hc, h8, zero_mul])

/-- **The virtual integral of genus zero and degree at most four** is `1 / d ^ 3` for every torus.
-/
theorem virtualIntegral_small_degree {d : ℕ} (hd : 0 < d) (h : d ≤ 4) (t a b : ℂ) :
    virtualIntegral t 0 d a b = 1 / (d : ℂ) ^ 3 := by
  obtain rfl | ht := eq_or_ne t 0
  · rw [virtualIntegral_zero]
    exact virtualIntegral_genus_zero hd (.inl rfl)
  rw [← conifoldSum_small_degree hd h (a / t) (b / t), ← virtualIntegral_eq_conifoldSum one_ne_zero
    0 hd, ← virtualIntegral_smul ht 1 0 hd, mul_one, mul_div_cancel₀ _ ht, mul_div_cancel₀ _ ht]

end StatementNotions.GromovWitten
