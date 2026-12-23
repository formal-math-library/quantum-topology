/-
The graph sum of the resolved conifold in genus zero, where the torus fixes a fibre.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.LowGenus
import Canon.Lemmas.AlgebraicGeometry.Moduli.GenusZero.Integrals
import Canon.Lemmas.StatementNotions.GromovWitten.BinomialSeries
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldSum
import Canon.Lemmas.StatementNotions.GromovWitten.StarGraph

/-!
# The graph sum of genus zero for a torus that fixes a fibre

If the torus acts trivially on the fibre of one summand of the normal bundle over a fixed point,
only the graphs contribute in which the vertices over this point lie on one edge each.  Those of
genus zero are stars.  Their sum is a coefficient of a power of the generalised binomial series.

## Main results

* `StatementNotions.GromovWitten.vertex_genus_zero`: a vertex of genus zero.
* `StatementNotions.GromovWitten.conifoldTerm_starGraph`: the term of a star.
* `StatementNotions.GromovWitten.conifoldSum_zero_left`: the sum is `1 / d ^ 3`.
-/

noncomputable section

open Finset GromovWitten
open scoped Nat

namespace StatementNotions.GromovWitten

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **A vertex of genus zero** at the ends of any number of covers. -/
theorem vertex_genus_zero (w : Fin 3 → K) {m : ℕ} (hm : 0 < m) {z : Fin m → K}
    (hz : ∀ j, z j ≠ 0) :
    markedVertexContribution 0 w z 0 = (∏ i, w i) ^ (m - 1) * (∏ j, (z j)⁻¹) *
      (∑ j, (z j)⁻¹) ^ ((m : ℤ) - 3) := by
  obtain rfl | rfl | h3 : m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
  · have := hz 0
    rw [vertex_zero_one]
    simp
    field_simp
  · have h0 := hz 0
    have h1 := hz 1
    rw [vertex_zero_two w hz, Fin.prod_univ_two, Fin.sum_univ_two, Fin.prod_univ_three,
      inv_add_inv h0 h1]
    norm_num
    field_simp
  · have h := sum_psiNumber_genusZero_mul_prod_pow (R := K) (ι := Fin m)
      (by simpa using h3) fun j => (z j)⁻¹
    rw [Fintype.card_fin] at h
    have hk (k : Fin m → Fin (3 * 0 + m + 1)) : (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
        hodgeIntegral 0 (univ.val.map fun j => (k j : ℕ)) (∏ i, dualHodgePolynomial 0 (w i)) =
          (∏ j, (z j)⁻¹) * (algebraMap ℚ K (psiNumber 0 (univ.val.map fun j => (k j : ℕ))) *
            ∏ j, (z j)⁻¹ ^ (k j : ℕ)) := by
      rw [hodgeIntegral_zero_prod_dual, mul_left_comm, ← prod_mul_distrib, mul_comm]
      exact congrArg _ (prod_congr rfl fun j _ => pow_succ' _ _)
    rw [vertex_eq_sum 0 w z fun _ => ⟨by omega, by omega⟩, mul_assoc,
      show (m : ℤ) - 1 = (m - 1 : ℕ) by omega, zpow_natCast,
      show (m : ℤ) - 3 = (m - 3 : ℕ) by omega, zpow_natCast, ← h]
    refine congrArg _ (Eq.trans ?_ (mul_sum _ _ _).symm)
    refine sum_bij_ne_zero (fun k _ _ j => (k j : ℕ)) ?_ ?_ ?_ ?_
    · intro k _ h0
      refine mem_piAntidiag.2 ⟨?_, by simp⟩
      by_contra hne
      refine h0 ?_
      rw [hk, psiNumber_eq_zero, map_zero, zero_mul, mul_zero]
      rw [Multiset.card_map, card_val, card_univ, Fintype.card_fin, ← sum_eq_multiset_sum]
      omega
    · exact fun k _ _ k' _ _ e => funext fun j => Fin.ext (congrFun e j)
    · intro d hd h0
      have hj (j) : d j < 3 * 0 + m + 1 := by
        have h1 : ∑ i, d i = m - 3 := (mem_piAntidiag.1 hd).1
        have : d j ≤ ∑ i, d i := single_le_sum (fun i _ => Nat.zero_le _) (mem_univ j)
        omega
      exact ⟨fun j => ⟨d j, hj j⟩, mem_univ _, (hk _).trans_ne h0, rfl⟩
    · exact fun k _ _ => hk k

/-- A sum over the ends of edges at a vertex. -/
theorem sum_get_flags {X : ToricTriangulation} (Γ : X.LocalizationGraph) (v : Fin Γ.numVertices)
    {M : Type*} [AddCommMonoid M] (f : Fin Γ.numEdges × Bool → M) :
    ∑ j : Fin (Γ.flags v).length, f ((Γ.flags v).get j) =
      ∑ e, ∑ b, if Γ.endVertex e b = v then f (e, b) else 0 := by
  have hend (w) (j : Fin (Γ.flags w).length) :
      Γ.endVertex ((Γ.flags w).get j).1 ((Γ.flags w).get j).2 = w :=
    of_decide_eq_true (List.mem_filter.1 ((Γ.flags w).get_mem j)).2
  rw [← Fintype.sum_prod_type', ← sum_flags Γ fun h => if Γ.endVertex h.1 h.2 = v then f h else 0,
    sum_eq_single v]
  · exact sum_congr rfl fun j _ => (if_pos (hend v j)).symm
  · exact fun w _ hw => sum_eq_zero fun j _ => if_neg (by rwa [hend w j])
  · exact fun h => (h (mem_univ v)).elim

section Star

variable {n : ℕ} (k : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 2))) (o : Fin (n + 1) → Bool)

/-- The ends of edges at the vertex where the covers of a star meet. -/
theorem sum_get_flags_zero {M : Type*} [AddCommMonoid M] (f : Fin (n + 1) × Bool → M) :
    ∑ j : Fin ((starGraph k σ o).flags (σ 0)).length, f (((starGraph k σ o).flags (σ 0)).get j) =
      ∑ e, f (e, o e) := by
  rw [sum_get_flags]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  cases h : o e <;> simp [h]

/-- The end of an edge at another vertex of a star. -/
theorem sum_get_flags_succ {M : Type*} [AddCommMonoid M] (f : Fin (n + 1) × Bool → M)
    (e : Fin (n + 1)) : ∑ j : Fin ((starGraph k σ o).flags (σ e.succ)).length,
      f (((starGraph k σ o).flags (σ e.succ)).get j) = f (e, !o e) := by
  rw [sum_get_flags]
  refine (sum_eq_single e (fun e' _ he => ?_) fun h => (h (mem_univ _)).elim).trans ?_
  · rw [Fintype.sum_bool]
    cases h : o e' <;> simp [h, he, (Fin.succ_ne_zero _).symm]
  · rw [Fintype.sum_bool]
    cases h : o e <;> simp [h, (Fin.succ_ne_zero _).symm]

/-- The vertex where the covers of a star meet. -/
theorem vertex_starGraph_zero {d : ℕ} (hd : ∑ e, (k e + 1) = d) (y : K) :
    markedVertexContribution 0 (conifoldWeight 1 0 y ((starGraph k σ o).place (σ 0)))
      (fun j : Fin ((starGraph k σ o).flags (σ 0)).length =>
        conifoldWeight (1 : K) 0 y ((starGraph k σ o).place (σ 0)) 0 /
          (starGraph k σ o).degree (((starGraph k σ o).flags (σ 0)).get j).1) 0 =
      (∏ e, (-(k e + 1 : ℕ) : K)) * ((y + 1) ^ n * (d : K) ^ ((n : ℤ) - 2)) := by
  have := algebraRat.charZero K
  have hw : conifoldWeight (1 : K) 0 y ((starGraph k σ o).place (σ 0)) = ![-1, 1, y + 1] := by
    simp [conifoldWeight]
  have hl : ((starGraph k σ o).flags (σ 0)).length = n + 1 := by
    simpa using sum_get_flags_zero k σ o fun _ => (1 : ℕ)
  have hp := congrArg Additive.toMul (sum_get_flags_zero k σ o fun h =>
    Additive.ofMul (-(k h.1 + 1 : ℕ) : K))
  rw [toMul_sum, toMul_sum] at hp
  have hs := sum_get_flags_zero k σ o fun h => (-(k h.1 + 1 : ℕ) : K)
  rw [hw, vertex_genus_zero _ (by rw [hl]; exact n.succ_pos) fun j => div_ne_zero (by simp)
    (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]
  have hz (j : Fin ((starGraph k σ o).flags (σ 0)).length) : ((![-1, 1, y + 1] : Fin 3 → K) 0 /
      (starGraph k σ o).degree (((starGraph k σ o).flags (σ 0)).get j).1)⁻¹ =
        -(k (((starGraph k σ o).flags (σ 0)).get j).1 + 1 : ℕ) := by
    rw [inv_div, Matrix.cons_val_zero, div_neg, div_one]
  have hn : (-1 : K) ^ n * (-1) ^ ((n : ℤ) - 2) = 1 := by
    rw [zpow_sub₀ (by simp), zpow_natCast, mul_div_assoc', ← mul_pow]
    simp
  have hD : (∑ e, (-(k e + 1 : ℕ) : K)) = -1 * d := by
    rw [sum_neg_distrib, neg_one_mul, ← hd, Nat.cast_sum]
  simp only [hz]
  rw [show ((starGraph k σ o).flags (σ 0)).length - 1 = n by omega,
    show (((starGraph k σ o).flags (σ 0)).length : ℤ) - 3 = n - 2 by omega, hs, hD, mul_zpow,
    Fin.prod_univ_three]
  refine (congrArg (fun p => _ * p * _) hp).trans ?_
  simp only [toMul_ofMul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
  rw [mul_pow]
  linear_combination (∏ e, (-(k e + 1 : ℕ) : K)) * ((y + 1) ^ n * (d : K) ^ ((n : ℤ) - 2)) * hn

/-- The end of a cover of a star over the first fixed point. -/
theorem vertex_starGraph_succ (y : K) (e : Fin (n + 1)) :
    markedVertexContribution 0 (conifoldWeight 1 0 y ((starGraph k σ o).place (σ e.succ)))
      (fun j : Fin ((starGraph k σ o).flags (σ e.succ)).length =>
        conifoldWeight (1 : K) 0 y ((starGraph k σ o).place (σ e.succ)) 0 /
          (starGraph k σ o).degree (((starGraph k σ o).flags (σ e.succ)).get j).1) 0 =
      ((k e + 1 : ℕ) : K)⁻¹ := by
  have key : ∀ (m : ℕ) (w : Fin 3 → K) (z : Fin m → K), m = 1 →
      markedVertexContribution 0 w z 0 = ∑ j, z j := by
    rintro _ w z rfl
    rw [vertex_zero_one, Fin.sum_univ_one]
  rw [key _ _ _ (by simpa using sum_get_flags_succ k σ o (fun _ => (1 : ℕ)) e)]
  refine (sum_get_flags_succ k σ o (fun h => conifoldWeight (1 : K) 0 y
    ((starGraph k σ o).place (σ e.succ)) 0 / (starGraph k σ o).degree h.1) e).trans ?_
  simp [conifoldWeight]

/-- A cover, where the torus fixes the fibre of the first summand over the first point. -/
theorem edgeContribution_zero (y : K) (j : ℕ) :
    edgeContribution 1 0 y (-1) (-1) (j + 1) = -logCoeff (-y) (j + 1) := by
  have := algebraRat.charZero K
  have hj : (j : K) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
  have hf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  have hI (f : ℕ → K) : ∏ i ∈ Icc 1 (j + 1 - 1), f i = ∏ i ∈ range j, f (i + 1) := by
    rw [Nat.add_sub_cancel, ← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range,
      Nat.add_sub_cancel]
    exact prod_congr rfl fun i _ => by rw [add_comm]
  have h1 : ∏ i ∈ range j, ((i + 1 : ℕ) : K) = j ! := by
    rw [← prod_range_add_one_eq_factorial, Nat.cast_prod]
  have h2 (i : ℕ) : y + (i + 1 : ℕ) / (j + 1 : ℕ) =
      -1 * (((j + 1) * -y - (i + 1)) / ((j : K) + 1)) := by
    push_cast
    field_simp
    ring
  rw [edgeContribution, lineBundleFactor_neg_one, lineBundleFactor_neg_one, hI, hI, logCoeff_succ]
  simp only [zero_add, mul_one, h2, prod_mul_distrib, prod_div_distrib, h1, prod_const, card_range]
  have h3 : (-1 : K) ^ (j + 1) * (-1) ^ j = -1 := by
    rw [← pow_add, show j + 1 + j = 2 * j + 1 by ring, pow_succ, pow_mul]
    simp
  rw [Nat.factorial_succ]
  push_cast
  generalize ∏ i ∈ range j, (((j : K) + 1) * -y - (i + 1)) = M
  field_simp
  linear_combination ((j : K) + 1) ^ (2 * j + 2) * M * h3

/-- The term of a star, where the torus fixes the fibre of the first summand over the first point.
-/
theorem conifoldTerm_starGraph {d : ℕ} (hd : ∑ e, (k e + 1) = d) (y : K) :
    conifoldTerm 1 0 y (starGraph k σ o) = (∏ e, logCoeff (-y) (k e + 1)) *
      ((y + 1) ^ n * (d : K) ^ ((n : ℤ) - 2)) / ((n + 2)! * (n + 1)! * 2 ^ (n + 1) : ℕ) := by
  have := algebraRat.charZero K
  rw [conifoldTerm]
  refine congrArg (· / _) ?_
  refine (congrArg₂ (· * ·) (prod_congr rfl fun e _ => edgeContribution_zero y (k e))
    ((Equiv.prod_comp σ _).symm.trans ((Fin.prod_univ_succ _).trans (congrArg₂ (· * ·)
      (vertex_starGraph_zero k σ o hd y) (prod_congr rfl fun e _ =>
        vertex_starGraph_succ k σ o y e))))).trans ?_
  have h : (∏ e, -logCoeff (-y) (k e + 1)) * (∏ e, (-(k e + 1 : ℕ) : K)) *
      ∏ e, ((k e + 1 : ℕ) : K)⁻¹ = ∏ e, logCoeff (-y) (k e + 1) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    rw [neg_mul_neg, mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 (k e).succ_ne_zero)]
  linear_combination ((y + 1) ^ n * (d : K) ^ ((n : ℤ) - 2)) * h

end Star

/-- **If the torus fixes the fibre of the first summand over the first point**, the sum over the
graphs of genus zero is over stars, and it is the coefficient of a generalised binomial series. -/
theorem conifoldSum_zero_left {d : ℕ} (hd : 0 < d) (y : K) :
    conifoldSum 1 0 d 0 y = 1 / (d : K) ^ 3 := by
  have := algebraRat.charZero K
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [conifoldSum, finsum_starGraph (conifoldTerm 1 0 y) fun Γ v hg hv hl => ?_]
  · have h (n : ℕ) (hn : n ∈ range d) :
        ∑ k ∈ finsuppAntidiag (univ : Finset (Fin (n + 1))) (d - (n + 1)),
          ∑ x : Equiv.Perm (Fin (n + 2)) × (Fin (n + 1) → Bool),
            conifoldTerm 1 0 y (starGraph k x.1 x.2) =
        ((1 - -y) * d) ^ n / (n + 1)! *
          PowerSeries.coeff d (PowerSeries.mk (logCoeff (-y)) ^ (n + 1)) * ((d : K) ^ 2)⁻¹ := by
      have hn' := mem_range.1 hn
      rw [coeff_log_pow_eq_sum _ hn', mul_sum, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hk' : ∑ e, (k e + 1) = d := by
        have h : ∑ e, k e = d - (n + 1) := (mem_finsuppAntidiag.1 hk).1
        simp only [sum_add_distrib, h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      rw [sum_congr rfl fun x _ => conifoldTerm_starGraph k x.1 x.2 hk' y, sum_const, card_univ,
        Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, zpow_sub₀ hd', zpow_natCast, nsmul_eq_mul, sub_neg_eq_add, add_comm 1 y,
        mul_pow]
      have h1 : ((n + 2)! : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2 : ((n + 1)! : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      push_cast
      field_simp
    rw [sum_congr rfl h, ← sum_mul, sum_coeff_log_pow _ hd]
    field_simp
  · have h : ∏ i, conifoldWeight (1 : K) 0 y (Γ.place v) i = 0 := by
      rw [Fin.prod_univ_three, conifoldWeight, if_pos hv]
      simp
    rw [conifoldTerm, prod_eq_zero (mem_univ v), mul_zero, zero_div]
    rw [vertex_eq_ite, if_neg (by omega), h, zero_mul, zero_div, zero_zpow _ (by omega), zero_mul,
      ite_self]

end StatementNotions.GromovWitten
