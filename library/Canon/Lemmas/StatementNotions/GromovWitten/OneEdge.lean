/-
The formula of Faber and Pandharipande for the invariants of the resolved conifold.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Opposite
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldInvariant
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldValues

/-!
# Maps with one ramified line

Faber and Pandharipande choose an action of a torus on the resolved conifold for which only those
fixed maps to the line count that are ramified over the two fixed points, with a contracted curve at
each of them.

## Main definitions

* `StatementNotions.GromovWitten.topLambdaIntegral`: what the contracted curve counts.

## Main results

* `StatementNotions.GromovWitten.conifoldInvariant_eq_sum`: **their formula**.
-/

noncomputable section

open Finset GromovWitten MvPolynomial
open scoped Nat

namespace StatementNotions.GromovWitten

/-- **With the weights `0`, `1` and `-1`, `0` of the two summands** at the fixed points a vertex on
more than one edge does not contribute: one of the weights there is zero. -/
theorem conifoldTerm_eq_zero (Γ : resolvedConifold.LocalizationGraph) (v : Fin Γ.numVertices)
    (hv : 1 < (Γ.flags v).length) : conifoldTerm (1 : ℚ) 0 (-1) Γ = 0 := by
  have h : ∏ i, conifoldWeight (1 : ℚ) 0 (-1) (Γ.place v) i = 0 := by
    rw [Fin.prod_univ_three, conifoldWeight]
    split_ifs <;> simp
  rw [conifoldTerm, prod_eq_zero (mem_univ v), mul_zero, zero_div]
  rw [vertex_eq_ite, if_neg (by omega), h, zero_mul, zero_div, zero_zpow _ (by omega), zero_mul,
    ite_self]

/-- The integral `b_g` of `ψ ^ (2 g - 2) λ_g` over `M̄_{g,1}`, with `b_0 = 1`. -/
def topLambdaIntegral (g : ℕ) : ℚ :=
  if g = 0 then 1 else hodgeIntegral g {2 * g - 2} (X g)

/-- The end of a line where the torus acts on one of the summands with weight zero. -/
theorem vertex_zero_weight {g : ℕ} (H : HasHodgeNumbers g) (z : ℚ) :
    markedVertexContribution g ![0, 1, -1] (fun _ : Fin 1 => z) 0 =
      z ^ (1 - 2 * (g : ℤ)) * topLambdaIntegral g := by
  by_cases hg : g = 0
  · subst hg
    simp [vertex_zero_one, topLambdaIntegral]
  have hΛ : dualHodgePolynomial g (0 : ℚ) = C ((-1) ^ g) * X g := by
    rw [dualHodgePolynomial, sum_range_succ, sum_eq_zero fun i hi => by
      rw [zero_pow (by have := mem_range.1 hi; omega), mul_zero, C_0, zero_mul]]
    simp
  have h (d : Multiset ℕ) : hodgeIntegral g d
      (∏ i, dualHodgePolynomial g ((![0, 1, -1] : Fin 3 → ℚ) i)) = hodgeIntegral g d (X g) := by
    rw [Fin.prod_univ_three, mul_assoc, mul_comm]
    refine (H.hodgeIntegral_opposite d 1 _).trans ?_
    rw [one_pow, Matrix.cons_val_zero, hΛ, hodgeIntegral_C_mul, ← mul_assoc, ← mul_pow]
    norm_num
  rw [vertex_eq_sum _ _ _ fun h => absurd h hg, topLambdaIntegral, if_neg hg, Nat.cast_one,
    sub_self, zpow_zero, one_mul]
  simp only [h]
  rw [sum_eq_single (fun _ => (⟨2 * g - 2, by omega⟩ : Fin (3 * g + 1 + 1)))]
  · rw [Fin.prod_univ_one, show 1 - 2 * (g : ℤ) = -((2 * g - 2 : ℕ) + 1 : ℕ) by omega, zpow_neg,
      zpow_natCast, inv_pow]
    rfl
  · intro k _ hk
    rw [hodgeIntegral_eq_zero g _ (isWeightedHomogeneous_X ℚ (id : ℕ → ℕ) g), mul_zero]
    intro h
    refine hk (funext fun j => Fin.ext ?_)
    simp at h
    rw [Subsingleton.elim j 0]
    simp
    omega
  · simp

/-- The ramified line, where the torus acts at each end on one of the summands with weight zero. -/
theorem edgeContribution_zero_weight {d : ℕ} (hd : 0 < d) :
    edgeContribution (1 : ℚ) 0 (-1) (-1) (-1) d = -(d : ℚ)⁻¹ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hd
  rw [zero_add] at hd ⊢
  have h (c : ℚ) : lineBundleFactor c 0 (-1) (n + 1) = n ! * (c / (n + 1 : ℕ)) ^ n := by
    have e (j : ℕ) : 0 + j * c / ((n + 1 : ℕ) : ℚ) = j * (c / (n + 1 : ℕ)) := by ring
    simp only [lineBundleFactor_neg_one, Nat.add_sub_cancel, e]
    rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      ← prod_Ico_id_eq_factorial n, Nat.cast_prod]
    rfl
  have h' := lineBundleFactor_neg_one_neg (-1 : ℚ) 0 hd
  rw [neg_neg, zero_add, h] at h'
  have hn : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hs : (-1 : ℚ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [edgeContribution, h', h, Nat.factorial_succ, div_pow, div_pow]
  push_cast
  field_simp
  linear_combination -((n : ℚ) + 1) ^ (2 * n + 2) * hs

/-- **A graph with one edge** of degree `d`, with curves of genera `h 0` and `h 1` at its ends,
contributes `d ^ (2 g - 3) b_(h 0) b_(h 1)`, shared by its four numberings. -/
theorem conifoldTerm_coverGraph_eq {d : ℕ} (hd : 0 < d) {h : Fin 2 → ℕ}
    (H : HasHodgeNumbers (h 0 + h 1)) (v : Fin 2) (b : Bool) :
    conifoldTerm (1 : ℚ) 0 (-1) (coverGraph d hd h v b) =
      (d : ℚ) ^ (2 * ((h 0 + h 1 : ℕ) : ℤ) - 3) *
        (topLambdaIntegral (h 0) * topLambdaIntegral (h 1)) / 4 := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have h0 : markedVertexContribution (h 0) ![1, 0, -1] (fun _ : Fin 1 => 1 / (d : ℚ)) 0 =
      (d : ℚ) ^ (2 * (h 0 : ℤ) - 1) * topLambdaIntegral (h 0) := by
    rw [← neg_sub, ← inv_zpow', ← one_div, ← vertex_zero_weight (H.mono (Nat.le_add_right _ _)),
      ← vertex_perm _ _ (Equiv.swap 0 1)]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h1 : markedVertexContribution (h 1) ![-1, 0 + 1, -1 + 1] (fun _ : Fin 1 => -1 / (d : ℚ)) 0 =
      -(d : ℚ) ^ (2 * (h 1 : ℤ) - 1) * topLambdaIntegral (h 1) := by
    rw [← neg_sub, ← inv_zpow', ← one_div, ← Odd.neg_zpow ⟨-h 1, by ring⟩, ← neg_div,
      ← vertex_zero_weight (H.mono (Nat.le_add_left _ _)), ← vertex_perm _ _ (Equiv.swap 0 2)]
    congr 1
    rw [zero_add, neg_add_cancel]
    funext i
    fin_cases i <;> rfl
  have hz : (d : ℚ) ^ (2 * ((h 0 + h 1 : ℕ) : ℤ) - 3) =
      (d : ℚ)⁻¹ * (d : ℚ) ^ (2 * (h 0 : ℤ) - 1) * (d : ℚ) ^ (2 * (h 1 : ℤ) - 1) := by
    rw [← zpow_neg_one, ← zpow_add₀ hd', ← zpow_add₀ hd']
    congr 1
    push_cast
    ring
  rw [conifoldTerm_coverGraph, edgeContribution_zero_weight hd, h0, h1, hz]
  ring

/-- **The formula of Faber and Pandharipande**, p.15: `N_{g,d} = d ^ (2 g - 3) ∑ b_h b_k`, the sum
over the genera `h + k = g` of the curves at the two fixed points. -/
theorem conifoldInvariant_eq_sum {g : ℕ} (H : HasHodgeNumbers g) {d : ℕ} (hd : 0 < d) :
    conifoldInvariant g d = (d : ℚ) ^ (2 * (g : ℤ) - 3) *
      ∑ p ∈ antidiagonal g, topLambdaIntegral p.1 * topLambdaIntegral p.2 := by
  have hF (Γ : resolvedConifold.LocalizationGraph) (_ : Γ.totalGenus = g)
      (_ : Γ.curveClass = conifoldClass d) (hE : Γ.numEdges ≠ 1) :
      conifoldTerm (1 : ℚ) 0 (-1) Γ = 0 := by
    obtain ⟨v, hv⟩ : ∃ v, 1 < (Γ.flags v).length := by
      by_contra! h
      have h1 := sum_length_flags Γ
      have h2 := numVertices_le_numEdges_add_one Γ
      have h3 := sum_le_card_nsmul univ (fun v => (Γ.flags v).length) 1 fun v _ => h v
      have h4 := Γ.numEdges_pos
      simp at h3
      omega
    exact conifoldTerm_eq_zero Γ v hv
  have h := conifoldSum_eq H hd (one_ne_zero' ℚ) (show 1 + 0 + -1 = (0 : ℚ) by norm_num)
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [conifoldInvariant_eq H hd, ← h, conifoldSum, finsum_coverGraph hd g _ hF, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  refine (sum_congr rfl fun x _ => conifoldTerm_coverGraph_eq hd
    (H.mono (mem_antidiagonal.1 hp).le) x.1 x.2).trans ?_
  rw [sum_const, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    mem_antidiagonal.1 hp, show #(univ : Finset (Fin 2 × Bool)) = 4 from rfl, nsmul_eq_mul]
  push_cast
  ring

end StatementNotions.GromovWitten
