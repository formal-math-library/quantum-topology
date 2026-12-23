/-
The star operator of the standard form on `ℂ^d`.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Analytic.Primitive
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.L2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The star operator of the standard form

For the standard form the star sends the monomial with real indices `P` and imaginary indices `Q`
to `(-1) ^ #P` times the monomial of the complement.  Its pairing `ε_k top (f * star g)` is the
sum of the products of the coefficients, its square is `(-1) ^ d` and on middle forms killed by
the standard form it is `J`.

## Main definitions and results

* `HodgeRiemann.Form.stdStar`: the operator.
* `HodgeRiemann.Form.top_mul_stdStar`: its pairing.
* `HodgeRiemann.Form.stdStar_eq_J_of_primitive`: the primitive middle forms.
* `HodgeRiemann.Form.exists_sum_sq_le`, `HodgeRiemann.Form.exists_sum_sq_le_of_ker_le`: bounds
  on linear maps in the sums of the squares of the coefficients.
-/

open Finset

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d : ℕ}

/-- The star operator of the standard form. -/
def stdStar (d : ℕ) : Form d →ₗ[ℝ] Form d where
  toFun f S := (-1) ^ #(slice 0 Sᶜ) * f Sᶜ
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' r _ := funext fun _ => mul_left_comm _ r _

theorem stdStar_apply (f : Form d) (S : Finset (Coord d)) :
    stdStar d f S = (-1) ^ #(slice 0 Sᶜ) * f Sᶜ :=
  rfl

theorem card_compl_coord (S : Finset (Coord d)) : #(Sᶜ) = 2 * d - #(S) := by
  rw [card_compl]
  simp [Fintype.card_prod, mul_comm]

theorem card_le_two_mul (S : Finset (Coord d)) : #(S) ≤ 2 * d := by
  simpa [Fintype.card_prod, mul_comm] using card_le_univ S

theorem stdStar_mem_gr {k : ℕ} {f : Form d} (hf : f ∈ gr d k) :
    stdStar d f ∈ gr d (2 * d - k) := fun S hS => by
  rw [stdStar_apply, hf Sᶜ, mul_zero]
  have hle := card_le_two_mul S
  rw [card_compl_coord]
  omega

/-- The numbers of real indices of a set and of its complement sum to `d`. -/
theorem neg_one_pow_slice_compl (S : Finset (Coord d)) :
    (-1 : ℝ) ^ #(slice 0 S) * (-1) ^ #(slice 0 Sᶜ) = (-1) ^ d := by
  rw [← pow_add, slice_compl, card_add_card_compl, Fintype.card_fin]

theorem stdStar_stdStar (f : Form d) : stdStar d (stdStar d f) = (-1 : ℝ) ^ d • f := by
  ext S
  rw [stdStar_apply, stdStar_apply, compl_compl, smul_apply, ← neg_one_pow_slice_compl S]
  ring

/-- The sign of a set against its complement, times that of its real indices, is `ε`. -/
theorem hodgeSign_mul_prod_placeSign (S : Finset (Coord d)) :
    hodgeSign #(S) * (((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ) *
      (-1) ^ #(slice 0 S)) = 1 := by
  rw [prod_placeSign_compl, Int.cast_pow, Int.cast_neg, Int.cast_one]
  set P := slice 0 S
  set Q := slice 1 S
  set p := #(P ∩ Q)
  obtain ⟨k, hkS⟩ : ∃ k, k = #(S) := ⟨_, rfl⟩
  rw [← hkS]
  have hk : k = #(P \ Q) + #(Q \ P) + 2 * p := by
    rw [hkS, card_eq_card_slice S]
    change #(P) + #(Q) = _
    have := card_sdiff_add_card_inter P Q
    have := card_sdiff_add_card_inter Q P
    rw [inter_comm Q P] at this
    omega
  have hM : #(symmDiff P Q) = #(P \ Q) + #(Q \ P) :=
    card_union_of_disjoint disjoint_sdiff_sdiff
  rw [hodgeSign, ← pow_add, ← pow_add, hM, ← card_sdiff_add_card_inter P Q]
  refine Even.neg_one_pow ?_
  generalize #(P \ Q) = a at hk hM ⊢
  generalize #(Q \ P) = b at hk hM ⊢
  change Even (_ + ((a + b).choose 2 + b + (a + p)))
  subst hk
  have hchoose : 2 * (a + b).choose 2 + (a + b) = (a + b) * (a + b) := by
    induction (a + b) with
    | zero => rfl
    | succ n ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; linarith
  have heven : 2 * ((a + b + 2 * p) * (a + b + 2 * p + 1) / 2) =
      (a + b + 2 * p) * (a + b + 2 * p + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)
  rw [Nat.even_iff]
  have : (a + b + 2 * p) * (a + b + 2 * p + 1) / 2 =
      (a + b).choose 2 + (a + b) + p * (2 * (a + b) + 2 * p + 1) := by
    nlinarith
  rw [this]
  have hp : (p * (2 * (a + b) + 2 * p + 1)) % 2 = p % 2 := by
    rw [Nat.mul_mod]; simp [Nat.add_mod]
  omega

/-- The pairing of the standard star is the sum of the products of the coefficients. -/
theorem top_mul_stdStar {k : ℕ} {f : Form d} (hf : f ∈ gr d k) (g : Form d) :
    hodgeSign k * top d (f * stdStar d g) = ∑ S, f S * g S := by
  rw [top_mul, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : #(S) = k
  · rw [stdStar_apply, compl_compl, ← hS]
    linear_combination (f S * g S) * hodgeSign_mul_prod_placeSign S
  · simp [hf S hS]

/-- On middle forms killed by the standard form the star is multiplication by `i`. -/
theorem stdStar_eq_J_of_primitive {k : ℕ} (hd : d = 2 * k) {f : Form d} (hf : f ∈ gr d d)
    (hL : standardForm d * f = 0) : stdStar d f = J d f := by
  ext S
  have hk := placeSign_mul_compl_of_primitive hd hf hL S
  by_cases hS : #(S) = d
  · have hε : hodgeSign #(S) = (-1) ^ k := by
      rw [hS, hd, hodgeSign, mul_assoc, Nat.mul_div_cancel_left _ two_pos, pow_mul']
      rw [Odd.neg_one_pow ⟨k, rfl⟩]
    have hc : (-1 : ℝ) ^ #(slice 0 Sᶜ) = (-1) ^ #(slice 0 S) := by
      have h := neg_one_pow_slice_compl S
      rw [(Nat.even_iff.2 (by omega) : Even d).neg_one_pow] at h
      linear_combination (-1 : ℝ) ^ #(slice 0 S) * h -
        (-1 : ℝ) ^ #(slice 0 Sᶜ) * neg_one_pow_mul_self (R := ℝ) #(slice 0 S)
    have h1 := hodgeSign_mul_prod_placeSign S
    rw [hε] at h1
    rw [stdStar_apply, hc]
    linear_combination J d f S * neg_one_pow_mul_self (R := ℝ) k + (-1 : ℝ) ^ k * hk -
      ((-1 : ℝ) ^ #(slice 0 S) * f Sᶜ) * h1 +
      ((-1 : ℝ) ^ k * ((∏ a ∈ S, Coord.placeSign a Sᶜ : ℤ) : ℝ) * f Sᶜ) *
        neg_one_pow_mul_self (R := ℝ) #(slice 0 S)
  · have hJ : J d f ∈ gr d d := pullback_mem_gr _ hf
    refine ((stdStar_apply f S).trans ?_).trans (hJ S hS).symm
    have hle := card_le_two_mul S
    rw [hf Sᶜ, mul_zero]
    rw [card_compl_coord]
    omega

/-- A linear map is bounded in the sums of the squares of the coefficients. -/
theorem exists_sum_sq_le (F : Form d →ₗ[ℝ] Form d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ∑ S, F f S ^ 2 ≤ C * ∑ S, f S ^ 2 := by
  refine ⟨∑ S, ∑ T, F (monomial T) S ^ 2,
    sum_nonneg fun S _ => sum_nonneg fun T _ => sq_nonneg _, fun f => ?_⟩
  rw [sum_mul]
  refine sum_le_sum fun S _ => ?_
  conv_lhs => rw [← sum_smul_monomial f, map_sum, sum_apply]
  simp only [map_smul, smul_apply]
  rw [mul_comm]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- A linear map that vanishes on the kernel of another is bounded by it. -/
theorem exists_sum_sq_le_of_ker_le (F G : Form d →ₗ[ℝ] Form d)
    (h : LinearMap.ker G ≤ LinearMap.ker F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ∑ S, F f S ^ 2 ≤ C * ∑ S, G f S ^ 2 := by
  obtain ⟨H, hH⟩ := LinearMap.exists_extend
    ((LinearMap.ker G).liftQ F h ∘ₗ G.quotKerEquivRange.symm.toLinearMap)
  obtain ⟨C, hC, hb⟩ := exists_sum_sq_le H
  refine ⟨C, hC, fun f => le_of_eq_of_le ?_ (hb (G f))⟩
  have h1 : H (G f) = F f :=
    (LinearMap.congr_fun hH ⟨G f, LinearMap.mem_range_self G f⟩).trans <| by
    simp [LinearMap.quotKerEquivRange_symm_apply_image]
  rw [h1]

end Form

end HodgeRiemann
