/-
The scalar of a vertex with its edges ending on a wall in negative order.
-/
import Canon.Lemmas.Skein.SLnCut.VertexWeight
import Canon.Lemmas.Skein.SLnCut.CapRemoval
import Canon.Lemmas.Garside.PermBraid

/-!
# The scalar of a vertex at a wall

The vertex relation followed by trivial arcs gives a scalar that depends on the states read by
increasing height.  An exchange of two neighbouring heights multiplies it by a constant.

## Main definitions

* `Skein.WallTangle.starValue`: the scalar in negative order.
* `Skein.WallTangle.exchangeFactor`: its eigenvalue under an exchange.

## Main results

* `Skein.WallTangle.starValue_exchange`: the exchange.
* `Skein.WallTangle.exchangeFactor_pow_mul_starValue`: the scalar in positive order.
-/

noncomputable section

namespace Skein

namespace WallTangle

open Garside.Perm SLnSkein

variable {R : Type*} [CommRing R] {m n : ℕ} {v : Rˣ}

/-- The scalar of a vertex with edges to a wall in negative order, the states `u` read by
increasing height. -/
def starValue (v : Rˣ) (u : Fin n → Fin n) : R :=
  ∑ σ : Equiv.Perm (Fin n), vertexWeight v σ * ∏ a, capWeight v (σ (Fin.rev a)) (u (Fin.rev a))

/-- The factor of an exchange of two neighbouring heights. -/
def exchangeFactor (n : ℕ) (v : Rˣ) : Rˣ :=
  v⁻¹ ^ 2 * (-qParam n v)⁻¹

/-- The product of the cap weights is a constant when the permutation matches the states and zero
otherwise. -/
theorem prod_capWeight (σ : Equiv.Perm (Fin n)) (u : Fin n → Fin n) :
    (∏ a, capWeight v (σ (Fin.rev a)) (u (Fin.rev a)) : R) =
      if ∀ j, σ j = Fin.rev (u j) then ((∏ i : Fin n, wallConst v i : Rˣ) : R) else 0 := by
  rw [Fintype.prod_equiv Fin.revPerm _ (fun j => (capWeight v (σ j) (u j) : R)) fun a => by simp]
  simp only [capWeight]
  rw [Fintype.prod_ite_zero, Units.coe_prod, Equiv.prod_comp σ fun i => (wallConst v i : R)]
  split_ifs <;> rfl

/-- Repeated states give the scalar zero. -/
theorem starValue_of_not_injective {u : Fin n → Fin n} (h : ¬ Function.Injective u) :
    starValue v u = (0 : R) := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [prod_capWeight, if_neg fun hσ => h fun a b hab => σ.injective ?_, mul_zero]
  rw [hσ, hσ, hab]

/-- The product of the wall constants. -/
theorem prod_wallConst (n : ℕ) (v : Rˣ) :
    (∏ i, wallConst (n := n) v i) = v ^ (2 * n.choose 2) * (-qParam n v) ^ n.choose 2 := by
  have h2 : (n - 1) * n = 2 * n.choose 2 := by
    rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n), mul_comm]
  simp only [wallConst, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n, h2]
  congr 2
  rw [Fin.sum_univ_eq_sum_range fun i => n - 1 - i, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id, Nat.choose_two_right]

/-- The reversal has the largest number of inversions. -/
theorem invCount_rev (m : ℕ) :
    invCount (Fin.revPerm : Equiv.Perm (Fin (m + 1))) = (m + 1).choose 2 := by
  have h := two_mul_invCount_revPerm (m := m)
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  omega

/-- The weight of a vertex is a power of the parameters by the inversions. -/
theorem vertexWeight_eq (v : Rˣ) (σ : Equiv.Perm (Fin n)) :
    vertexWeight v σ =
      (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ * (-qParam n v) ^ invCount σ : Rˣ) : R) := by
  simp [vertexWeight, qParam]

/-- The powers of the two normalisations combine. -/
theorem mul_qParam_pow (m : ℕ) (v : Rˣ) :
    v ^ (2 * (m + 1).choose 2) * (-qParam (m + 1) v) ^ ((m + 1).choose 2 + (m + 1).choose 2) =
      v ^ ((m + 1).choose 2 * (2 * (m + 1) + 1) + (m + 1).choose 2 * (2 * (m + 1) + 1)) := by
  rw [← two_mul, pow_mul (-qParam (m + 1) v), neg_sq, qParam, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- The scalar at distinct states is a power by their inversions. -/
theorem starValue_perm (τ : Equiv.Perm (Fin (m + 1))) :
    starValue v τ = ((v ^ ((m + 1).choose 2 * (2 * (m + 1) + 1)) *
      (-qParam (m + 1) v)⁻¹ ^ invCount τ : Rˣ) : R) := by
  rw [starValue, Finset.sum_eq_single (Fin.revPerm * τ)]
  · rw [prod_capWeight,
      if_pos (show ∀ j, (Fin.revPerm * τ : Equiv.Perm (Fin (m + 1))) j = Fin.rev (τ j) from
        fun _ => rfl),
      vertexWeight_eq, ← Units.val_mul, prod_wallConst]
    congr 1
    have hi := invCount_revPerm_mul τ
    rw [invCount_rev] at hi
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    rw [← mul_assoc (v ^ ((m + 1).choose 2 * (2 * (m + 1) + 1))) (v ^ _), ← pow_add v,
      inv_pow (-qParam (m + 1) v), eq_mul_inv_iff_mul_eq, ← mul_qParam_pow m v,
      pow_add _ ((m + 1).choose 2)]
    conv_rhs => arg 2; arg 1; rw [← hi, pow_add]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · intro σ _ hσ
    rw [prod_capWeight, if_neg fun h => hσ (Equiv.ext fun j => ?_), mul_zero]
    rw [h j]
    rfl
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The scalar is an eigenvector of the exchange of two neighbouring heights. -/
theorem starValue_exchange (u : Fin (m + 1) → Fin (m + 1)) (k : Fin m) :
    posStay v (u k.castSucc) (u k.succ) * starValue v u +
        posSwap v (u k.castSucc) (u k.succ) * starValue v (u ∘ adjSwap k) =
      (exchangeFactor (m + 1) v : R) * starValue v u := by
  by_cases hu : Function.Injective u
  swap
  · rw [starValue_of_not_injective hu, starValue_of_not_injective fun h => hu
      ((Function.Injective.of_comp_iff' u (adjSwap k).bijective).1 h)]
    simp
  obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin (m + 1)), ⇑τ = u :=
    ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.1 hu), rfl⟩
  rw [show ⇑τ ∘ ⇑(adjSwap k) = ⇑(τ * adjSwap k) from rfl, starValue_perm, starValue_perm]
  rcases lt_trichotomy (τ k.castSucc) (τ k.succ) with h | h | h
  · rw [posStay, posSwap, if_neg h.not_gt, if_neg h.ne, invCount_mul_adjSwap_of_lt h,
      exchangeFactor]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, inv_neg, Units.val_neg]
    ring
  · simp [Fin.ext_iff] at h
  · rw [posStay, posSwap, if_pos h, if_neg h.ne', exchangeFactor,
      ← invCount_mul_adjSwap_of_gt h]
    have hq : ((qParam (m + 1) v)⁻¹ : Rˣ).val * (qParam (m + 1) v : R) = 1 := Units.inv_mul _
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, inv_neg, Units.val_neg]
    linear_combination (-((↑v⁻¹ : R) ^ 2 *
      (v : R) ^ ((m + 1).choose 2 * (2 * (m + 1) + 1)) *
      (-((qParam (m + 1) v)⁻¹ : Rˣ).val) ^ invCount (τ * adjSwap k))) * hq

/-- In positive order the scalar is the coefficient of the vertex relation. -/
theorem exchangeFactor_pow_mul_starValue (st : Fin (m + 1) → Fin (m + 1)) :
    ((exchangeFactor (m + 1) v ^ (m + 1).choose 2 : Rˣ) : R) * starValue v st =
      ∑ σ : Equiv.Perm (Fin (m + 1)),
        if st = fun a => σ (Fin.rev a) then vertexWeight v σ else 0 := by
  classical
  by_cases hu : Function.Injective st
  swap
  · rw [starValue_of_not_injective hu, mul_zero, Finset.sum_eq_zero]
    intro σ _
    exact if_neg fun h => hu (by rw [h]; exact σ.injective.comp Fin.rev_injective)
  obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin (m + 1)), ⇑τ = st :=
    ⟨Equiv.ofBijective st (Finite.injective_iff_bijective.1 hu), rfl⟩
  rw [Finset.sum_eq_single (τ * Fin.revPerm) (fun σ _ hσ => if_neg fun h => hσ ?_)
    fun h => absurd (Finset.mem_univ _) h, if_pos, starValue_perm, vertexWeight_eq,
    ← Units.val_mul]
  · congr 1
    have hi := invCount_mul_revPerm τ
    rw [invCount_rev] at hi
    rw [eq_inv_mul_iff_mul_eq, inv_pow _ (invCount τ), ← mul_assoc, ← mul_assoc,
      mul_inv_eq_iff_eq_mul, ← pow_add, hi, exchangeFactor, mul_pow, inv_pow, inv_pow, inv_pow,
      ← pow_mul, ← mul_assoc, mul_right_comm, mul_inv_eq_iff_eq_mul, mul_right_comm,
      mul_inv_eq_iff_eq_mul, ← pow_add v, ← mul_qParam_pow m v, ← pow_add (-qParam (m + 1) v),
      mul_comm _ (v ^ _)]
  · funext a
    simp
  · refine Equiv.ext fun a => ?_
    have := congrFun h (Fin.rev a)
    simpa using this.symm

end WallTangle

end Skein
