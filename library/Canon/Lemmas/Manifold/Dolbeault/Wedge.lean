/-
The pointwise algebra of complex valued forms under the wedge product.
-/
import Canon.Lemmas.FurtherNotions.TopologicalWedge
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign

/-!
# The wedge product of complex valued alternating forms at a point

The wedge product is a normalised signed sum over permutations.  A form that is itself such a
sum can be substituted into the product, which gives associativity and, by the exchange of the two
blocks of arguments, graded commutativity.

* `Manifold.wedgeAt_eq_sum_of_eq_sum`: the product of two alternatizations.
* `Manifold.wedgeAt_assoc`, `Manifold.wedgeAt_comm`: the algebra laws.
* `Manifold.IsAntilinearForm.wedgeAt`: the product of forms of type `(0, p)` and `(0, q)`.
-/

open Equiv
open Complex (I)

namespace Manifold

variable {α : Type*} {m n p q r : ℕ}

/-- A signed sum over permutations changes by the sign when the arguments are permuted. -/
theorem sum_sign_mul_comp_perm (G : (Fin n → α) → ℂ) (v : Fin n → α) (τ : Perm (Fin n)) :
    ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℂ) * G (v ∘ ⇑σ ∘ ⇑τ) =
      ((Perm.sign τ : ℤ) : ℂ) * ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℂ) * G (v ∘ ⇑σ) := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  have h : ((Perm.sign τ : ℤ) : ℂ) * (Perm.sign τ : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  rw [Equiv.coe_mulRight, Perm.sign_mul, Units.val_mul, Int.cast_mul, Perm.coe_mul]
  calc ((Perm.sign σ : ℤ) : ℂ) * G (v ∘ ⇑σ ∘ ⇑τ)
      = ((Perm.sign τ : ℤ) : ℂ) * (Perm.sign τ : ℤ) *
          (((Perm.sign σ : ℤ) : ℂ) * G (v ∘ ⇑σ ∘ ⇑τ)) := by rw [h, one_mul]
    _ = _ := by ring

/-- A signed sum over the permutations of an index set, moved along a bijection of index sets. -/
theorem sum_sign_mul_comp_equiv (e : Fin m ≃ Fin n) (G : (Fin m → α) → ℂ) (v : Fin n → α) :
    ∑ σ : Perm (Fin m), ((Perm.sign σ : ℤ) : ℂ) * G ((v ∘ ⇑e) ∘ ⇑σ) =
      ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℂ) * G ((v ∘ ⇑σ) ∘ ⇑e) := by
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  rw [Perm.sign_permCongr]
  congr 2
  funext i
  simp

/-- Two alternatized blocks of arguments inside a signed sum count once for each permutation. -/
theorem sum_sign_mul_sum_sign_mul (F : (Fin p → α) → ℂ) (G : (Fin q → α) → ℂ)
    (v : Fin (p + q) → α) :
    ∑ σ : Perm (Fin (p + q)), ((Perm.sign σ : ℤ) : ℂ) *
        ((∑ π : Perm (Fin p), ((Perm.sign π : ℤ) : ℂ) * F ((v ∘ ⇑σ ∘ Fin.castAdd q) ∘ ⇑π)) *
          ∑ ρ : Perm (Fin q), ((Perm.sign ρ : ℤ) : ℂ) * G ((v ∘ ⇑σ ∘ Fin.natAdd p) ∘ ⇑ρ)) =
      (p.factorial : ℂ) * q.factorial * ∑ σ : Perm (Fin (p + q)), ((Perm.sign σ : ℤ) : ℂ) *
        (F (v ∘ ⇑σ ∘ Fin.castAdd q) * G (v ∘ ⇑σ ∘ Fin.natAdd p)) := by
  have key : ∀ (π : Perm (Fin p)) (ρ : Perm (Fin q)),
      ∑ σ : Perm (Fin (p + q)), ((Perm.sign σ : ℤ) : ℂ) *
        ((((Perm.sign π : ℤ) : ℂ) * F ((v ∘ ⇑σ ∘ Fin.castAdd q) ∘ ⇑π)) *
          (((Perm.sign ρ : ℤ) : ℂ) * G ((v ∘ ⇑σ ∘ Fin.natAdd p) ∘ ⇑ρ))) =
      ∑ σ : Perm (Fin (p + q)), ((Perm.sign σ : ℤ) : ℂ) *
        (F (v ∘ ⇑σ ∘ Fin.castAdd q) * G (v ∘ ⇑σ ∘ Fin.natAdd p)) := by
    intro π ρ
    have h := sum_sign_mul_comp_perm
      (fun u : Fin (p + q) → α => F (u ∘ Fin.castAdd q) * G (u ∘ Fin.natAdd p)) v
      (finSumFinEquiv.permCongr (sumCongr π ρ))
    have hL : ∀ σ : Perm (Fin (p + q)),
        (v ∘ ⇑σ ∘ ⇑(finSumFinEquiv.permCongr (sumCongr π ρ))) ∘ Fin.castAdd q =
          (v ∘ ⇑σ ∘ Fin.castAdd q) ∘ ⇑π := fun σ => by funext i; simp
    have hR : ∀ σ : Perm (Fin (p + q)),
        (v ∘ ⇑σ ∘ ⇑(finSumFinEquiv.permCongr (sumCongr π ρ))) ∘ Fin.natAdd p =
          (v ∘ ⇑σ ∘ Fin.natAdd p) ∘ ⇑ρ := fun σ => by funext i; simp
    simp only [hL, hR, Perm.sign_permCongr, Perm.sign_sumCongr, Units.val_mul,
      Int.cast_mul] at h
    have hπ : ((Perm.sign π : ℤ) : ℂ) * (Perm.sign π : ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    have hρ : ((Perm.sign ρ : ℤ) : ℂ) * (Perm.sign ρ : ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    calc _ = ((Perm.sign π : ℤ) : ℂ) * (Perm.sign ρ : ℤ) *
        ∑ σ : Perm (Fin (p + q)), ((Perm.sign σ : ℤ) : ℂ) *
          (F ((v ∘ ⇑σ ∘ Fin.castAdd q) ∘ ⇑π) * G ((v ∘ ⇑σ ∘ Fin.natAdd p) ∘ ⇑ρ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
      _ = _ := by
          rw [h, ← mul_assoc]
          simp only [Function.comp_assoc]
          convert one_mul _ using 2
          calc _ = ((Perm.sign π : ℤ) : ℂ) * (Perm.sign π : ℤ) *
              (((Perm.sign ρ : ℤ) : ℂ) * (Perm.sign ρ : ℤ)) := by ring
            _ = 1 := by rw [hπ, hρ, one_mul]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun π _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun ρ _ => key π ρ).trans ?_
  simp [Finset.mul_sum, Fintype.card_perm, mul_assoc]

/-- The alternatization of an alternating map is a multiple of it. -/
theorem sum_sign_mul_map_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : E [⋀^Fin n]→L[ℝ] ℂ) (v : Fin n → E) :
    ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℂ) * a (v ∘ ⇑σ) = (n.factorial : ℂ) * a v := by
  have h : ∀ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℂ) * a (v ∘ ⇑σ) = a v := fun σ => by
    have h1 := a.toAlternatingMap.map_perm v σ
    rw [Units.smul_def, zsmul_eq_mul] at h1
    calc _ = ((Perm.sign σ : ℤ) : ℂ) * (((Perm.sign σ : ℤ) : ℂ) * a v) := by
          congr 1
      _ = _ := by rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  simp [h, Fintype.card_perm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The value of the wedge product: a normalised signed sum over the permutations. -/
theorem wedgeAt_apply (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) (v : Fin (p + q) → E) :
    wedgeAt a b v = ((p.factorial : ℂ) * q.factorial)⁻¹ *
      ∑ σ : Perm (Fin (p + q)), ((Perm.sign σ : ℤ) : ℂ) *
        (a (v ∘ ⇑σ ∘ Fin.castAdd q) * b (v ∘ ⇑σ ∘ Fin.natAdd p)) := by
  simp [FurtherNotions.TopologicalWedge.wedgeAt_apply, FurtherNotions.TopologicalWedge.signedSum,
    Units.smul_def, Function.comp_assoc]

/-- The wedge product of two alternatizations is the alternatization of the product. -/
theorem wedgeAt_eq_sum_of_eq_sum {a : E [⋀^Fin p]→L[ℝ] ℂ} {b : E [⋀^Fin q]→L[ℝ] ℂ} {c d : ℂ}
    {A : (Fin p → E) → ℂ} {B : (Fin q → E) → ℂ}
    (ha : ∀ u, a u = c * ∑ π : Perm (Fin p), ((Perm.sign π : ℤ) : ℂ) * A (u ∘ ⇑π))
    (hb : ∀ u, b u = d * ∑ ρ : Perm (Fin q), ((Perm.sign ρ : ℤ) : ℂ) * B (u ∘ ⇑ρ))
    (v : Fin (p + q) → E) :
    wedgeAt a b v = c * d * ∑ σ : Perm (Fin (p + q)), ((Perm.sign σ : ℤ) : ℂ) *
      (A (v ∘ ⇑σ ∘ Fin.castAdd q) * B (v ∘ ⇑σ ∘ Fin.natAdd p)) := by
  have h := sum_sign_mul_sum_sign_mul A B v
  have hsum : ∑ σ : Perm (Fin (p + q)), ((Perm.sign σ : ℤ) : ℂ) *
        (a (v ∘ ⇑σ ∘ Fin.castAdd q) * b (v ∘ ⇑σ ∘ Fin.natAdd p)) =
      c * d * ((p.factorial : ℂ) * q.factorial * ∑ σ : Perm (Fin (p + q)),
        ((Perm.sign σ : ℤ) : ℂ) *
          (A (v ∘ ⇑σ ∘ Fin.castAdd q) * B (v ∘ ⇑σ ∘ Fin.natAdd p))) := by
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [ha, hb]; ring
  rw [wedgeAt_apply, hsum]
  have hp : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.factorial_ne_zero
  have hq : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.factorial_ne_zero
  field_simp

/-- An alternating map as a normalised alternatization of itself. -/
theorem eq_inv_factorial_mul_sum (a : E [⋀^Fin p]→L[ℝ] ℂ) (u : Fin p → E) :
    a u = (p.factorial : ℂ)⁻¹ * ∑ π : Perm (Fin p), ((Perm.sign π : ℤ) : ℂ) * a (u ∘ ⇑π) := by
  rw [sum_sign_mul_map_comp, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 p.factorial_ne_zero), one_mul]

/-- The wedge product is associative. -/
theorem wedgeAt_assoc (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ)
    (c : E [⋀^Fin r]→L[ℝ] ℂ) (v : Fin (p + q + r) → E) :
    wedgeAt (wedgeAt a b) c v =
      wedgeAt a (wedgeAt b c) (v ∘ ⇑(finCongr (Nat.add_assoc p q r).symm)) := by
  rw [wedgeAt_eq_sum_of_eq_sum (A := fun u => a (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd p))
      (B := c) (fun u => wedgeAt_apply a b u) (eq_inv_factorial_mul_sum c),
    wedgeAt_eq_sum_of_eq_sum (A := a)
      (B := fun u => b (u ∘ Fin.castAdd r) * c (u ∘ Fin.natAdd q))
      (eq_inv_factorial_mul_sum a) (fun u => wedgeAt_apply b c u)]
  have h := sum_sign_mul_comp_equiv (finCongr (Nat.add_assoc p q r).symm)
    (fun u : Fin (p + (q + r)) → E => a (u ∘ Fin.castAdd (q + r)) *
      (b ((u ∘ Fin.natAdd p) ∘ Fin.castAdd r) * c ((u ∘ Fin.natAdd p) ∘ Fin.natAdd q))) v
  simp only [Function.comp_assoc] at h ⊢
  rw [h]
  congr 1
  · simp only [mul_inv]; ring
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [mul_assoc]
  congr 3
  funext i
  simp only [Function.comp_apply]
  congr 2
  ext
  simp [Nat.add_assoc]

/-- The wedge product is graded commutative. -/
theorem wedgeAt_comm (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ)
    (v : Fin (p + q) → E) :
    wedgeAt a b v = (-1 : ℂ) ^ (p * q) *
      wedgeAt b a (v ∘ ⇑(finCongr (Nat.add_comm q p))) := by
  have he := sum_sign_mul_comp_equiv (finCongr (Nat.add_comm q p))
    (fun u : Fin (q + p) → E => b (u ∘ Fin.castAdd p) * a (u ∘ Fin.natAdd q)) v
  simp only [Function.comp_assoc] at he
  rw [wedgeAt_apply, wedgeAt_apply]
  simp only [Function.comp_assoc]
  rw [he]
  have h := sum_sign_mul_comp_perm (α := E)
    (fun u : Fin (p + q) → E => b ((u ∘ ⇑(finCongr (Nat.add_comm q p))) ∘ Fin.castAdd p) *
      a ((u ∘ ⇑(finCongr (Nat.add_comm q p))) ∘ Fin.natAdd q)) v (finRotate (p + q) ^ p)
  have hs : ((Perm.sign (finRotate (p + q) ^ p) : ℤ) : ℂ) = (-1) ^ (p * q) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    obtain ⟨n, hn⟩ : ∃ n, p + q = n + 1 := ⟨p + q - 1, by omega⟩
    rw [map_pow, Units.val_pow_eq_pow_val, Int.cast_pow]
    have : ((Perm.sign (finRotate (p + q)) : ℤ) : ℂ) = (-1) ^ n := by
      rw [hn, sign_finRotate]; simp
    rw [this, ← pow_mul, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (p * q)]
    congr 1
    have : n * p + p = p * p + p * q := by
      calc n * p + p = (p + q) * p := by rw [hn]; ring
        _ = p * p + p * q := by ring
    have h2 : (p * p + p) % 2 = 0 := by
      rw [← Nat.mul_succ]; exact Nat.even_iff.1 (Nat.even_mul_succ_self p)
    omega
  simp only [Function.comp_assoc] at h
  rw [← hs, mul_left_comm, ← h]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hrot : ∀ (j : ℕ) (i : Fin (p + q)),
      ((finRotate (p + q) ^ j) i : ℕ) = (i + j) % (p + q) := by
    intro j
    induction j with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ j ih =>
      intro i
      obtain ⟨n, hn⟩ : ∃ n, p + q = n + 1 := ⟨p + q - 1, by have := i.isLt; omega⟩
      rw [pow_succ', Perm.mul_apply]
      have := i.isLt
      have hgen : ∀ (N : ℕ) (x : Fin N), (finRotate N x : ℕ) = (x + 1) % N := by
        intro N x
        rcases N with _ | N
        · exact x.elim0
        · rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      rw [hgen, ih, Nat.mod_add_mod, Nat.add_assoc]
  rw [mul_comm (a _) (b _)]
  congr 3 <;> funext i <;> simp only [Function.comp_apply] <;> congr 2 <;> ext <;>
    simp [hrot]
  · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  · rw [show (i : ℕ) + q + p = p + q + i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- The wedge product is natural in the linear maps of the arguments. -/
theorem wedgeAt_compContinuousLinearMap (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ)
    (L : F →L[ℝ] E) :
    wedgeAt (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) =
      (wedgeAt a b).compContinuousLinearMap L := by
  ext v
  simp [wedgeAt_apply, Function.comp_def]

/-- The wedge product is additive in the first factor. -/
theorem wedgeAt_add_left (a a' : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeAt (a + a') b = wedgeAt a b + wedgeAt a' b := by
  ext v
  simp [wedgeAt_apply, add_mul, mul_add, Finset.sum_add_distrib]

/-- The wedge product is additive in the second factor. -/
theorem wedgeAt_add_right (a : E [⋀^Fin p]→L[ℝ] ℂ) (b b' : E [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeAt a (b + b') = wedgeAt a b + wedgeAt a b' := by
  ext v
  simp [wedgeAt_apply, mul_add, Finset.sum_add_distrib]

/-- The wedge product commutes with complex multiples of the first factor. -/
theorem wedgeAt_smul_left (c : ℂ) (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeAt (c • a) b = c • wedgeAt a b := by
  ext v
  simp [wedgeAt_apply, Finset.mul_sum, mul_left_comm c, mul_assoc]

/-- The wedge product commutes with complex multiples of the second factor. -/
theorem wedgeAt_smul_right (c : ℂ) (a : E [⋀^Fin p]→L[ℝ] ℂ) (b : E [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeAt a (c • b) = c • wedgeAt a b := by
  ext v
  simp [wedgeAt_apply, Finset.mul_sum, mul_left_comm c, mul_assoc]

end Manifold
