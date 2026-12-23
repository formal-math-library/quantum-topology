/-
The weights of the Weyl modules of the restricted quantum group of rank one.
-/
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# The weights of the Weyl modules in rank one

At a root of unity the eigenvalues of the elements `K_i` do not separate the weights; together
with the eigenvalues of the binomial elements `[K_i; 0 choose t]` they do.

* `QuantumGroup.qBinomialInt_succ_succ`: Pascal's rule for Gaussian binomial coefficients with
  an integer upper argument.
* `QuantumGroup.eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq`: two different integers `a`, `b`
  are separated by the scalars `v ^ a`, `[a choose t]`: an element `c` of a commutative ring with
  `v ^ a * c = v ^ b * c` and `[a choose t] c = [b choose t] c` for all `t` is zero.
* `Tilting.exists_eq_of_weightSpace_weylModule_ne_bot`: in rank one, every weight of the Weyl
  module of highest weight `n` is one of `n, n - 2, …, -n`, at every unit `ζ` of every
  commutative ring.
* `Tilting.weightSpace_weylModule_ne_bot`: each of these is a weight, over a nontrivial ring.
-/

namespace QuantumGroup

section Separation

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- Pascal's rule for an integer upper argument:
`[m + 1 choose t + 1] = v^(-(t+1)) [m choose t + 1] + v^(m - t) [m choose t]`. -/
theorem qBinomialInt_succ_succ (m : ℤ) (t : ℕ) :
    qBinomialInt v (m + 1) (t + 1) =
      ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) * qBinomialInt v m (t + 1) +
        ((v ^ (m - (t : ℤ)) : Rˣ) : R) * qBinomialInt v m t := by
  rcases m with n | p
  · rw [Int.ofNat_eq_natCast, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
      qBinomialInt_natCast, qBinomialInt_natCast, qBinomialInt_natCast, qBinomial_succ_succ]
  · rw [Int.negSucc_eq]
    rcases p with _ | p
    · have e0 : (-(((0 : ℕ) : ℤ) + 1) + 1) = ((0 : ℕ) : ℤ) := by norm_num
      rw [e0, qBinomialInt_natCast, qBinomial_zero_succ, qBinomialInt_neg_succ,
        qBinomialInt_neg_succ, Nat.zero_add, Nat.zero_add, qBinomial_self, qBinomial_self]
      have e1 : ((v ^ (-((((0 : ℕ) : ℤ)) + 1) - (t : ℤ)) : Rˣ) : R) =
          ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) := val_zpow_congr v (by push_cast; ring)
      rw [e1, pow_succ]
      ring
    · have e0 : (-(((p + 1 : ℕ) : ℤ) + 1) + 1) = -((p : ℤ) + 1) := by push_cast; ring
      rw [e0, qBinomialInt_neg_succ, qBinomialInt_neg_succ, qBinomialInt_neg_succ]
      have h := qBinomial_succ_succ' v (p + 1 + t) t
      have e1 : ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) * ((v ^ ((t : ℤ) + 1) : Rˣ) : R) = 1 := by
        rw [mul_comm]
        exact val_zpow_mul_neg v _
      have e2 : ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) *
          ((v ^ (-(((p + 1 + t : ℕ) : ℤ) - (t : ℤ))) : Rˣ) : R) =
          ((v ^ (-(((p + 1 : ℕ) : ℤ) + 1) - (t : ℤ)) : Rˣ) : R) :=
        val_zpow_mul_val_zpow v (by push_cast; ring)
      have e3 : p + 1 + (t + 1) = p + 1 + t + 1 := by omega
      have e4 : p + (t + 1) = p + 1 + t := by omega
      rw [e3, e4, h, pow_succ]
      linear_combination ((-1 : R) ^ t * qBinomial v (p + 1 + t) (t + 1)) * e1 +
        ((-1 : R) ^ t * qBinomial v (p + 1 + t) t) * e2

/-- Pascal's rule, solved for the coefficient with the smaller upper argument:
`[m - 1 choose t + 1] = v^(t+1) [m choose t + 1] - v^m [m - 1 choose t]`. -/
theorem qBinomialInt_pred_succ (m : ℤ) (t : ℕ) :
    qBinomialInt v (m - 1) (t + 1) =
      ((v ^ ((t : ℤ) + 1) : Rˣ) : R) * qBinomialInt v m (t + 1) -
        ((v ^ m : Rˣ) : R) * qBinomialInt v (m - 1) t := by
  have h := qBinomialInt_succ_succ v (m - 1) t
  rw [sub_add_cancel] at h
  have e1 : ((v ^ ((t : ℤ) + 1) : Rˣ) : R) * ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) = 1 :=
    val_zpow_mul_neg v _
  have e2 : ((v ^ ((t : ℤ) + 1) : Rˣ) : R) * ((v ^ (m - 1 - (t : ℤ)) : Rˣ) : R) =
      ((v ^ m : Rˣ) : R) := val_zpow_mul_val_zpow v (by ring)
  rw [h]
  linear_combination (-(qBinomialInt v (m - 1) (t + 1))) * e1 -
    (qBinomialInt v (m - 1) t) * e2

variable {v}

/-- The scalars of two weights `a` and `b` agree on `c` after a shift by `1` if they agree
on `c`. -/
theorem qBinomialInt_add_one_mul_eq {a b : ℤ} {c : R}
    (hK : ((v ^ a : Rˣ) : R) * c = ((v ^ b : Rˣ) : R) * c)
    (h : ∀ t, qBinomialInt v a t * c = qBinomialInt v b t * c) (t : ℕ) :
    qBinomialInt v (a + 1) t * c = qBinomialInt v (b + 1) t * c := by
  rcases t with _ | t
  · rw [qBinomialInt_zero_right, qBinomialInt_zero_right]
  · rw [qBinomialInt_succ_succ, qBinomialInt_succ_succ]
    have ea : ((v ^ (a - (t : ℤ)) : Rˣ) : R) =
        ((v ^ (-(t : ℤ)) : Rˣ) : R) * ((v ^ a : Rˣ) : R) :=
      (val_zpow_mul_val_zpow v (by ring)).symm
    have eb : ((v ^ (b - (t : ℤ)) : Rˣ) : R) =
        ((v ^ (-(t : ℤ)) : Rˣ) : R) * ((v ^ b : Rˣ) : R) :=
      (val_zpow_mul_val_zpow v (by ring)).symm
    rw [ea, eb]
    linear_combination ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) * h (t + 1) +
      ((v ^ (-(t : ℤ)) : Rˣ) : R) * qBinomialInt v a t * hK +
      ((v ^ (-(t : ℤ)) : Rˣ) : R) * ((v ^ b : Rˣ) : R) * h t

/-- The scalars of two weights `a` and `b` agree on `c` after a shift by `-1` if they agree
on `c`. -/
theorem qBinomialInt_sub_one_mul_eq {a b : ℤ} {c : R}
    (hK : ((v ^ a : Rˣ) : R) * c = ((v ^ b : Rˣ) : R) * c)
    (h : ∀ t, qBinomialInt v a t * c = qBinomialInt v b t * c) (t : ℕ) :
    qBinomialInt v (a - 1) t * c = qBinomialInt v (b - 1) t * c := by
  induction t with
  | zero => rw [qBinomialInt_zero_right, qBinomialInt_zero_right]
  | succ t ih =>
    rw [qBinomialInt_pred_succ, qBinomialInt_pred_succ]
    linear_combination ((v ^ ((t : ℤ) + 1) : Rˣ) : R) * h (t + 1) -
      qBinomialInt v (a - 1) t * hK - ((v ^ b : Rˣ) : R) * ih

/-- The agreement of the eigenvalues of `K` for two weights is preserved by shifts. -/
theorem zpow_add_mul_eq {a b : ℤ} {c : R}
    (hK : ((v ^ a : Rˣ) : R) * c = ((v ^ b : Rˣ) : R) * c) (s : ℤ) :
    ((v ^ (a + s) : Rˣ) : R) * c = ((v ^ (b + s) : Rˣ) : R) * c := by
  rw [← val_zpow_mul_val_zpow v (add_comm s a), ← val_zpow_mul_val_zpow v (add_comm s b),
    mul_assoc, mul_assoc, hK]

/-- The scalars of two weights `a` and `b` agree on `c` after every shift if they agree
on `c`. -/
theorem qBinomialInt_add_mul_eq {a b : ℤ} {c : R}
    (hK : ((v ^ a : Rˣ) : R) * c = ((v ^ b : Rˣ) : R) * c)
    (h : ∀ t, qBinomialInt v a t * c = qBinomialInt v b t * c) (s : ℤ) (t : ℕ) :
    qBinomialInt v (a + s) t * c = qBinomialInt v (b + s) t * c := by
  induction s using Int.induction_on generalizing t with
  | zero => rw [add_zero, add_zero]; exact h t
  | succ s ih =>
    rw [← add_assoc, ← add_assoc]
    exact qBinomialInt_add_one_mul_eq (zpow_add_mul_eq hK s) ih t
  | pred s ih =>
    rw [← add_sub_assoc, ← add_sub_assoc]
    exact qBinomialInt_sub_one_mul_eq (zpow_add_mul_eq hK (-(s : ℤ))) ih t

variable (v)

/-- Two different integer weights `a` and `b` are separated by the eigenvalues of `K` and of
the binomial elements: an element `c` with `v ^ a * c = v ^ b * c` and
`[a choose t] c = [b choose t] c` for all `t` is zero. -/
theorem eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq {a b : ℤ} (hab : a ≠ b) (c : R)
    (hK : ((v ^ a : Rˣ) : R) * c = ((v ^ b : Rˣ) : R) * c)
    (h : ∀ t, qBinomialInt v a t * c = qBinomialInt v b t * c) : c = 0 := by
  refine eq_zero_of_qBinomialInt_mul_eq_natCast v 0 (a + -b) (fun e => hab ?_) c fun t => ?_
  · rw [Nat.cast_zero] at e
    exact eq_neg_of_add_eq_zero_left e |>.trans (neg_neg b)
  · have := qBinomialInt_add_mul_eq hK h (-b) t
    rwa [add_neg_cancel] at this

end Separation

end QuantumGroup

namespace Tilting

open QuantumGroup

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

include hx in
/-- In rank one, a coordinate of a vector of weight `y` of the Weyl module of highest weight
`n` vanishes unless `y` is the weight `n - 2 j` of that coordinate. -/
theorem rankOneCoord_eq_zero_of_mem_weightSpace {y : I → ℤ} {w : WeylModule C B ζ x}
    (hw : w ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y) (j : Fin (n + 1))
    (hj : y default ≠ (n : ℤ) - 2 * ((j : ℕ) : ℤ)) :
    WeylModule.rankOneCoord C B ζ x n hx w j = 0 := by
  obtain ⟨hK, hb⟩ := hw default
  refine eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq (ζ ^ C.d default) (Ne.symm hj) _ ?_
    fun t => ?_
  · have h1 := congrArg (fun u => WeylModule.rankOneCoord C B ζ x n hx u j) hK
    simp only [← WeylModule.smul_eq_action, WeylModule.rankOneCoord_K_root_smul, map_smul,
      Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  · have h1 := congrArg (fun u => WeylModule.rankOneCoord C B ζ x n hx u j) (hb t)
    simp only [← WeylModule.smul_eq_action, WeylModule.rankOneCoord_kBinomial_smul, map_smul,
      Pi.smul_apply, smul_eq_mul, add_zero] at h1
    exact h1

include hx in
/-- In rank one, every weight of the Weyl module of highest weight `n` is one of
`n, n - 2, …, -n`, at every unit `ζ` of every commutative ring. -/
theorem exists_eq_of_weightSpace_weylModule_ne_bot {y : I → ℤ}
    (h : RestrictedUq.weightSpace (WeylModule.action C B ζ x) y ≠ ⊥) :
    ∃ j : Fin (n + 1), y default = (n : ℤ) - 2 * ((j : ℕ) : ℤ) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h
  refine hw0 ((WeylModule.rankOneCoord C B ζ x n hx).injective ?_)
  rw [map_zero]
  ext j
  exact rankOneCoord_eq_zero_of_mem_weightSpace C B ζ x n hx hw j (hcon j)

include hx in
/-- In rank one, each of `n, n - 2, …, -n` is a weight of the Weyl module of highest weight
`n`, over a nontrivial ring. -/
theorem weightSpace_weylModule_ne_bot [Nontrivial B] (j : Fin (n + 1)) :
    RestrictedUq.weightSpace (WeylModule.action C B ζ x)
      (fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ)) ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).2 ⟨_,
    rankOneCoord_symm_single_mem_weightSpace C B ζ x n hx j, fun h0 => ?_⟩
  have h := congrArg (fun u => WeylModule.rankOneCoord C B ζ x n hx u j) h0
  simp only [LinearEquiv.apply_symm_apply, Pi.single_eq_same, map_zero, Pi.zero_apply] at h
  exact one_ne_zero h

end RankOne

end Tilting
