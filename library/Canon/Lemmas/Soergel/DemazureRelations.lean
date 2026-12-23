import Canon.Lemmas.Soergel.Demazure

/-!
# Relations between Demazure operators

The Demazure (divided difference) operators `Soergel.demazure i j` of
`Canon.Lemmas.Soergel.Demazure` satisfy the nilCoxeter relations: each of them squares to zero,
two of them in disjoint pairs of variables commute, and those of the pairs `(a, b)`, `(b, c)` of
three distinct variables satisfy the braid relation.
-/

namespace Soergel

open MvPolynomial

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]

/-- A Demazure operator squares to zero: `∂ (∂ f) = 0`. -/
theorem demazure_demazure {i j : σ} (hij : i ≠ j) (f : MvPolynomial σ k) :
    demazure i j (demazure i j f) = 0 :=
  demazure_of_invariant hij (rename_swap_demazure hij f)

/-- Exchanging two variables commutes with the divided difference in two other variables. -/
theorem rename_swap_demazure_of_disjoint {a b c d : σ} (hcd : c ≠ d) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (f : MvPolynomial σ k) :
    demazure c d (rename (Equiv.swap a b) f) = rename (Equiv.swap a b) (demazure c d f) := by
  apply demazure_eq_of_mul_eq hcd
  have h := congrArg (rename (Equiv.swap a b)) (demazure_spec c d f)
  rw [map_mul, map_sub, map_sub, rename_X, rename_X,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
    Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm] at h
  rw [h, rename_rename, rename_rename]
  congr 2
  have : (Equiv.swap c d : σ → σ) ∘ (Equiv.swap a b) =
      (Equiv.swap a b : σ → σ) ∘ (Equiv.swap c d) := by
    funext x
    simp only [Function.comp_apply]
    by_cases hxa : x = a
    · subst hxa
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbc hbd,
        Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
    by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac had,
        Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
    by_cases hxc : x = c
    · subst hxc
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
    by_cases hxd : x = d
    · subst hxd
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    rw [Equiv.swap_apply_of_ne_of_ne hxc hxd, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  rw [this]

/-- Divided differences in two disjoint pairs of variables commute. -/
theorem demazure_comm_of_disjoint {a b c d : σ} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (f : MvPolynomial σ k) :
    demazure a b (demazure c d f) = demazure c d (demazure a b f) := by
  apply demazure_eq_of_mul_eq hab
  have hinv : rename (Equiv.swap c d) (X a - X b : MvPolynomial σ k) = X a - X b := by
    rw [map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hac had,
      Equiv.swap_apply_of_ne_of_ne hbc hbd]
  rw [← demazure_invariant_mul hcd hinv, demazure_spec, map_sub,
    rename_swap_demazure_of_disjoint hcd hac had hbc hbd]

/-- The braid relation for the divided differences in the pairs `(a, b)` and `(b, c)` of three
distinct variables. -/
theorem demazure_braid {a b c : σ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : MvPolynomial σ k) :
    demazure a b (demazure b c (demazure a b f)) =
      demazure b c (demazure a b (demazure b c f)) := by
  set s1 := rename (R := k) (Equiv.swap a b) with hs1
  set s2 := rename (R := k) (Equiv.swap b c) with hs2
  -- left side
  set A := demazure a b f with hA
  set B := demazure b c A with hB
  set C := demazure a b B with hC
  have h1 : (X a - X b) * A = f - s1 f := demazure_spec a b f
  have h2 : (X b - X c) * B = A - s2 A := demazure_spec b c A
  have h3 : (X a - X b) * C = B - s1 B := demazure_spec a b B
  have hA1 : s1 A = A := rename_swap_demazure hab f
  have sX1a : s1 (X a) = X b := by rw [hs1, rename_X, Equiv.swap_apply_left]
  have sX1b : s1 (X b) = X a := by rw [hs1, rename_X, Equiv.swap_apply_right]
  have sX1c : s1 (X c) = X c := by
    rw [hs1, rename_X, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have sX2a : s2 (X a) = X a := by rw [hs2, rename_X, Equiv.swap_apply_of_ne_of_ne hab hac]
  have sX2b : s2 (X b) = X c := by rw [hs2, rename_X, Equiv.swap_apply_left]
  have sX2c : s2 (X c) = X b := by rw [hs2, rename_X, Equiv.swap_apply_right]
  have h4 : (X a - X c) * s1 B = A - s1 (s2 A) := by
    have := congrArg s1 h2
    rwa [map_mul, map_sub, map_sub, sX1b, sX1c, hA1] at this
  have h5 : (X a - X c) * s2 A = s2 f - s2 (s1 f) := by
    have := congrArg s2 h1
    rwa [map_mul, map_sub, map_sub, sX2a, sX2b] at this
  have h6 : (X b - X c) * s1 (s2 A) = s1 (s2 f) - s1 (s2 (s1 f)) := by
    have := congrArg s1 h5
    rwa [map_mul, map_sub, map_sub, sX1a, sX1c] at this
  -- right side
  set A' := demazure b c f with hA'
  set B' := demazure a b A' with hB'
  set C' := demazure b c B' with hC'
  have k1 : (X b - X c) * A' = f - s2 f := demazure_spec b c f
  have k2 : (X a - X b) * B' = A' - s1 A' := demazure_spec a b A'
  have k3 : (X b - X c) * C' = B' - s2 B' := demazure_spec b c B'
  have hA2 : s2 A' = A' := rename_swap_demazure hbc f
  have k4 : (X a - X c) * s2 B' = A' - s2 (s1 A') := by
    have := congrArg s2 k2
    rwa [map_mul, map_sub, map_sub, sX2a, sX2b, hA2] at this
  have k5 : (X a - X c) * s1 A' = s1 f - s1 (s2 f) := by
    have := congrArg s1 k1
    rwa [map_mul, map_sub, map_sub, sX1b, sX1c] at this
  have k6 : (X a - X b) * s2 (s1 A') = s2 (s1 f) - s2 (s1 (s2 f)) := by
    have := congrArg s2 k5
    rwa [map_mul, map_sub, map_sub, sX2a, sX2c] at this
  have hbraid : s1 (s2 (s1 f)) = s2 (s1 (s2 f)) := by
    have e : Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
        Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
      rw [Equiv.swap_comm a b, Equiv.swap_comm b c, Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm,
        Equiv.swap_comm c b, Equiv.swap_comm b a, Equiv.swap_mul_swap_mul_swap hab hac,
        Equiv.swap_comm]
    have e' : ((Equiv.swap a b : σ → σ) ∘ (Equiv.swap b c)) ∘ (Equiv.swap a b) =
        ((Equiv.swap b c : σ → σ) ∘ (Equiv.swap a b)) ∘ (Equiv.swap b c) :=
      funext fun x => congrArg (fun p : Equiv.Perm σ => p x) e
    rw [hs1, hs2, rename_rename, rename_rename, rename_rename, rename_rename, e']
  have hreg : IsRegular ((X a - X b) * ((X a - X c) * (X b - X c)) : MvPolynomial σ k) :=
    (isRegular_X_sub_X hab).mul ((isRegular_X_sub_X hac).mul (isRegular_X_sub_X hbc))
  apply hreg.left
  show (X a - X b) * ((X a - X c) * (X b - X c)) * C =
    (X a - X b) * ((X a - X c) * (X b - X c)) * C'
  linear_combination (X a - X c) * (X b - X c) * h3 + (X a - X c) * h2 - (X b - X c) * h4 + h1
    - h5 + h6 - (X a - X b) * (X a - X c) * k3 - (X a - X c) * k2 + (X a - X b) * k4 - k1 + k5
    - k6 - hbraid

end Soergel
