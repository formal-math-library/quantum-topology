import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalNaturality
import Mathlib.Algebra.Polynomial.Roots

/-!
# Sums over the letters of the bundles of a row

A row of petals closed by forms of rank one sums the letters of every bundle against the powers of
one vector. As the vectors vary, these sums see exactly the sums over the letters with given
numbers of ones in each bundle.

## Main definitions

* `Canon.bundleForm`, `Canon.classSum`, `Canon.vecCap`: closings of one bundle;
* `Canon.bundleRow`: the closing of the first bundles of a row.
-/

noncomputable section

namespace Canon

open Finset Matrix StrandShift

variable {R : Type*} [CommRing R] [Algebra ℂ R] {g : ℕ}

/-- The closing of a bundle of `b` strands by a function of its letters. -/
def bundleForm (b : ℕ) (f : (Fin b → Fin 2) → R) : StrandOperator R :=
  leadingOperator (n := b) (m := 0) (Matrix.of fun a _ => f a)

omit [Algebra ℂ R] in
theorem bundleForm_apply (b : ℕ) (f : (Fin b → Fin 2) → R) (φ : (ℕ → Fin 2) → R)
    (s : ℕ → Fin 2) : bundleForm b f φ s = ∑ a, f a * φ (prependLetters a s) := by
  simp [bundleForm, leadingOperator_apply, trailingLetters_zero]

theorem isHom_bundleForm (b : ℕ) (f : (Fin b → Fin 2) → R) :
    (classicalStrands R).IsHom b 0 (bundleForm b f) :=
  isHom_leadingOperator _

/-- Two bundles side by side. -/
theorem bundleForm_mul_sh (n m : ℕ) (f : (Fin n → Fin 2) → R) (f' : (Fin m → Fin 2) → R) :
    bundleForm n f * (classicalStrands R).sh n (bundleForm m f') =
      bundleForm (n + m) fun a => f (a ∘ Fin.castAdd m) * f' (a ∘ Fin.natAdd n) := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [Module.End.mul_apply, classicalStrands_sh_apply, bundleForm_apply,
    leadingLetters_prependLetters, trailingLetters_prependLetters, mul_sum]
  rw [PlanarMatching.sum_append]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [prependLetters_append, show Fin.append a b ∘ Fin.castAdd m = a from funext fun i => by simp,
    show Fin.append a b ∘ Fin.natAdd n = b from funext fun i => by simp, mul_assoc]

/-- The closing that sums the letters of a bundle with `k` ones. -/
def classSum (b k : ℕ) : StrandOperator R :=
  bundleForm b fun a => if #{p | a p = 1} = k then 1 else 0

/-- The closing of a bundle by the powers of a vector. -/
def vecCap (v : Fin 2 → R) (b : ℕ) : StrandOperator R :=
  bundleForm b fun a => ∏ p, v (a p)

theorem vecCap_add (v : Fin 2 → R) (n m : ℕ) :
    vecCap v (n + m) = vecCap v n * (classicalStrands R).sh n (vecCap v m) := by
  rw [vecCap, vecCap, vecCap, bundleForm_mul_sh]
  simp [Fin.prod_univ_add]

omit [Algebra ℂ R] in
theorem vecCap_zero (v : Fin 2 → R) : vecCap v 0 = 1 := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp [vecCap, bundleForm_apply]

omit [Algebra ℂ R] in
/-- The powers of a vector, by the number of ones. -/
theorem vecCap_eq_sum (v : Fin 2 → R) (b : ℕ) :
    vecCap v b = ∑ k ∈ range (b + 1), (v 0 ^ (b - k) * v 1 ^ k) • classSum b k := by
  refine LinearMap.ext fun φ => funext fun s => ?_
  simp only [vecCap, classSum, bundleForm_apply, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have hle : #{p | a p = 1} ≤ b := (card_filter_le _ _).trans (by simp)
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_range]
  rw [if_pos (by omega)]
  congr 1
  rw [← prod_filter_mul_prod_filter_not univ fun p => a p = 1,
    prod_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], prod_const,
    prod_congr rfl fun p hp => by
      rw [show a p = 0 by have := (mem_filter.1 hp).2; omega], prod_const, filter_not,
    card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin, mul_comm]

theorem formCap_vecMulVec (l r : Fin 2 → R) : formCap (vecMulVec l r) =
    vecCap l 1 * (classicalStrands R).sh 1 (vecCap r 1) := by
  rw [vecCap, vecCap, bundleForm_mul_sh]
  refine congrArg (bundleForm 2) (funext fun a => ?_)
  simp [vecMulVec]

/-- Nested arcs of rank one close the two sides by powers of the two vectors. -/
theorem twistedArcs_formCap_vecMulVec (l r : Fin 2 → R) : ∀ x : ℕ,
    (classicalStrands R).twistedArcs (formCap (vecMulVec l r)) x =
      vecCap l x * (classicalStrands R).sh x (vecCap r x)
  | 0 => by simp [vecCap_zero]
  | x + 1 => by
    set S := classicalStrands R
    have hcomm : ∀ (v : Fin 2 → R) (n : ℕ) (f : StrandOperator R),
        f * vecCap v n = vecCap v n * S.sh n f := fun v n f => (isHom_bundleForm n _ f).symm
    rw [twistedArcs_succ', twistedArcs_formCap_vecMulVec l r x, formCap_vecMulVec,
      show S.shift (vecCap l x * S.sh x (vecCap r x)) =
        S.sh 1 (vecCap l x) * S.sh 1 (S.sh x (vecCap r x)) from map_mul S.shift _ _, mul_assoc,
      ← mul_assoc (S.sh 1 (vecCap r 1)), ← map_mul, hcomm l x, map_mul, mul_assoc,
      ← map_mul (S.sh 1), ← map_mul (S.sh x), hcomm r x, ← vecCap_add, ← mul_assoc, ← vecCap_add,
          S.sh_sh (add_comm 1 x),
      add_comm 1 x]

/-- The number of strands of a bundle. -/
def bundleSize (a : Fin g → ℕ) (t : ℕ) : ℕ := if h : t / 2 < g then a ⟨t / 2, h⟩ else 0

theorem bundleEnd_succ (a : Fin g → ℕ) (t : ℕ) :
    bundleEnd a (t + 1) = bundleEnd a t + bundleSize a t :=
  sum_range_succ _ t

/-- Two bundles to a petal. -/
theorem bundleEnd_two_mul (a : Fin g → ℕ) : ∀ {n : ℕ}, n ≤ g →
    bundleEnd a (2 * n) = rowOffset a n
  | 0, _ => by simp [bundleEnd]
  | n + 1, h => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, bundleEnd_succ, bundleEnd_succ,
      bundleEnd_two_mul a (by omega), rowOffset_succ a h, bundleSize, bundleSize,
      dif_pos (by omega), dif_pos (by omega)]
    simp only [show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]
    omega

/-- The closing of the first bundles of a row. -/
def bundleRow (a : Fin g → ℕ) (f : ℕ → ℕ → StrandOperator R) : ℕ → StrandOperator R
  | 0 => 1
  | n + 1 => bundleRow a f n * (classicalStrands R).sh (bundleEnd a n) (f n (bundleSize a n))

/-- A row closed by forms of rank one closes every bundle by a vector. -/
theorem petalClosure_formCap_vecMulVec (a : Fin g → ℕ) (l r : Fin g → Fin 2 → R) (v : ℕ → Fin 2 → R)
    (hl : ∀ i : Fin g, v (2 * (i : ℕ)) = l i) (hr : ∀ i : Fin g, v (2 * (i : ℕ) + 1) = r i) :
    ∀ {n : ℕ}, n ≤ g →
      (classicalStrands R).petalClosure (fun i => formCap (vecMulVec (l i) (r i))) a n =
        bundleRow a (fun t => vecCap (v t)) (2 * n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [petalClosure_succ _ _ a h, petalClosure_formCap_vecMulVec a l r v hl hr (by omega),
      twistedArcs_formCap_vecMulVec, map_mul, (classicalStrands R).sh_sh rfl,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, bundleRow, bundleRow, bundleEnd_succ,
      bundleEnd_two_mul a (by omega), bundleSize, bundleSize, dif_pos (by omega),
      dif_pos (by omega), hl ⟨n, h⟩, hr ⟨n, h⟩, mul_assoc]
    simp only [show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]

/-- The letters of the first `n` bundles have the numbers `k` of ones. -/
def InClass (a : Fin g → ℕ) (k : ℕ → ℕ) (n : ℕ) (s : ℕ → Fin 2) : Prop :=
  ∀ t < n, #{p : Fin (bundleSize a t) | s (bundleEnd a t + p) = 1} = k t

/-- The sums of a class see only the values on the class. -/
theorem bundleRow_classSum_eq_zero (a : Fin g → ℕ) (k : ℕ → ℕ) : ∀ (n : ℕ)
    (φ : (ℕ → Fin 2) → R) (r : ℕ → Fin 2), (∀ s, InClass a k n s → φ s = 0) →
    bundleRow a (fun t b => classSum b (k t)) n φ r = 0
  | 0, φ, r, h => h r fun t ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, φ, r, h => by
    rw [bundleRow, Module.End.mul_apply]
    refine bundleRow_classSum_eq_zero a k n _ r fun s hs => ?_
    rw [classicalStrands_sh_apply, classSum, bundleForm_apply]
    refine sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · rw [h _ fun t ht => ?_, mul_zero]
      have hlt : ∀ (u : Fin (bundleSize a t)),
          prependLetters (leadingLetters (bundleEnd a n) s) (prependLetters x
            (trailingLetters (bundleEnd a n) s)) (bundleEnd a t + u) =
          if h : t = n then x ⟨u, h ▸ u.isLt⟩ else s (bundleEnd a t + u) := fun u => by
        split_ifs with e
        · subst e
          simp [prependLetters]
        · have hle : bundleEnd a (t + 1) ≤ bundleEnd a n :=
            sum_le_sum_of_subset (range_mono (by omega))
          rw [bundleEnd_succ] at hle
          have := u.isLt
          simp [prependLetters, leadingLetters, show bundleEnd a t + u < bundleEnd a n by omega]
      simp only [hlt]
      split_ifs with e
      · subst e
        exact hx
      · exact hs t (by omega)
    · rw [zero_mul]

/-- If the sums against all vectors of a family vanish, so do the sums over every class, when the
powers of the family in each bundle are independent. -/
theorem bundleRow_classSum_eq_zero_of_vecCap (a : Fin g → ℕ) {ι : Type*}
    (v : ℕ → ι → Fin 2 → ℂ)
    (hsep : ∀ t (e : ℕ → ℂ), (∀ τ, ∑ k ∈ range (bundleSize a t + 1),
        v t τ 0 ^ (bundleSize a t - k) * v t τ 1 ^ k * e k = 0) →
      ∀ k ≤ bundleSize a t, e k = 0) (k : ℕ → ℕ) (hk : ∀ t, k t ≤ bundleSize a t) :
    ∀ (n : ℕ) (φ : (ℕ → Fin 2) → ℂ) (r : ℕ → Fin 2),
      (∀ τ : ℕ → ι, bundleRow a (fun t => vecCap (v t (τ t))) n φ r = 0) →
        bundleRow a (fun t b => classSum b (k t)) n φ r = 0
  | 0, φ, r, h => by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨τ⟩⟩
    · exact absurd (hsep 0 (fun _ => 1) (fun τ => isEmptyElim τ) 0 (Nat.zero_le _)) one_ne_zero
    · exact h fun _ => τ
  | n + 1, φ, r, h => by
    rw [bundleRow, Module.End.mul_apply]
    refine hsep n (fun i => bundleRow a (fun t b => classSum b (k t)) n
      ((classicalStrands ℂ).sh (bundleEnd a n) (classSum (bundleSize a n) i) φ) r)
      (fun τ => ?_) (k n) (hk n)
    have hτ := bundleRow_classSum_eq_zero_of_vecCap a v hsep k hk n
      ((classicalStrands ℂ).sh (bundleEnd a n) (vecCap (v n τ) (bundleSize a n)) φ) r fun τ' => by
      have hcongr : ∀ m ≤ n, bundleRow a (fun t => vecCap (v t (Function.update τ' n τ t))) m =
          bundleRow a (fun t => vecCap (v t (τ' t))) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih => rw [bundleRow, bundleRow, ih (by omega), Function.update_of_ne (by omega)]
      have := h (Function.update τ' n τ)
      rwa [bundleRow, hcongr n le_rfl, Function.update_self, Module.End.mul_apply] at this
    rw [← hτ, vecCap_eq_sum]
    simp [map_sum, LinearMap.sum_apply, Finset.sum_apply]

end Canon

end
