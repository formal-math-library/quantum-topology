/-
Permutations of the entries of formal functionals and of products of functionals of one entry.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Mathlib.GroupTheory.Perm.Fin

/-!
# Permutations of the entries

A functional with the Koszul rule for exchanging neighbours takes on permuted entries its value
times the sign of the exchanged pairs.  A product of functionals of one entry is the sum over
permutations of the products of their values with the same sign.

## Main definitions

* `QuantisationTheory.BVBFV.permutationExponent`: the exponent of the sign of the exchanged pairs.
* `QuantisationTheory.BVBFV.insertionPerm`: a permutation from the place of zero and the rest.
* `QuantisationTheory.BVBFV.singlesProduct`: the product of functionals.

## Main results

* `QuantisationTheory.BVBFV.apply_ofFn_eq_permutation`
* `QuantisationTheory.BVBFV.singlesProduct_ofFn`
* `QuantisationTheory.BVBFV.sum_lt_comp_perm`

This file contains lemmas and auxiliary definitions only.
-/

open _root_.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {k : ℕ}

/-- The exponent of the sign of permuting entries of degrees `u` by `π`: the sum over the pairs
whose order it exchanges of the products of their degrees. -/
def permutationExponent (π : Equiv.Perm (Fin k)) (u : Fin k → ℤ) : ℤ :=
  ∑ a, ∑ a', if a < a' ∧ π a' < π a then u a * u a' else 0

/-- The permutation that puts `j` first and permutes the others by `π`. -/
def insertionPerm (j : Fin (k + 1)) (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquiv' j).trans (π.optionCongr.trans (finSuccEquiv k).symm)

/-- It puts `j` first. -/
theorem insertionPerm_self (j : Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    insertionPerm j π j = 0 := by
  simp [insertionPerm]

/-- On the others it is the given permutation. -/
theorem insertionPerm_succAbove (j : Fin (k + 1)) (π : Equiv.Perm (Fin k)) (i : Fin k) :
    insertionPerm j π (j.succAbove i) = (π i).succ := by
  simp [insertionPerm]

/-- Every permutation arises once. -/
theorem bijective_insertionPerm :
    Function.Bijective fun x : Fin (k + 1) × Equiv.Perm (Fin k) => insertionPerm x.1 x.2 := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨j, π⟩ ⟨j', π'⟩ h
    simp only at h
    obtain rfl : j = j' := by
      have h' := insertionPerm_self j π
      rw [h] at h'
      exact (insertionPerm j' π').injective (h'.trans (insertionPerm_self j' π').symm)
    refine Prod.ext rfl (Equiv.ext fun i => Fin.succ_injective _ ?_)
    rw [← insertionPerm_succAbove j π, ← insertionPerm_succAbove j π', h]
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- Sums over permutations, divided by the place of zero. -/
theorem sum_perm_eq {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin (k + 1)) → M) :
    ∑ π, f π = ∑ j, ∑ π' : Equiv.Perm (Fin k), f (insertionPerm j π') := by
  rw [← Fintype.sum_prod_type']
  exact (bijective_insertionPerm.sum_comp f).symm

/-- The exponent of a permutation that puts `j` first. -/
theorem permutationExponent_insertionPerm (j : Fin (k + 1)) (π : Equiv.Perm (Fin k))
    (u : Fin (k + 1) → ℤ) :
    permutationExponent (insertionPerm j π) u =
      u j * (∑ a, if a < j then u a else 0) + permutationExponent π (u ∘ j.succAbove) := by
  simp only [permutationExponent, Fin.sum_univ_succAbove _ j, insertionPerm_self,
    insertionPerm_succAbove, lt_irrefl, and_false, if_false, zero_add, Fin.succ_pos,
    and_true, Fin.not_lt_zero, Finset.sum_add_distrib, Finset.sum_const_zero,
    (Fin.strictMono_succAbove j).lt_iff_lt, Fin.succ_lt_succ_iff, Function.comp_apply,
    Finset.mul_sum, mul_ite, mul_zero]
  exact congrArg (· + _) (Finset.sum_congr rfl fun a _ => by rw [mul_comm])

/-- **A sum of a symmetric function over ordered pairs** is the same after a permutation. -/
theorem sum_lt_comp_perm (h : Fin k → Fin k → ℤ) (hs : ∀ a b, h a b = h b a)
    (π : Equiv.Perm (Fin k)) :
    ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), h (π a) (π a') =
      ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), h a a' := by
  have key : ∀ g : Fin k → Fin k → ℤ, (∀ a b, g a b = g b a) → ∑ a, ∑ a', g a a' =
      ∑ a, g a a + 2 * ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), g a a' := fun g hg => by
    have hswap : ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a' < a), g a a' =
        ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), g a a' := by
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun a' => Finset.univ.filter (fun a => a' < a))
        fun a a' => by simp]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => hg a' a
    have hsplit : ∀ a, ∑ a', g a a' = g a a +
        (∑ a' ∈ Finset.univ.filter (fun a' => a < a'), g a a' +
          ∑ a' ∈ Finset.univ.filter (fun a' => a' < a), g a a') := fun a => by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
        ← Fintype.sum_ite_eq a fun a' => g a a', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rcases lt_trichotomy a a' with hlt | heq | hlt
      · simp [hlt, hlt.ne, hlt.not_gt]
      · simp [heq]
      · simp [hlt, hlt.ne', hlt.not_gt]
    rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hswap]
    ring
  have h1 := key h hs
  have h2 := key (fun a b => h (π a) (π b)) fun a b => hs _ _
  rw [Equiv.sum_comp π (fun a => h a a),
    Finset.sum_congr rfl (fun a _ => Equiv.sum_comp π fun b => h (π a) b),
    Equiv.sum_comp π fun a => ∑ b, h a b] at h2
  omega

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R]

/-- The sign of a sum of exponents. -/
theorem cast_negOnePow_add (a b : ℤ) :
    ((((a + b).negOnePow : ℤˣ) : ℤ) : R) =
      (((a.negOnePow : ℤˣ) : ℤ) : R) * (((b.negOnePow : ℤˣ) : ℤ) : R) := by
  rw [Int.negOnePow_add, Units.val_mul, Int.cast_mul]

/-- **Moving one entry to the front** of a functional with the Koszul rule. -/
theorem apply_ofFn_eq_moveFront :
    ∀ {k : ℕ} (F : List W.Point → R), (∀ (pre post : List W.Point) (x y : W.Point),
        F (pre ++ x :: y :: post) =
          koszulSign R (W.degree x.1) (W.degree y.1) * F (pre ++ y :: x :: post)) →
      ∀ (v : Fin (k + 1) → W.Point) (j : Fin (k + 1)),
        F (List.ofFn v) = (((W.degree (v j).1 *
            ∑ a, if a < j then W.degree (v a).1 else 0).negOnePow : ℤˣ) : ℤ) *
          F (v j :: List.ofFn fun i => v (j.succAbove i))
  | 0, F, _, v, j => by
    cases j using Fin.cases with
    | zero => simp
    | succ i => exact i.elim0
  | k + 1, F, hF, v, j => by
    cases j using Fin.cases with
    | zero => simp
    | succ i =>
      have h := apply_ofFn_eq_moveFront (fun l => F (v 0 :: l))
        (fun pre post x y => hF (v 0 :: pre) post x y) (fun a => v a.succ) i
      rw [List.ofFn_succ, h, List.ofFn_succ (f := fun a => v (i.succ.succAbove a))]
      have he := hF [] (List.ofFn fun a => v (i.succAbove a).succ) (v 0) (v i.succ)
      simp only [List.nil_append] at he
      rw [he, ← mul_assoc, koszulSign, ← cast_negOnePow_add]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.sum_univ_succ,
        Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]
      congr 3
      ring_nf

/-- **A functional with the Koszul rule on permuted entries.** -/
theorem apply_ofFn_eq_permutation :
    ∀ {k : ℕ} (F : List W.Point → R), (∀ (pre post : List W.Point) (x y : W.Point),
        F (pre ++ x :: y :: post) =
          koszulSign R (W.degree x.1) (W.degree y.1) * F (pre ++ y :: x :: post)) →
      ∀ (v : Fin k → W.Point) (π : Equiv.Perm (Fin k)),
        F (List.ofFn v) =
          (((permutationExponent π fun a => W.degree (v a).1).negOnePow : ℤˣ) : ℤ) *
            F (List.ofFn fun a => v (π.symm a))
  | 0, F, _, v, π => by simp [permutationExponent]
  | k + 1, F, hF, v, π => by
    obtain ⟨⟨j, π'⟩, rfl⟩ := bijective_insertionPerm.2 π
    simp only [permutationExponent_insertionPerm]
    rw [apply_ofFn_eq_moveFront F hF v j, cast_negOnePow_add, mul_assoc,
      apply_ofFn_eq_permutation (fun l => F (v j :: l))
        (fun pre post x y => hF (v j :: pre) post x y) (fun i => v (j.succAbove i)) π']
    refine congrArg _ (congrArg _ (congrArg F ?_))
    rw [List.ofFn_succ (f := fun a => v ((insertionPerm j π').symm a))]
    refine congrArg₂ List.cons ?_ (congrArg List.ofFn (funext fun i => ?_))
    · rw [(insertionPerm j π').symm_apply_eq.2 (insertionPerm_self j π').symm]
    · rw [(insertionPerm j π').symm_apply_eq.2 (show i.succ = insertionPerm j π' (j.succAbove (π'.symm i)) by
        rw [insertionPerm_succAbove, Equiv.apply_symm_apply])]

/-- **A functional of one entry times another functional.** -/
theorem mul_single_ofFn :
    ∀ {k : ℕ} (g G : List W.Point → R), (∀ l, l.length ≠ 1 → g l = 0) →
      ∀ v : Fin (k + 1) → W.Point, mul g G (List.ofFn v) =
        ∑ j, (((W.degree (v j).1 *
            ∑ a, if a < j then W.degree (v a).1 else 0).negOnePow : ℤˣ) : ℤ) *
          (g [v j] * G (List.ofFn fun i => v (j.succAbove i))) := by
  intro k
  induction k with
  | zero =>
    intro g G hg v
    rw [List.ofFn_succ, List.ofFn_zero, mul_cons, mul_nil, mul_nil]
    simp [insertion, twist, hg [] (by simp)]
  | succ k ih =>
    intro g G hg v
    have h1 : ∀ l, mul (insertion (v 0) g) G l = g [v 0] * G l := fun l => by
      have he : insertion (v 0) g = g [v 0] • (one : List W.Point → R) := by
        funext m
        rcases m with _ | ⟨y, m⟩
        · simp [insertion, one]
        · simp [insertion, one, hg (v 0 :: y :: m) (by simp)]
      rw [he, _root_.BVBFV.smul_mul', one_mul', Pi.smul_apply, smul_eq_mul]
    rw [List.ofFn_succ, mul_cons, h1,
      ih (twist (W.degree (v 0).1) g) (insertion (v 0) G)
        (fun l hl => by simp [twist, hg l hl]) fun a => v a.succ,
      Fin.sum_univ_succ (f := fun j : Fin (k + 1 + 1) => _ * (g [v j] * _))]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · simp
    · rw [List.ofFn_succ (f := fun a => v (i.succ.succAbove a))]
      simp only [twist, insertion, koszulSign, GradedSpace.listDegree, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fin.succ_succAbove_zero,
        Fin.succ_succAbove_succ, Fin.sum_univ_succ (f := fun a => if a < i.succ then _ else _),
        Fin.succ_pos, if_true, Fin.succ_lt_succ_iff, mul_add, cast_negOnePow_add,
        mul_comm (W.degree (v 0).1)]
      ring

/-- The product of `k` functionals. -/
def singlesProduct {k : ℕ} (g : Fin k → List W.Point → R) : List W.Point → R :=
  (List.ofFn g).foldr mul one

/-- **A product of functionals of one entry on a list**: the sum over the assignments of the
entries to the factors. -/
theorem singlesProduct_ofFn :
    ∀ {k : ℕ} (g : Fin k → List W.Point → R), (∀ a l, l.length ≠ 1 → g a l = 0) →
      ∀ v : Fin k → W.Point, singlesProduct g (List.ofFn v) = ∑ π : Equiv.Perm (Fin k),
        (((permutationExponent π fun a => W.degree (v a).1).negOnePow : ℤˣ) : ℤ) *
          ∏ a, g (π a) [v a]
  | 0, g, _, v => by simp [singlesProduct, one, permutationExponent]
  | k + 1, g, hg, v => by
    have hprod : singlesProduct g = mul (g 0) (singlesProduct fun a => g a.succ) := by
      rw [singlesProduct, List.ofFn_succ, List.foldr_cons]
      rfl
    rw [hprod, mul_single_ofFn _ _ (hg 0)]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (sum_perm_eq _).symm
    rw [singlesProduct_ofFn (fun a => g a.succ) (fun a => hg _)]
    rw [Finset.mul_sum (a := g 0 [v j]), Finset.mul_sum (s := Finset.univ (α := Equiv.Perm (Fin k)))]
    refine Finset.sum_congr rfl fun π' _ => ?_
    rw [permutationExponent_insertionPerm, cast_negOnePow_add (R := R), Fin.prod_univ_succAbove (x := j)]
    simp only [insertionPerm_self, insertionPerm_succAbove, Function.comp_def]
    ring

end QuantisationTheory.BVBFV

end
