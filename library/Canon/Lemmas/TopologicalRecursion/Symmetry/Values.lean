/-
Derivatives at time zero and the Leibniz rule.
-/
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.Lemmas.TopologicalRecursion.Symmetry.Poincare
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Fintype.Powerset

/-!
# Derivatives at time zero

The derivatives at time zero of a polynomial in the times are symmetric numbers with a genus, the
power of `ħ`.

## Main definition

* `TopologicalRecursion.Symmetry.value`: the derivative in the times of a multiset, at time zero.

## Main result

* `TopologicalRecursion.Symmetry.value_mul`: the Leibniz rule.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open MvPolynomial

variable {I : Type*}

instance : LeftCommutative fun (i : I) (L : Potential I →ₗ[ℂ] ℂ) =>
    L ∘ₗ (pderiv (some i)).toLinearMap :=
  ⟨fun i j L => LinearMap.ext fun f => congrArg L (pderiv_pderiv_swap (some j) (some i) f)⟩

/-- The coefficient of `ħ ^ h` at time zero of the derivative in the times of a multiset. -/
def value (h : ℕ) (m : Multiset I) : Potential I →ₗ[ℂ] ℂ :=
  m.foldr (fun i L => L ∘ₗ (pderiv (some i)).toLinearMap) (lcoeff ℂ (Finsupp.single none h))

theorem value_zero (h : ℕ) (f : Potential I) :
    value h 0 f = coeff (Finsupp.single none h) f :=
  congrArg (fun L : Potential I →ₗ[ℂ] ℂ => L f) (Multiset.foldr_zero _ _)

theorem value_cons (h : ℕ) (i : I) (m : Multiset I) (f : Potential I) :
    value h (i ::ₘ m) f = value h m (pderiv (some i) f) :=
  congrArg (fun L : Potential I →ₗ[ℂ] ℂ => L f) (Multiset.foldr_cons _ _ _ _)

theorem value_eq_zero {r h : ℕ} {m : Multiset I} {f : Potential I} (hf : f ∈ above r)
    (hr : 2 * h + Multiset.card m < r) : value h m f = 0 := by
  induction m using Multiset.induction generalizing r f with
  | empty =>
    rw [value_zero]
    exact hf _ (by rw [order_single]; simpa [mul_comm] using hr)
  | cons i m ih =>
    rw [Multiset.card_cons] at hr
    rw [value_cons]
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    exact ih (pderiv_mem_above hf i) (by omega)

theorem value_one [DecidableEq I] (h : ℕ) (m : Multiset I) :
    value h m 1 = if h = 0 ∧ m = 0 then 1 else 0 := by
  induction m using Multiset.induction with
  | empty => simp [value_zero, coeff_one, eq_comm (a := (0 : Option I →₀ ℕ))]
  | cons i m ih => simp [value_cons]

theorem value_X_none_mul (h : ℕ) (m : Multiset I) (f : Potential I) :
    value h m (X none * f) = if h = 0 then 0 else value (h - 1) m f := by
  classical
  induction m using Multiset.induction generalizing f with
  | empty =>
    rw [value_zero, coeff_X_mul', value_zero]
    obtain - | h := h
    · simp
    · rw [if_pos (by simp), if_neg h.succ_ne_zero, Nat.add_sub_cancel, Finsupp.single_add,
        add_tsub_cancel_right]
  | cons i m ih =>
    have h1 : pderiv (some i) (X none : Potential I) = 0 := pderiv_X_of_ne (by simp)
    rw [value_cons, Derivation.leibniz, h1, smul_zero, add_zero, smul_eq_mul, ih, value_cons]

theorem value_X_some [DecidableEq I] (h : ℕ) (m : Multiset I) (i : I) :
    value h m (X (some i)) = if h = 0 ∧ m = {i} then 1 else 0 := by
  induction m using Multiset.induction with
  | empty =>
    simp [value_zero, coeff_X, Finsupp.single_eq_single_iff, eq_comm (a := (0 : Multiset I))]
  | cons j m ih =>
    rw [value_cons, pderiv_X, Pi.single_apply]
    by_cases h1 : i = j
    · subst h1
      rw [if_pos rfl, value_one]
      simp [← Multiset.cons_zero]
    · rw [if_neg (by simpa using h1), map_zero, if_neg]
      rintro ⟨-, h2⟩
      exact h1 (Multiset.mem_singleton.1 (h2 ▸ Multiset.mem_cons_self j m)).symm

/-- The Leibniz rule. -/
theorem value_mul {n : ℕ} (t : Fin n → I) (h : ℕ) (J : Finset (Fin n)) (f g : Potential I) :
    value h (J.val.map t) (f * g) = ∑ p ∈ Finset.antidiagonal h, ∑ K ∈ J.powerset,
      value p.1 (K.val.map t) f * value p.2 ((J \ K).val.map t) g := by
  classical
  induction J using Finset.induction_on generalizing f g with
  | empty =>
    rw [Finset.empty_val, Multiset.map_zero, value_zero, coeff_mul, Finsupp.antidiagonal_single,
      Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self, Finset.empty_val,
      Multiset.map_zero, value_zero, value_zero]
    rfl
  | insert i J hi ih =>
    have h1 : ∀ K : Finset (Fin n), i ∉ K → (insert i K).val.map t = t i ::ₘ K.val.map t :=
      fun K hK => by rw [Finset.insert_val_of_notMem hK, Multiset.map_cons]
    rw [h1 J hi, value_cons, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, ih, mul_comm g,
      ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_powerset_insert hi]
    have h2 : ∀ K ∈ J.powerset, i ∉ K := fun K hK h => hi (Finset.mem_powerset.1 hK h)
    congr 1 <;> refine Finset.sum_congr rfl fun K hK => ?_
    · rw [Finset.insert_sdiff_of_notMem _ (h2 K hK), h1 _ (by simp [hi]), value_cons]
    · rw [h1 K (h2 K hK), value_cons, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi]

end TopologicalRecursion.Symmetry
