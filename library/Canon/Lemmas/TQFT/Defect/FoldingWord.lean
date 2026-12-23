/-
Cyclic words read off periodic families.
-/
import Canon.AlgebraicTopology.TQFT.Defect.Incidence
import Canon.Lemmas.TQFT.Defect.Book
import Mathlib.Data.List.Rotate

/-!
# The cyclic word of a periodic family

* `loopWord_eq`: two books whose pages correspond by an affine bijection of `ℤ/p`, preserving the
  labelled signs, read the same word.
-/

open Set

noncomputable section

universe u

namespace OrientedStratified.Stratification

variable {A : Type u} {p : ℕ}

theorem isRotated_ofFn_add {f : ℤ → A} (hp : 0 < p)
    (hf : ∀ m m', (p : ℤ) ∣ m' - m → f m' = f m) (a : ℤ) :
    List.IsRotated (List.ofFn fun i : Fin p => f i) (List.ofFn fun i : Fin p => f (a + i)) := by
  refine ⟨(a % p).toNat, List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
  simp only [List.getElem_rotate, List.getElem_ofFn, List.length_ofFn]
  refine hf _ _ ?_
  have h3 : ((a % p).toNat : ℤ) = a % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  push_cast [h3]
  refine Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 ?_)
  rw [Int.emod_emod_of_dvd _ (dvd_refl _), Int.add_emod_emod, add_comm]

theorem reverse_ofFn (f : ℤ → A) :
    (List.ofFn fun i : Fin p => f i).reverse =
      List.ofFn fun i : Fin p => f ((p : ℤ) - 1 - i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 1
  simp at h1
  push_cast [show i ≤ p - 1 by omega, show 1 ≤ p by omega]
  ring

/-- Two books with corresponding pages, signed labels and sense of turning read the same word. -/
theorem loopWord_eq (hp : 0 < p) {ε ε' : Fin p → ℤˣ} {η η' : ℤˣ} {T T' : Fin p → A} (a : ℤ)
    (h : ∀ m : ℤ, T' (Book.index hp (a + (η * η' : ℤˣ) * m)) = T (Book.index hp m) ∧
      ε' (Book.index hp (a + (η * η' : ℤˣ) * m)) * η' = ε (Book.index hp m) * η) :
    loopWord ε' η' T' = loopWord ε η T := by
  let f : ℤ → A × ℤˣ := fun m => (T (Book.index hp m), -(ε (Book.index hp m) * η))
  let f' : ℤ → A × ℤˣ := fun m => (T' (Book.index hp m), -(ε' (Book.index hp m) * η'))
  have per : ∀ m m', (p : ℤ) ∣ m' - m → f m' = f m := fun m m' hm => by
    simp only [f, Book.index_congr hp hm]
  have per' : ∀ m m', (p : ℤ) ∣ m' - m → f' m' = f' m := fun m m' hm => by
    simp only [f', Book.index_congr hp hm]
  have hff : ∀ m, f' (a + (η * η' : ℤˣ) * m) = f m := fun m =>
    Prod.ext (h m).1 (congrArg Neg.neg (h m).2)
  have e : (List.ofFn fun α => (T α, -(ε α * η))) = List.ofFn fun i : Fin p => f i := by
    simp only [f, Book.index_natCast]
  have e' : (List.ofFn fun α => (T' α, -(ε' α * η'))) = List.ofFn fun i : Fin p => f' i := by
    simp only [f', Book.index_natCast]
  simp only [loopWord, e, e']
  rcases Int.units_eq_one_or η with rfl | rfl <;> rcases Int.units_eq_one_or η' with rfl | rfl
  · rw [if_pos rfl, if_pos rfl, Cycle.coe_eq_coe]
    simp only [← hff, mul_one, Units.val_one, one_mul]
    exact isRotated_ofFn_add hp per' a
  · rw [if_neg (show (-1 : ℤˣ) ≠ 1 by decide), if_pos rfl, Cycle.coe_eq_coe, reverse_ofFn]
    simp only [← hff, one_mul, Units.val_neg, Units.val_one, neg_mul]
    let g : ℤ → A × ℤˣ := fun m => f' (-m)
    have perg : ∀ m m', (p : ℤ) ∣ m' - m → g m' = g m := fun m m' hm =>
      per' _ _ (by rw [show -m' - -m = -(m' - m) by ring]; exact dvd_neg.2 hm)
    have e1 : (List.ofFn fun i : Fin p => f' ((p : ℤ) - 1 - i)) =
        List.ofFn fun i : Fin p => g (1 - (p : ℤ) + i) := by
      refine congrArg List.ofFn (funext fun i => congrArg f' ?_)
      ring
    have e2 : (List.ofFn fun i : Fin p => f' (a + -(i : ℤ))) =
        List.ofFn fun i : Fin p => g (-a + i) := by
      refine congrArg List.ofFn (funext fun i => congrArg f' ?_)
      ring
    rw [e1, e2]
    exact (isRotated_ofFn_add hp perg (1 - (p : ℤ))).symm.trans (isRotated_ofFn_add hp perg (-a))
  · rw [if_pos rfl, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), Cycle.coe_eq_coe, reverse_ofFn]
    simp only [← hff, mul_one, Units.val_neg, Units.val_one, neg_mul, one_mul]
    have e1 : (List.ofFn fun i : Fin p => f' (a + -((p : ℤ) - 1 - i))) =
        List.ofFn fun i : Fin p => f' (a - p + 1 + i) := by
      refine congrArg List.ofFn (funext fun i => congrArg f' ?_)
      ring
    rw [e1]
    exact isRotated_ofFn_add hp per' (a - p + 1)
  · rw [if_neg (by decide), if_neg (by decide), Cycle.coe_eq_coe]
    refine List.IsRotated.reverse ?_
    simp only [← hff, mul_neg, neg_neg, mul_one, Units.val_one, one_mul]
    exact isRotated_ofFn_add hp per' a

end OrientedStratified.Stratification
