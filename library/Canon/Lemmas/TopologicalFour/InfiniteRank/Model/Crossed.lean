/-
Crossed homomorphisms on the group of a closed braid, read through the Artin relators.
-/
import Canon.Lemmas.Alexander.CrossedHom
import Canon.Lemmas.Braid.ArtinWord

/-!
# Crossed homomorphisms of the Artin presentation

A crossed homomorphism over the degree of the generators with values in a module `A` over the
Laurent polynomials is a homomorphism to the semidirect product of `A` with the integers that
sends the generator `x_k` to `m (a k) = (a k, 1)`.  The Artin automorphism of a letter acts on
the values `a` by a linear substitution, so the relators of a word become linear equations in
the values.

## Main results

* `TopologicalFour.InfiniteRank.Model.meridianValue`: the element `m a`.
* `TopologicalFour.InfiniteRank.Model.lift_artinWordEquiv`: the values after a word.
-/

open LaurentPolynomial Multiplicative SemidirectProduct

noncomputable section

namespace TopologicalFour.InfiniteRank.Model

variable {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A] {n : ℕ}

variable (A) in
/-- The group in which crossed homomorphisms over the degree take their values. -/
abbrev Values : Type _ := Multiplicative A ⋊[Alexander.tAut A] Multiplicative ℤ

/-- The element of degree one with the value `a`. -/
def meridianValue (a : A) : Values A := ⟨ofAdd a, ofAdd 1⟩

/-- The conjugate of one meridian value by another one. -/
theorem meridianValue_conj (a b : A) :
    meridianValue a * meridianValue b * (meridianValue a)⁻¹ =
      meridianValue ((1 - T 1 : ℤ[T;T⁻¹]) • a + (T 1 : ℤ[T;T⁻¹]) • b) := by
  refine mul_inv_eq_iff_eq_mul.2 (SemidirectProduct.ext ?_ rfl)
  refine toAdd.injective ?_
  simp only [meridianValue, mul_left, Alexander.tAut_apply, toAdd_mul, toAdd_ofAdd]
  module

/-- The conjugate of one meridian value by the inverse of another one. -/
theorem meridianValue_conj_inv (a b : A) :
    (meridianValue a)⁻¹ * meridianValue b * meridianValue a =
      meridianValue ((T (-1) : ℤ[T;T⁻¹]) • b + (1 - T (-1) : ℤ[T;T⁻¹]) • a) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  refine SemidirectProduct.ext (toAdd.injective ?_) rfl
  simp only [meridianValue, mul_left, Alexander.tAut_apply, toAdd_mul, toAdd_ofAdd]
  rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, ← T_add, add_neg_cancel, T_zero, sub_smul,
    one_smul, one_smul]
  abel

/-- The substitution of a letter on the values at the generators. -/
def letterValue (l : Fin (n - 1) × Bool) (b : Fin n → A) (k : Fin n) : A :=
  if l.2 then
    if k.val = l.1.val then (1 - T 1 : ℤ[T;T⁻¹]) • b k +
      (T 1 : ℤ[T;T⁻¹]) • b ⟨l.1.val + 1, by omega⟩
    else if k.val = l.1.val + 1 then b ⟨l.1.val, by omega⟩ else b k
  else
    if k.val = l.1.val then b ⟨l.1.val + 1, by omega⟩
    else if k.val = l.1.val + 1 then (T (-1) : ℤ[T;T⁻¹]) • b ⟨l.1.val, by omega⟩ +
      (1 - T (-1) : ℤ[T;T⁻¹]) • b k
    else b k

/-- The values at the generators after a word. -/
def wordValue : List (Fin (n - 1) × Bool) → (Fin n → A) → Fin n → A
  | [], a => a
  | l :: w, a => letterValue l (wordValue w a)

/-- A homomorphism with meridian values on the generators, composed with the Artin automorphism
of a letter, has the substituted meridian values. -/
theorem lift_artinLetterEquiv (l : Fin (n - 1) × Bool) (b : Fin n → A) (k : Fin n) :
    FreeGroup.lift (fun j => meridianValue (b j))
      (Braid.artinLetterEquiv l (FreeGroup.of k)) = meridianValue (letterValue l b k) := by
  obtain ⟨i, s⟩ := l
  set p : Fin n := ⟨i.val, by omega⟩ with hp
  set q : Fin n := ⟨i.val + 1, by omega⟩ with hq
  have hpq : p ≠ q := by simp [hp, hq, Fin.ext_iff]
  cases s
  · rw [Braid.artinLetterEquiv_false, ← hp, ← hq]
    by_cases h : k = p
    · subst h
      simp [FreeGroup.artinInvHom_of_left, letterValue, hp, hq]
    by_cases h' : k = q
    · subst h'
      simp [letterValue, hp, hq, meridianValue_conj_inv]
    rw [FreeGroup.artinInvHom_of_ne h h', FreeGroup.lift_apply_of]
    simp [hp, hq, Fin.ext_iff] at h h'
    simp [letterValue, h, h']
  · rw [Braid.artinLetterEquiv_true, ← hp, ← hq]
    by_cases h : k = p
    · subst h
      simp [FreeGroup.artinHom_of_left, letterValue, hp, hq, meridianValue_conj]
    by_cases h' : k = q
    · subst h'
      simp [letterValue, hp, hq]
    rw [FreeGroup.artinHom_of_ne h h', FreeGroup.lift_apply_of]
    simp [hp, hq, Fin.ext_iff] at h h'
    simp [letterValue, h, h']

/-- A homomorphism with meridian values on the generators, composed with the Artin automorphism
of a word, has the values after the word. -/
theorem lift_artinWordEquiv (w : List (Fin (n - 1) × Bool)) (a : Fin n → A) (k : Fin n) :
    FreeGroup.lift (fun j => meridianValue (a j))
      (Braid.artinWordEquiv w (FreeGroup.of k)) = meridianValue (wordValue w a k) := by
  induction w generalizing k with
  | nil => simp [wordValue]
  | cons l w ih =>
    have h : (FreeGroup.lift fun j => meridianValue (a j)).comp
        (Braid.artinWordEquiv w).toMonoidHom =
          FreeGroup.lift fun j => meridianValue (wordValue w a j) :=
      FreeGroup.ext_hom _ _ (fun j => by simpa using ih j)
    rw [Braid.artinWordEquiv_cons]
    exact (DFunLike.congr_fun h _).trans (lift_artinLetterEquiv l (wordValue w a) k)

end TopologicalFour.InfiniteRank.Model
