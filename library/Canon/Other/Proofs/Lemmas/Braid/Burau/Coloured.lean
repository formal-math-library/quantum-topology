import Canon.Other.Proofs.Lemmas.Braid.Closure.Colouring
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The coloured Burau matrices of a braid word

The strands carry units of a commutative ring. The coloured Burau matrix of a braid word is the
linear part of the passage of colours through the word in a semidirect product of a module by a
commutative group acting through units: the Fox Jacobian of Artin's action, with one unit for
each colour (Gassner's matrix when the braid is pure).

## Main definitions

* `Canon.BraidWord.burauMatrix`

## Main results

* `Canon.BraidWord.colourThrough_moduleColour`
* `Canon.BraidWord.tailProduct_vecMul_burauMatrix`

## See more

* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Chapter 3.
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup Matrix

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The coloured Burau matrix of a crossing, whose colours just above it are `T`: rows are the
positions below the crossing. -/
def burauLetter (T : Fin n → Rˣ) (l : Fin (n - 1) × Bool) : Matrix (Fin n) (Fin n) R :=
  .of fun p =>
    if p = left l.1 then
      if l.2 then Pi.single (right l.1) 1
      else Pi.single (left l.1) (((T (left l.1))⁻¹ : Rˣ) * ((T (right l.1) : R) - 1)) +
        Pi.single (right l.1) (((T (left l.1))⁻¹ : Rˣ) : R)
    else if p = right l.1 then
      if l.2 then Pi.single (left l.1) (T (right l.1) : R) +
        Pi.single (right l.1) (1 - (T (left l.1) : R))
      else Pi.single (left l.1) 1
    else Pi.single p 1

/-- The colours just below a crossing, when they lie in a commutative group. -/
def labelBelow {A : Type*} (l : Fin (n - 1) × Bool) (T : Fin n → A) : Fin n → A :=
  T ∘ Equiv.swap (left l.1) (right l.1)

/-- The coloured Burau matrix of a braid word whose top colours are `T`. -/
def burauMatrix : BraidWord n → (Fin n → Rˣ) → Matrix (Fin n) (Fin n) R
  | [], _ => 1
  | l :: w, T => burauMatrix w (labelBelow l T) * burauLetter T l

/-- The colours below a word, when they lie in a commutative group. -/
def labelThrough {A : Type*} : BraidWord n → (Fin n → A) → Fin n → A
  | [], T => T
  | l :: w, T => labelThrough w (labelBelow l T)

/-- A function of the colours commutes with their passage. -/
theorem map_labelThrough {A B : Type*} (φ : A → B) :
    ∀ (w : BraidWord n) (T : Fin n → A), φ ∘ labelThrough w T = labelThrough w (φ ∘ T)
  | [], _ => rfl
  | l :: w, T => map_labelThrough φ w (labelBelow l T)

/-- In a commutative group the colours are only permuted. -/
theorem colourThrough_eq_labelThrough {A : Type*} [CommGroup A] :
    ∀ (w : BraidWord n) (T : Fin n → A), colourThrough w T = labelThrough w T
  | [], _ => rfl
  | l :: w, T => by
    have h : letterColour l T = labelBelow l T := by
      funext p
      simp only [letterColour, labelBelow, Function.comp_apply]
      split_ifs <;> subst_vars <;>
        simp_all [Equiv.swap_apply_of_ne_of_ne]
    rw [colourThrough, labelThrough, h, colourThrough_eq_labelThrough]

/-- A ring homomorphism carries coloured Burau matrices to coloured Burau matrices. -/
theorem map_burauMatrix {S : Type*} [CommRing S] (φ : R →+* S) :
    ∀ (w : BraidWord n) (T : Fin n → Rˣ),
      (burauMatrix w T).map φ = burauMatrix w (Units.map φ.toMonoidHom ∘ T)
  | [], _ => by simp [burauMatrix]
  | l :: w, T => by
    rw [burauMatrix, Matrix.map_mul, map_burauMatrix φ w, burauMatrix]
    congr 1
    ext p q
    simp only [burauLetter, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp [Pi.single_apply, apply_ite φ, ← map_inv]

section Module

variable {A : Type*} [CommGroup A] (χ : A →* Rˣ) (Q : Type*) [AddCommGroup Q] [Module R Q]

/-- The action of the group on a module through units. -/
def unitAction : A →* MulAut (Multiplicative Q) where
  toFun a :=
    AddEquiv.toMultiplicative
      { toFun := fun q => (χ a : R) • q
        invFun := fun q => ((χ a)⁻¹ : Rˣ) • q
        left_inv := fun q => by simp [Units.smul_def, smul_smul]
        right_inv := fun q => by simp [Units.smul_def, smul_smul]
        map_add' := fun _ _ => smul_add _ _ _ }
  map_one' := MulEquiv.ext fun q => Multiplicative.toAdd.injective (by simp)
  map_mul' a b := MulEquiv.ext fun q => Multiplicative.toAdd.injective (by simp [mul_smul])

@[simp] theorem toAdd_unitAction (a : A) (q : Multiplicative Q) :
    (unitAction χ Q a q).toAdd = (χ a : R) • q.toAdd := rfl

@[simp] theorem toAdd_unitAction_symm (a : A) (q : Multiplicative Q) :
    ((unitAction χ Q a).symm q).toAdd = (((χ a)⁻¹ : Rˣ) : R) • q.toAdd := rfl

/-- The colour with linear part `X` and label `a`. -/
def moduleColour (X : Fin n → Q) (a : Fin n → A) :
    Fin n → Multiplicative Q ⋊[unitAction χ Q] A :=
  fun p => ⟨Multiplicative.ofAdd (X p), a p⟩

variable {χ Q}

/-- At one crossing the passage of colours is the matrix of the crossing. -/
theorem letterColour_moduleColour (l : Fin (n - 1) × Bool) (X : Fin n → Q) (a : Fin n → A) :
    letterColour l (moduleColour χ Q X a) =
      moduleColour χ Q (fun p => ∑ q, burauLetter (χ ∘ a) l p q • X q) (labelBelow l a) := by
  have hne := left_ne_right l.1
  funext p
  simp only [letterColour, moduleColour, labelBelow, Function.comp_apply]
  obtain ⟨i, b⟩ := l
  rcases em (p = left i) with rfl | h₁
  · refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
    · cases b <;>
        simp [burauLetter, Pi.single_apply, add_smul, Finset.sum_add_distrib, mul_smul, sub_smul,
          smul_sub, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
      abel
    · cases b <;> simp [mul_comm]
  rcases em (p = right i) with rfl | h₂
  · refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
    · cases b <;>
        simp [burauLetter, h₁, Pi.single_apply, add_smul, Finset.sum_add_distrib, sub_smul,
          SemidirectProduct.mul_left, SemidirectProduct.inv_left]
      rw [smul_comm (χ (a (left i)) : R) ((((χ (a (right i)))⁻¹ : Rˣ)) : R),
          smul_smul (χ (a (right i)) : R),
        Units.mul_inv, one_smul]
      abel
    · cases b <;> simp [h₁, mul_comm]
  · simp [burauLetter, h₁, h₂, Pi.single_apply, Equiv.swap_apply_of_ne_of_ne]

/-- The passage of colours in the semidirect product is the coloured Burau matrix. -/
theorem colourThrough_moduleColour :
    ∀ (w : BraidWord n) (X : Fin n → Q) (a : Fin n → A),
      colourThrough w (moduleColour χ Q X a) =
        moduleColour χ Q (fun p => ∑ q, burauMatrix w (χ ∘ a) p q • X q) (labelThrough w a)
  | [], X, a => by simp [colourThrough, burauMatrix, labelThrough, Matrix.one_apply]
  | l :: w, X, a => by
    rw [colourThrough, letterColour_moduleColour, colourThrough_moduleColour w, labelThrough]
    congr 1
    funext p
    simp only [burauMatrix, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm

end Module

/-- The product of the colours to the right of a position. -/
def tailProduct (T : Fin n → Rˣ) (p : Fin n) : Rˣ := ∏ s ∈ Finset.Ioi p, T s

/-- Tail products just below a crossing. -/
theorem tailProduct_labelBelow (T : Fin n → Rˣ) (l : Fin (n - 1) × Bool) :
    (∀ p, p ≠ left l.1 → tailProduct (labelBelow l T) p = tailProduct T p) ∧
      tailProduct (labelBelow l T) (left l.1) = T (left l.1) * tailProduct T (right l.1) ∧
      tailProduct T (left l.1) = T (right l.1) * tailProduct T (right l.1) := by
  obtain ⟨i, b⟩ := l
  have hI : Finset.Ioi (left i) = insert (right i) (Finset.Ioi (right i)) := by
    ext s
    simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, left, right]
    omega
  have hfix : ∀ s ∈ Finset.Ioi (right i), Equiv.swap (left i) (right i) s = s := fun s hs => by
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rintro rfl <;>
      simp [left, right, Fin.lt_def] at hs
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · refine Finset.prod_equiv (Equiv.swap (left i) (right i)) (fun s => ?_) fun s _ => rfl
    simp only [Finset.mem_Ioi, Fin.lt_def, Equiv.swap_apply_def, ne_eq, left, right,
      Fin.ext_iff] at hp ⊢
    split_ifs <;> simp_all <;> omega
  · rw [tailProduct, hI, Finset.prod_insert (by simp), tailProduct]
    exact congrArg₂ (· * ·) (by simp [labelBelow])
      (Finset.prod_congr rfl fun s hs => by simp [labelBelow, hfix s hs])
  · rw [tailProduct, hI, Finset.prod_insert (by simp), tailProduct]

/-- The product of the strands from the right is kept: the tail products at the bottom, combined
by the coloured Burau matrix, give those at the top. -/
theorem tailProduct_vecMul_burauMatrix : ∀ (w : BraidWord n) (T : Fin n → Rˣ),
    (fun p => (tailProduct (labelThrough w T) p : R)) ᵥ* burauMatrix w T =
      fun p => (tailProduct T p : R)
  | [], T => by simp [burauMatrix, labelThrough]
  | l :: w, T => by
    rw [burauMatrix, ← Matrix.vecMul_vecMul, labelThrough, tailProduct_vecMul_burauMatrix w]
    obtain ⟨hfix, hl, hT⟩ := tailProduct_labelBelow T l
    have hne := left_ne_right l.1
    funext q
    simp only [Matrix.vecMul, dotProduct]
    rw [Fintype.sum_eq_add_sum_compl (left l.1), hl]
    rw [← Finset.add_sum_erase _ _ (show right l.1 ∈ ({left l.1} : Finset _)ᶜ by
      simp [hne.symm]), hfix _ hne.symm]
    rw [Finset.sum_congr rfl (g := fun p => (tailProduct T p : R) * (Pi.single p 1 : Fin n → R) q)
      fun p hp => by
        simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton] at hp
        rw [hfix _ hp.2]
        simp [burauLetter, hp.1, hp.2]]
    obtain ⟨i, b⟩ := l
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_erase,
      Finset.mem_compl, Finset.mem_singleton]
    rcases em (q = left i) with rfl | hq₁
    · cases b <;> simp [burauLetter, hne, hne.symm, hT] <;> ring_nf
      simp [mul_comm, ← mul_assoc]
    rcases em (q = right i) with rfl | hq₂
    · cases b <;> simp [burauLetter, hne.symm] <;> ring_nf
      simp [mul_comm, ← mul_assoc]
    · cases b <;> simp [burauLetter, hne.symm, hq₁, hq₂]

end Canon.BraidWord
