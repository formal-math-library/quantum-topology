import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Split

/-!
# Maps of indices acting on the powers of a Frobenius object

For a commutative Frobenius object, a map `f : Fin n → Fin r` acts from the power `r` to the power
`n`: each factor is copied to its preimages, and counted out if there are none. This is a
contravariant functor, so it contains the permutations of the factors without a choice of words of
exchanges.

## Main definitions

* `FrobeniusWord.discard`, `FrobeniusWord.comulMap`.

## Main results

* `FrobeniusWord.comulMap_id`, `FrobeniusWord.comulMap_comp`, `FrobeniusWord.comulMap_split`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A : C)
  [ComonObj A]

/-- The counit of every factor. -/
def discard : ∀ r, tensorPow A r ⟶ tensorPow A 0
  | 0 => 𝟙 _
  | r + 1 => counitHead A r ≫ discard r

/-- Each factor copied to the places of its preimages. -/
def comulMap : ∀ {n r : ℕ}, (Fin n → Fin r) → (tensorPow A r ⟶ tensorPow A n)
  | 0, r, _ => discard A r
  | _ + 1, _, f => split A (f 0) ≫ lift A (comulMap (f ∘ Fin.succ))

variable {A}

theorem comulMap_succ {n r : ℕ} (f : Fin (n + 1) → Fin r) :
    comulMap A f = split A (f 0) ≫ lift A (comulMap A (f ∘ Fin.succ)) := rfl

variable [MonObj A] [IsFrobeniusObj A] [IsCommMonObj A]

/-- Copying a factor after a map is copying its image before. -/
@[reassoc]
theorem comulMap_split {n r : ℕ} (f : Fin n → Fin r) (i : Fin n) :
    comulMap A f ≫ split A i = split A (f i) ≫ lift A (comulMap A f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [comulMap_succ]
    cases i using Fin.cases with
    | zero =>
      rw [split_zero, Category.assoc, lift_comulHead, split_comulHead_assoc, lift_comp]
    | succ i =>
      rw [split_succ, Category.assoc, ← lift_comp_assoc, ih, lift_comp_assoc,
        lift_lift_swapHead, split_lift_split_assoc, lift_comp]
      rfl

omit [MonObj A] [IsFrobeniusObj A] [IsCommMonObj A] in
/-- Copying, then forgetting every copy, is forgetting. -/
@[reassoc]
theorem comulMap_discard {n r : ℕ} (f : Fin n → Fin r) :
    comulMap A f ≫ discard A n = discard A r := by
  induction n with
  | zero => exact Category.comp_id _
  | succ n ih =>
    rw [comulMap_succ, discard, Category.assoc, lift_counitHead_assoc, ih, split_counitHead_assoc]

/-- The maps of powers are functorial. -/
@[reassoc]
theorem comulMap_comp {m n r : ℕ} (f : Fin n → Fin r) (g : Fin m → Fin n) :
    comulMap A f ≫ comulMap A g = comulMap A (f ∘ g) := by
  induction m with
  | zero => exact comulMap_discard f
  | succ m ih =>
    rw [comulMap_succ g, comulMap_split_assoc, ← lift_comp, ih]
    rfl

omit [MonObj A] [IsFrobeniusObj A] [IsCommMonObj A] in
/-- A map missing the first factor forgets it. -/
theorem comulMap_succ_comp {n r : ℕ} (f : Fin n → Fin r) :
    comulMap A (Fin.succ ∘ f) = counitHead A r ≫ comulMap A f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : swapHead A r ≫ lift A (counitHead A r) = counitHead A (r + 1) := by
      rw [← swapHead_counitHead, swapHead_swapHead_assoc]
    rw [comulMap_succ, comulMap_succ f, show (Fin.succ ∘ f) ∘ Fin.succ = Fin.succ ∘ (f ∘ Fin.succ)
      from rfl, ih, Function.comp_apply, split_succ, lift_comp, Category.assoc,
      reassoc_of% h, lift_counitHead_assoc]

/-- A map of the first factor to the first is put in front. -/
theorem comulMap_cons {n r : ℕ} (g : Fin (n + 1) → Fin (r + 1)) (f : Fin n → Fin r) (h₀ : g 0 = 0)
    (hs : ∀ i, g i.succ = (f i).succ) : comulMap A g = lift A (comulMap A f) := by
  rw [comulMap_succ, h₀, show g ∘ Fin.succ = Fin.succ ∘ f from funext hs, comulMap_succ_comp,
    split_zero, lift_comp, ← swapHead_counitHead, Category.assoc, comulHead_swapHead_assoc,
    comulHead_counitHead_assoc]

/-- The identity acts as the identity. -/
theorem comulMap_id : ∀ n, comulMap A (id : Fin n → Fin n) = 𝟙 _
  | 0 => rfl
  | n + 1 => by rw [comulMap_cons id id rfl (fun _ ↦ rfl), comulMap_id n, lift_id]

end Canon.FrobeniusWord
