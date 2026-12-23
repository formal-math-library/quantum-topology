import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidFurtherFactor
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LinkedBraidHead
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LinkedBraidSymmetry
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LinkedSlide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.NormalForm

/-!
# Parallel moves between words of exchanges name one cell

In a symmetric monoidal bicategory every move between words of exchanges links them, so two moves
between the same words name the same invertible 2-cell: exchanges satisfy coherence.
-/

namespace Canon.SymmetricMonoidalBicategoryData.SwapWord

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

/-- The braid move links. -/
theorem isLinked_braid (x y z : O) (L : List O) :
    IsLinked (obj := obj) ((SwapMove.braid x y z L).eval obj) := by
  intro w L' P
  cases P with
  | head =>
    exact braid_last_linked
      (fun x y z L => braid_snd_linked (fun x y z L => braid_head_linked x y z L) x y z L) x y z L
  | tail _ P =>
    cases P with
    | head => exact braid_snd_linked (fun x y z L => braid_head_linked x y z L) x y z L
    | tail _ P =>
      cases P with
      | head => exact braid_head_linked x y z L
      | tail _ P => exact braid_tail_linked x y z P

/-- Every move links. -/
theorem isLinked_move : ∀ {L L₂ : List O} {p q : SwapWord L L₂} (m : SwapMove p q),
    IsLinked (m.eval obj)
  | _, _, _, _, .involution x y L => isLinked_involution x y L
  | _, _, _, _, .slide _ _ e => isLinked_slide e
  | _, _, _, _, .braid x y z L => isLinked_braid x y z L
  | _, _, _, _, .assoc e e' e'' => isLinked_assoc e e' e''
  | _, _, _, _, .leftUnit e => isLinked_leftUnit e
  | _, _, _, _, .rightUnit e => isLinked_rightUnit e
  | _, _, _, _, .liftComp x e e' => isLinked_liftComp x e e'
  | _, _, _, _, .liftId x L => isLinked_liftId x L
  | _, _, _, _, .refl e => isLinked_refl e
  | _, _, _, _, .symm m => IsLinked.symm (isLinked_move m)
  | _, _, _, _, .trans m n => IsLinked.trans (isLinked_move m) (isLinked_move n)
  | _, _, _, _, .whiskerLeft e m => IsLinked.whiskerLeft e (isLinked_move m)
  | _, _, _, _, .whiskerRight m e => IsLinked.whiskerRight (isLinked_move m) e
  | _, _, _, _, .lift x m => isLinked_lift x m (isLinked_move m)

end Canon.SymmetricMonoidalBicategoryData.SwapWord

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {O : Type o}

/-- Coherence of exchanges: two moves between the same words name the same 2-cell. -/
theorem SwapMove.eval_eq (obj : O → M) {L L' : List O} {p q : SwapWord L L'}
    (m m' : SwapMove p q) : m.eval obj = m'.eval obj :=
  SwapWord.eval_eq_of_isLinked SwapWord.isLinked_move m m'

end Canon.SymmetricMonoidalBicategoryData
