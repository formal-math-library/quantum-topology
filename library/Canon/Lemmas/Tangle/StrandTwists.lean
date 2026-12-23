/-
Full turns of the framings of parallel strands in the category of framed tangles, and their
composition.
-/
import Canon.Lemmas.Tangle.Ribbon.TwistPowers
import Mathlib.CategoryTheory.Endomorphism

/-!
# Full turns of the framings of parallel strands

For integers `a 0, …, a (m - 1)`, the framed tangle `strandTwists m a` consists of `m` straight
strands directed downwards, the `i`-th of them with `a i` full turns of its framing, right-handed
for a positive number and left-handed for a negative one. Composing with it changes the framing
of a string link and nothing else.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The twist of the strand directed downwards, one full turn of its framing, as an element of
the group of automorphisms of the one-letter word `[true]`. -/
noncomputable def strandTwistAut : Aut (of [true]) := FT.twist.app (of [true])

/-- The `m` straight strands directed downwards in which the framing of the `i`-th strand makes
`a i` full turns: the tensor product of the powers `θ ^ (a i)` of the twist of one strand, a
negative power being a power of the inverse. -/
noncomputable def strandTwists : ∀ m : ℕ, (Fin m → ℤ) →
    (of (List.replicate m true) ⟶ of (List.replicate m true))
  | 0, _ => 𝟙 (of [])
  | m + 1, a => (strandTwistAut ^ a 0).hom ⊗ₘ strandTwists m fun i => a i.succ

/-- No turn at all: the straight strands. -/
theorem strandTwists_zero : ∀ m : ℕ, strandTwists m 0 = 𝟙 (of (List.replicate m true))
  | 0 => rfl
  | m + 1 => by
    have h : strandTwists m (fun i : Fin m => (0 : Fin (m + 1) → ℤ) i.succ) =
        𝟙 (of (List.replicate m true)) := strandTwists_zero m
    show (strandTwistAut ^ (0 : ℤ)).hom ⊗ₘ
      strandTwists m (fun i : Fin m => (0 : Fin (m + 1) → ℤ) i.succ) = _
    rw [h, zpow_zero]
    exact id_tensorHom_id _ _

/-- Turns of the framings add up. -/
theorem strandTwists_comp : ∀ (m : ℕ) (a b : Fin m → ℤ),
    strandTwists m a ≫ strandTwists m b = strandTwists m (a + b)
  | 0, _, _ => Category.id_comp _
  | m + 1, a, b => by
    have h := strandTwists_comp m (fun i => a i.succ) (fun i => b i.succ)
    show ((strandTwistAut ^ a 0).hom ⊗ₘ
        strandTwists m fun i => a i.succ) ≫
      ((strandTwistAut ^ b 0).hom ⊗ₘ
        strandTwists m fun i => b i.succ) =
      (strandTwistAut ^ (a 0 + b 0)).hom ⊗ₘ
        strandTwists m fun i => a i.succ + b i.succ
    rw [tensorHom_comp_tensorHom, h, add_comm (a 0) (b 0), zpow_add]
    rfl

/-- The turns of `-a` undo the turns of `a`. -/
theorem strandTwists_comp_neg (m : ℕ) (a : Fin m → ℤ) :
    strandTwists m a ≫ strandTwists m (-a) = 𝟙 (of (List.replicate m true)) := by
  rw [strandTwists_comp, add_neg_cancel, strandTwists_zero]

/-- One strand: the turns of the framing are a power of the twist. -/
theorem strandTwists_one (a : Fin 1 → ℤ) :
    strandTwists 1 a = (strandTwistAut ^ a 0).hom := by
  show (strandTwistAut ^ a 0).hom ⊗ₘ 𝟙 (of []) = _
  rw [tensorHom_id]
  exact (whiskerRight_id _).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- Two full right-handed turns of the framing of one strand. -/
theorem strandTwistAut_zpow_two_hom :
    (strandTwistAut ^ (2 : ℤ)).hom =
      FT.twist.hom.app (of [true]) ≫ FT.twist.hom.app (of [true]) := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two]
  rfl

/-- Two full left-handed turns of the framing of one strand. -/
theorem strandTwistAut_zpow_neg_two_hom :
    (strandTwistAut ^ (-2 : ℤ)).hom =
      FT.twist.inv.app (of [true]) ≫ FT.twist.inv.app (of [true]) := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, pow_two]
  rfl

end FT

end TangleB
