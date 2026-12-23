/-
The first chain twist in a basis adapted to a non-separating curve.
-/
import Canon.Lemmas.StableMappingClass.SeparatingCurve.Amalgam
import Canon.Lemmas.StableMappingClass.Twists.Chain
import Mathlib.Algebra.Group.Commutator

/-!
# The twist about the first handle

The first twist of the chain fixes `a 0` and all other handles and sends `b 0` to `b 0 a 0⁻¹`.
The surface relator is the commutator of the first handle times that of the others.

## Main results

* `StableMappingClass.firstTwist_apply`: the values of the twist;
* `StableMappingClass.surfaceRelator_one_add`: the relator of `1 + k` handles.
-/

noncomputable section

namespace StableMappingClass

open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer genA genB)
open scoped commutatorElement

variable {k : ℕ}

/-- The twist about the first of `1 + k` handles. -/
abbrev firstTwist (k : ℕ) : wordStabilizer (1 + k) := Twists.chainTwist (1 + k) 0

/-- The values of the twist about the first handle. -/
theorem firstTwist_apply (k : ℕ) :
    (firstTwist k : MulAut (FreeGroup (Fin (1 + k) ⊕ Fin (1 + k)))) (genA (Fin.castAdd k 0)) =
        genA (Fin.castAdd k 0) ∧
      (firstTwist k : MulAut (FreeGroup (Fin (1 + k) ⊕ Fin (1 + k)))) (genB (Fin.castAdd k 0)) =
        genB (Fin.castAdd k 0) * (genA (Fin.castAdd k 0))⁻¹ ∧
      ∀ u, (firstTwist k : MulAut (FreeGroup (Fin (1 + k) ⊕ Fin (1 + k)))) (lastHandles 1 k u) =
        lastHandles 1 k u := by
  have h : ∀ x, (firstTwist k : MulAut (FreeGroup (Fin (1 + k) ⊕ Fin (1 + k)))) (FreeGroup.of x) =
      if x = .inr (Fin.castAdd k 0) then genB (Fin.castAdd k 0) * (genA (Fin.castAdd k 0))⁻¹
        else FreeGroup.of x := by
    intro x
    simpa using Twists.chainTwist_even (Fin.castAdd k 0) x
  refine ⟨?_, ?_, fun u => ?_⟩
  · rw [Surface.Johnson.genA, h, if_neg Sum.inl_ne_inr]
  · rw [Surface.Johnson.genB, h, if_pos rfl]
  · induction u using FreeGroup.induction_on with
    | C1 => simp
    | of x =>
      rw [lastHandles, FreeGroup.map.of, h, if_neg]
      rcases x with i | i
      · exact Sum.inl_ne_inr
      · simp [Fin.ext_iff]
    | inv_of x hx => rw [map_inv, map_inv, hx]
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

/-- The relator of `1 + k` handles: the first commutator and the others. -/
theorem surfaceRelator_one_add (k : ℕ) :
    surfaceRelator (1 + k) = ⁅genA (Fin.castAdd k (0 : Fin 1)), genB (Fin.castAdd k (0 : Fin 1))⁆ *
      lastHandles 1 k (surfaceRelator k) := by
  rw [show surfaceRelator (1 + k) = firstHandles 1 k (surfaceRelator 1) *
      lastHandles 1 k (surfaceRelator k) from Surface.FiniteOrderSimple.surfaceRelator_add 1 k]
  simp [firstHandles, surfaceRelator, commutatorElement_def, Surface.Johnson.genA,
    Surface.Johnson.genB]

end StableMappingClass
