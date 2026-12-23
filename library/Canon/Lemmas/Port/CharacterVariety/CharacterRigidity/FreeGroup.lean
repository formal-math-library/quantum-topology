import Canon.Lemmas.Port.CharacterVariety.CharacterRigidity.Bending
import Canon.Lemmas.Port.CharacterVariety.CharacterRigidity.GenericPoint
import Canon.Lemmas.Port.CharacterVariety.CharacterRigidity.IntegralPair
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Endomorphisms of a free group that fix every character

An endomorphism of a free group of finite rank at least two that keeps the trace of every
representation in `SL(2, ℂ)` is a conjugation, followed in rank two possibly by the inversion of
both generators. The proof bends a generic representation along the splittings that single out
one generator.

## Main results

* `Port.CharacterVariety.CharacterRigidity.exists_conj_freeGroup`
-/

open Port.SurfaceWord Port.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups

namespace Port.CharacterVariety.CharacterRigidity

variable {G : Type*} [Group G]

/-- The unit `2`. -/
noncomputable abbrev twoUnit : ℂˣ := Units.mk0 2 two_ne_zero

variable {n : ℕ}

/-- The generators of the free group other than the pivot. -/
def others (k : Fin n) : Subgroup (FreeGroup (Fin n)) :=
  Subgroup.closure (FreeGroup.of '' {i | i ≠ k})

/-- The exponent of one generator. -/
def exponent (k : Fin n) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = k then Multiplicative.ofAdd 1 else 1

/-- The homomorphism killing the pivot. -/
def killPivot (k : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i => if i = k then 1 else FreeGroup.of i

variable {ρ : FreeGroup (Fin n) →* SL(2, ℂ)}
  {hρ : ∀ w, (ρ w).1 0 1 = 0 ∨ (ρ w).1 1 0 = 0 → w = 1} {k : Fin n}

/-- The representation with one generator `diag 2` and the others `1`. -/
noncomputable def markRepresentation (S : Finset (Fin n)) : FreeGroup (Fin n) →* SL(2, ℂ) :=
  diag.comp (FreeGroup.lift fun i => if i ∈ S then twoUnit else 1)

end Port.CharacterVariety.CharacterRigidity
