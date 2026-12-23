import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# Goldman's pairing of cocycles of a surface group

The group of a closed oriented surface of genus `g` has generators `aᵢ, bᵢ` with one relation, the
product of their commutators. These give a two-cycle of the bar complex, the fundamental class.
For a representation in `SU(2)` the cup product of two adjoint cocycles, contracted by the trace
form and evaluated on this class, is Goldman's form.

## Main definitions

* `Canon.CharacterVariety.IsStandardSurfaceGenerators`: standard generators of a surface group;
* `Canon.CharacterVariety.fundamentalChain`: the fundamental class;
* `Canon.CharacterVariety.goldmanForm`: the pairing.
-/

noncomputable section

open Matrix
open scoped commutatorElement

namespace Canon.CharacterVariety

variable {π : Type*} [Group π] {g : ℕ}

/-- The elements `a` and `b` are standard generators of a surface group of genus `g`: they
generate, and every relation between them follows from `[a₀, b₀] ⋯ [a_(g-1), b_(g-1)] = 1`.

-/
structure IsStandardSurfaceGenerators (a b : Fin g → π) : Prop where
  /-- They generate the group. -/
  surjective : Function.Surjective (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2)
  /-- The product of the commutators spans all the relations. -/
  ker_eq : (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2).ker =
    Subgroup.normalClosure {SurfaceWord.orientableWord g}

/-- The product of the commutators of the first `i` pairs of generators. -/
def commutatorPrefix (a b : Fin g → π) (i : ℕ) : π :=
  ((List.ofFn fun j => ⁅a j, b j⁆).take i).prod

/-- The fundamental class of a surface group in the bar complex: for each pair `x = aᵢ`, `y = bᵢ`,
with `P` the product of the earlier commutators, the two-chain
`(x|y) + (xy|x⁻¹) - (x|x⁻¹) + (xyx⁻¹|y⁻¹) - (y|y⁻¹) + (P|[x,y])`.

-/
def fundamentalChain (a b : Fin g → π) : π × π →₀ ℤ :=
  ∑ i : Fin g,
    (Finsupp.single (a i, b i) 1 + Finsupp.single (a i * b i, (a i)⁻¹) 1
      - Finsupp.single (a i, (a i)⁻¹) 1 + Finsupp.single (a i * b i * (a i)⁻¹, (b i)⁻¹) 1
      - Finsupp.single (b i, (b i)⁻¹) 1
      + Finsupp.single (commutatorPrefix a b i, ⁅a i, b i⁆) 1)

/-- The cup product of two one-cochains with values in `2 × 2` matrices twisted by the adjoint
action of `ρ`, contracted by `⟨X, Y⟩ = -Re tr (X Y)`. -/
def adjointCup (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) (u v : π → Matrix (Fin 2) (Fin 2) ℂ)
    (q : π × π) : ℝ :=
  -(Matrix.trace (u q.1 * ((ρ q.1 : Matrix (Fin 2) (Fin 2) ℂ) * v q.2 *
    star (ρ q.1 : Matrix (Fin 2) (Fin 2) ℂ)))).re

/-- Goldman's form of two cocycles `u`, `v` of a surface group with values in `su(2)` twisted by
`ρ`: their cup product, contracted by the invariant form `⟨X, Y⟩ = -tr (X Y)` of `su(2)`,
evaluated on the fundamental class.

-/
def goldmanForm (a b : Fin g → π) (ρ : π →* specialUnitaryGroup (Fin 2) ℂ)
    (u v : π → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (fundamentalChain a b).sum fun q n => (n : ℝ) * adjointCup ρ u v q

end Canon.CharacterVariety

end
