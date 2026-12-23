/-
The zigzag of an associator cabled along two strands.
-/
import Canon.Lemmas.StrandChord.Fold.Kappa
import Canon.Lemmas.StrandChord.Fold.S
import Canon.Lemmas.StrandChord.ZigzagFold
import Canon.Lemmas.StrandChord.ZigzagSix

/-!
# The doubling identity for the zigzag of an associator

Let `λ` be the zigzag of an associator `Φ`, and `ω`, `ω'` the folds of `Φ` and of its inverse
onto two strands (`StrandChord.capFold`, `StrandChord.cupFold`).  Then

`ω' * ω * λ^{(01)} = λ^{0} * λ^{1}`,

where `λ^{(01)}` is `λ` cabled along both strands and `λ^{0}`, `λ^{1}` are `λ` on the first and
on the second strand (`StrandChord.cupFold_mul_capFold`).  This is how the inverse of the zigzag,
cabled on the strands of a braid, is taken apart at a stabilisation.

The proof goes through the folded products `G`, `φ`, `χ`, `κ`, `κ'` of two placed copies of `Φ`:
`φ * χ * λ^{(01)} = λ^{0} * λ^{1}` (`StrandChord.foldPhi_mul_foldChi`, pentagons), `χ` is `G`
with its two strands exchanged (`StrandChord.foldChi_eq`), `G` does not change when its strands
are exchanged (`StrandChord.foldG_symm`, hexagon), `G = κ * ω` (`StrandChord.foldG_eq`),
`φ = ω' * κ'` (`StrandChord.foldPhi_eq`) and `κ' * κ = 1`
(`StrandChord.foldKappa'_mul_foldKappa`).
-/

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R]

/-- The element `χ` is the element `G` with its two strands exchanged: the two are glued from
the same product of two placed copies of `Φ`, with the four strands named in the opposite
order. -/
theorem foldChi_eq (Φ : CompletedChordAlgebra R (Fin 3)) :
    foldChi Φ = pull R ![some 1, some 0] (foldG Φ) := by
  have hf : ∀ (k i : Fin 4), (![some 3, some 2, some 1, some 0] : Fin 4 → Option (Fin 4)) k =
      some i ↔ (![3, 2, 1, 0] : Fin 4 → Fin 4) i = k := by decide
  have hg : ∀ (k i : Fin 2), (![some 1, some 0] : Fin 2 → Option (Fin 2)) k = some i ↔
      (![1, 0] : Fin 2 → Fin 2) i = k := by decide
  have hp : Function.Injective
      (![((1 : Fin 2), 1), (0, 1), (0, 0), (1, 0)] : Fin 4 → Fin 2 × ℕ) := by decide
  have hp' : Function.Injective
      (![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] : Fin 4 → Fin 2 × ℕ) := by decide
  have e1 : pull R ![none, some 2, some 1, some 0] Φ =
      pull R ![some 3, some 2, some 1, some 0] (pull R ![some 0, some 1, some 2, none] Φ) := by
    rw [pull_pull]
    exact congrArg (fun f => pull R f Φ) (by decide)
  have e2 : pull R ![some 0, some 1, some 2, some 2] Φ =
      pull R ![some 3, some 2, some 1, some 0] (pull R ![some 2, some 2, some 1, some 0] Φ) := by
    rw [pull_pull]
    exact congrArg (fun f => pull R f Φ) (by decide)
  unfold foldChi foldG
  rw [e1, e2, ← map_mul, glue_pull_of_injective hf hp, pull_glue_of_injective hg hp']
  exact congrArg₂ (fun p r => glue R p r _) (by decide) (by decide)

variable [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The doubling identity.**  For an associator `Φ` with zigzag `λ` and folds `ω`, `ω'`:
`ω' * ω * λ^{(01)} = λ^{0} * λ^{1}`, where `λ^{(01)}` is `λ` cabled along both strands. -/
theorem cupFold_mul_capFold (h : IsAssociator R Φ) :
    cupFold R Φ * capFold R Φ * pull R ![some 0, some 0] (zigzag R Φ) =
      pull R ![some 0, none] (zigzag R Φ) * pull R ![none, some 0] (zigzag R Φ) := by
  have e : cupFold R Φ * capFold R Φ = foldPhi Φ * foldChi Φ := by
    rw [foldChi_eq, foldG_symm h, foldG_eq, foldPhi_eq h, mul_assoc (cupFold R Φ),
      ← mul_assoc (foldKappa' Φ), foldKappa'_mul_foldKappa h, one_mul]
  rw [e, foldPhi_mul_foldChi h]

end StrandChord
