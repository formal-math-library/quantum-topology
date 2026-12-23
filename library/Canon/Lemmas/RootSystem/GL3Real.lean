/-
The positive roots and the coroot pairings of the root datum of `GL₃`.
-/
import Canon.Lemmas.RootSystem.GL3Weyl

/-!
# Positive roots and coroot pairings of `GL₃`

For the root datum `RootPairingExamples.gl3` of type `A₂`, with weight lattice `ℤ³` and base
`{α, β}`, `α = e₁ - e₂`, `β = e₂ - e₃`: the positive roots are `α`, `β` and `α + β`, with the
indices `0`, `1` and `2`; their sum is `2 (e₁ - e₃)`; the pairing of a weight with a coroot is
the standard scalar product, so that the pairings with the coroots of `α`, `β` and `α + β` are
the differences of the coordinates.
-/

namespace RootPairingExamples

open RootPairing

/-- The set of the positive roots of `GL₃` is `{α, β, α + β}`. -/
theorem filter_isPos_gl3Base [DecidablePred gl3Base.IsPos] :
    Finset.univ.filter gl3Base.IsPos = {0, 1, 2} := by
  ext i
  rw [Finset.mem_filter, gl3_isPos_iff]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The sum of the positive roots of `GL₃` is `2 (e₁ - e₃)`. -/
theorem gl3_sum_pos_roots : ∑ i ∈ ({0, 1, 2} : Finset (Fin 6)), gl3.root i = (2, 0, -2) := by
  decide

/-- The pairing of a weight of `GL₃` with the coroot of the `i`-th root in coordinates. -/
theorem gl3_coroot'_apply (i : Fin 6) (x : ℤ × ℤ × ℤ) :
    gl3.coroot' i x =
      x.1 * (gl3Root i).1 + x.2.1 * (gl3Root i).2.1 + x.2.2 * (gl3Root i).2.2 :=
  rfl

/-- The pairing of a weight of `GL₃` with the coroot of `α = e₁ - e₂`. -/
theorem gl3_coroot'_zero (x : ℤ × ℤ × ℤ) : gl3.coroot' 0 x = x.1 - x.2.1 := by
  show x.1 * 1 + x.2.1 * (-1) + x.2.2 * 0 = x.1 - x.2.1
  ring

/-- The pairing of a weight of `GL₃` with the coroot of `β = e₂ - e₃`. -/
theorem gl3_coroot'_one (x : ℤ × ℤ × ℤ) : gl3.coroot' 1 x = x.2.1 - x.2.2 := by
  show x.1 * 0 + x.2.1 * 1 + x.2.2 * (-1) = x.2.1 - x.2.2
  ring

/-- The pairing of a weight of `GL₃` with the coroot of `α + β = e₁ - e₃`. -/
theorem gl3_coroot'_two (x : ℤ × ℤ × ℤ) : gl3.coroot' 2 x = x.1 - x.2.2 := by
  show x.1 * 1 + x.2.1 * 0 + x.2.2 * (-1) = x.1 - x.2.2
  ring

end RootPairingExamples
