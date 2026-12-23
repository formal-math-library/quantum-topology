import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass

/-!
# The codimension of a level in the next

The ambient of level `N` has the constant codimension `e (N + 1) - e N` in the next, where
`e N = N² Σ s_j²` for the sizes `s_j` of the matrices, although its components have different
dimensions.  So modules of level `N` are placed in degree `e N`.

## Main definitions and results

* `SatakeTheory.OneLabel.levelDegree`: the number `e N`.
* `SatakeTheory.OneLabel.sub_eq_of_dimensionPairLocus_ambientInclusion`: the codimension.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands LanglandsStatement TopologicalSpace

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- The degree in which modules of level `N` are placed. -/
def levelDegree : ℕ := N ^ 2 * ∑ j, ρ.size j ^ 2

/-- **The codimension of a level in the next.** -/
theorem sub_eq_of_dimensionPairLocus_ambientInclusion (p : ℕ × ℕ)
    (hp : dimensionPairLocus (ρ.ambientInclusion N k) p ≠ ⊥) :
    (p.1 : ℤ) - p.2 = -(levelDegree ρ (N + 1) - levelDegree ρ N) := by
  obtain ⟨x, hx₁, hx₂⟩ := (Opens.ne_bot_iff_nonempty _).1 hp
  rw [dimensionLocus_unique hx₂ (ρ.dimensionLocus_le_preimage_ambientInclusion N p.1 hx₁)]
  have h : levelDegree ρ (N + 1) = levelDegree ρ N +
      ∑ j, ρ.size j * (Fintype.card (ρ.Slots j N) + ρ.size j) := by
    simp only [levelDegree, Finset.mul_sum, ← Finset.sum_add_distrib, Fintype.card_ulift,
      Fintype.card_prod, Fintype.card_fin]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  push_cast
  ring

end SatakeTheory.OneLabel
