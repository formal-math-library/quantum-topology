/-
Two handles with the same directions can be exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwapMatrix

/-!
# The exchange of two handles

Two handles of the same kind are exchanged by a matrix. If the spinors have one direction in all
handles, then this matrix and its transpose mix only handles that look the same.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.eq_of_swapMatrix_ne_zero`
-/

open Manifold Metric
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- **The exchange of two handles of the same kind** mixes handles of one kind with the same
directions. -/
theorem AlignedField.eq_of_swapMatrix_ne_zero {m : M → Fin 3 → ℝ} {v : Fin 3 → ℝ}
    (hm : ∀ i, ∀ y ∈ (N.handle i).target, m y = v) {j : Fin 2 → Fin g ⊕ Fin g}
    (hj : (j 0).isLeft = (j 1).isLeft) (i : Fin 2) {k k' : Fin g ⊕ Fin g}
    (hk : (![swapMatrix (j 0) (j 1), (swapMatrix (j 0) (j 1))ᵀ] i : Matrix _ _ ℝ) k k' ≠ 0) {r : ℝ}
    (hr : r ≤ B) :
    k.isLeft = k'.isLeft ∧ ∀ p ∈ ball 0 r, m (N.handle k' p) = m (N.handle k p) := by
  obtain ⟨C, -, -, h1, h2⟩ := exists_continuous_swapMatrix (j 0) (j 1)
  have h3 {k k'} (h : swapMatrix (j 0) (j 1) k k' ≠ 0) : k.isLeft = k'.isLeft := by
    obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (h2 1).2 k k' (h1 ▸ h)
    exacts [rfl, hj, hj.symm]
  refine ⟨?_, fun p hp => ?_⟩
  · fin_cases i
    exacts [h3 hk, (h3 hk).symm]
  · have h4 (k) : N.handle k p ∈ (N.handle k).target := (N.handle k).map_source
      ((N.isScaled k).source_eq ▸ ball_subset_ball hr hp)
    rw [hm _ _ (h4 k), hm _ _ (h4 k')]

end SeibergWitten.HeegaardPlug
