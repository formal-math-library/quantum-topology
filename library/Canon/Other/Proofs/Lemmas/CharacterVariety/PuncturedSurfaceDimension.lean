import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRingDimension
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.FundamentalGroup

/-!
# The dimension of the character variety of a punctured closed surface

For a surface `F_{g,p}` of negative Euler characteristic the characters of the fundamental group
have dimension `6 g + 3 p - 6`.

## Main results

* `IsPuncturedClosedSurface.trdeg_characterRing`: the transcendence degree of the characters.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open CharacterVariety

variable {g p : ℕ} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The character ring of an oriented surface of genus `g` with `p` punctures of negative Euler
characteristic has transcendence degree `6 g + 3 p - 6`. -/
theorem IsPuncturedClosedSurface.trdeg_characterRing (h : IsPuncturedClosedSurface g p F)
    (hneg : (2 : ℤ) - 2 * g - p < 0) (o : ManifoldOrientation (𝓡 2) F) (x : F) :
    Algebra.trdeg ℂ (characterRing (FundamentalGroup F x)) = (6 * g + 3 * p - 6 : ℕ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨e⟩ := h.nonempty_mulEquiv_orientableWord o x
    rw [show 6 * g + 3 * 0 - 6 = 6 * g - 6 by omega]
    exact trdeg_characterRing_of_mulEquiv e.symm
      (trdeg_characterRing_orientableWord (by omega))
  · obtain ⟨e⟩ := h.nonempty_mulEquiv_freeGroup hp x
    rw [show 6 * g + 3 * p - 6 = 3 * (2 * g + p - 1) - 3 by omega]
    exact trdeg_characterRing_of_mulEquiv e.symm (trdeg_characterRing_freeGroup (by omega))

end Canon

end
