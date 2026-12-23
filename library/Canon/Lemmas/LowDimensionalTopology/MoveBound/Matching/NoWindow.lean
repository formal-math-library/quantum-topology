/-
No large window on a tight surface.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.DiscBeside
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.LadderCochain
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.WindowCycle

/-!
# No large window

On a tight surface a function invariant along ladders has sum four round every tile of one
orientation, while a window of radius `17600 n ^ 2 + 1` gives tiles of one orientation and a
combination of them, with coefficients not summing to zero, on which every such function sums to
zero.  So there is no window: this is Lackenby's Theorem 7.3 for lightest surfaces.

## Main results

* `LowDimensionalTopology.Matching.Sheet.IsTight.not_isWindow`: **no window**.
-/

namespace LowDimensionalTopology.Matching.Sheet

open StateCircles FlagSurface NormalSurfaces.Knottedness Finset

variable {n : ℕ} {R : Rim n} {S : Sheet R} [NeZero n]

/-- **A tight surface has no large window.** -/
theorem IsTight.not_isWindow (hS : S.IsTight) {r : ℕ} (hr : 17600 * n ^ 2 + 1 ≤ r)
    (x : S.Saddle) : ¬ IsWindow S.pointTurn S.polyTurn S.IsGood r x := by
  intro hx
  obtain ⟨ε₁, h₀, h₁, h₂⟩ := S.exists_orientation hS.isMinimal.1 hS.isConnected
  -- the orientation positive at the centre
  obtain ⟨ε, hε₀, hε₁, hε₂, hεx⟩ : ∃ ε : R.Flag S.pts → Bool,
      (∀ u, ε (S.changeEnd u) = !ε u) ∧ (∀ u, ε (R.changeSide S.pts u) = !ε u) ∧
      (∀ u, R.changePolygon S.pts u ≠ u → ε (R.changePolygon S.pts u) = !ε u) ∧
      ε x.1 = true :=
    ⟨fun u => cond (ε₁ x.1) (ε₁ u) (!ε₁ u), fun u => by cases ε₁ x.1 <;> simp [h₀],
      fun u => by cases ε₁ x.1 <;> simp [h₁], fun u hu => by cases ε₁ x.1 <;> simp [h₂ u hu],
      by cases h : ε₁ x.1 <;> simp [h]⟩
  have := Fintype.ofFinite (R.Flag S.pts)
  obtain ⟨f, hf, htile⟩ := hS.exists_isLadderInvariant hε₀ hε₁ hε₂
    fun _ _ _ _ _ hA hB hAf hBf hAc hBc hA₁ hB₁ h hsame =>
      hS.sameSector_card_eq (signOf_mate hε₀ hε₁ hε₂) hA hB hAf hBf hAc hBc hA₁ hB₁ h hsame
  obtain ⟨T, c, hT, hc, hzero⟩ := exists_tileSum_eq_zero hS.noGapChord hε₀ hε₁ hε₂ hr hx
  have h := hzero f hf
  rw [sum_congr rfl fun u hu => by rw [htile u (hT u hu).1.1 ((hT u hu).2.trans hεx)],
    ← sum_mul] at h
  exact hc (by omega)

end LowDimensionalTopology.Matching.Sheet
