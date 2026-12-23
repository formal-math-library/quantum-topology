/-
The curves over the rays of the handles in the exchange of two lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayCurves

/-!
# Exchanged rays

Near the rays of the handles the holomorphic curves in a plug are all the same, and the angle of the
exchange is the same on the curve and on the wide strip.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsRayCurve.exchangeAngle_eq`
-/

open Complex Manifold SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {X : WideCurve M g}

/-- **The angle of the exchange on the curve is that on the wide strip.** -/
theorem AlignedField.IsRayCurve.exchangeAngle_eq (h : N.IsRayCurve s Z he u X)
    (hN : N.IsExchangeScale s Z) {t : ℝ} {y : M} (h0 : X.σ t y = 0) {i : Fin g}
    (hi : X.π (t, y) ∈ stripPart Z.r ∅ Z.q' i)
    (hL : ∃ b, X.L (t, y) (.single i b) ≠ 0 ∨ X.L' (t, y) (.single i b) ≠ 0) :
    N.exchangeAngle s y =
      s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) (X.π (t, y)).re := by
  have hk : 0 < (1 - 2 * ε) / μ := div_pos (by linarith [hN.ε_mem.2]) hN.μ_pos
  have h1 := s.nine_le_room
  have hs : s.strip = s.start + 5 * s.room / 8 := rfl
  obtain ⟨e, r, hr, rfl⟩ | ⟨h2, h3⟩ := h.cases h0 hi hL
  · rw [(h.ray i e hr t).2.1, N.exchangeAngle_axis s (edgeHandle i e)
      ⟨by linarith [hr.1, hN.ε_mem.1, s.hasLongRay.one_le],
        hr.2.trans_le hN.right_add_le⟩, ← s.stripAngle_axis hk hN.room_le hr.2.le e, edgePlaces,
      hN.rayPlace_eq _ hr.2.le, hN.rayPlace_eq _ hr.2.le]
  · rw [N.exchangeAngle_eq s h2, FineScale.stripAngle, s.exchangePart_eq_zero,
      s.exchangePart_eq_zero, sub_zero, sub_zero, mul_one]
    · have h4 := h3.2
      rw [edgePlaces, if_pos rfl, hN.rayPlace_eq _ (by linarith)] at h4
      have h5 : s.right + 3 / 4 * s.room - s.right ≤
          (1 - (X.π (t, y)).re - N.barrierPlace s) * ((1 - 2 * ε) / μ) := by
        rw [← div_le_iff₀ hk]
        linarith
      linarith
    · have h4 := h3.1
      rw [edgePlaces, if_neg (by simp), hN.rayPlace_eq _ (by linarith)] at h4
      have h5 : s.right + 3 / 4 * s.room - s.right ≤
          ((X.π (t, y)).re - N.barrierPlace s) * ((1 - 2 * ε) / μ) := by
        rw [← div_le_iff₀ hk]
        linarith
      linarith

end SeibergWitten.HeegaardPlug
