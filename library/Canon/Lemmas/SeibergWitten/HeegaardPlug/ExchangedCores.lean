/-
Two lines of a plug are one where the fields in the handles are exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange

/-!
# Exchanged lines of a plug

Two lines in a plug which exchange the fields in the handles are one there: in the cores of the
handles they have the same frames, pairs and curves, and the strips have the same walls.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.areExchanged`: where two lines in a plug are
  exchanged, they are one.
-/

open Filter Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {f : ℂ → ℝ} {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : M) → TangentSpace (𝓡 3) y}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Frames that are those of the handles in two cores are identified there. -/
theorem AlignedField.isFrameIdentification_core (hμ : μ ≠ 0) {r : ℝ} (hr : r ≤ B)
    {i j : Fin g ⊕ Fin g} (hi : ∀ y ∈ (N.core r i).target, ∀ k, e k y = N.frame k y)
    (hj : ∀ y ∈ (N.core r j).target, ∀ k, e' k y = N.frame k y) :
    IsFrameIdentification e e' ((N.core r i).symm.trans (N.core r j)) := by
  have h0 {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {j : Fin g ⊕ Fin g}
      (hf : ∀ y ∈ (N.core r j).target, ∀ k, f k y = N.frame k y) {p : EuclideanSpace ℝ (Fin 3)}
      (hp : p ∈ ball 0 r) : frameMatrix N.isFrame f (N.handle j p) = 1 := by
    have h1 : N.handle j p ∈ (N.core r j).target :=
      (N.core r j).map_source ((N.source_core hr j).symm ▸ hp)
    rw [← frameMatrix_self N.isFrame (N.handle j p)]
    ext k l
    exact congrArg (N.isFrame.coeff l (N.handle j p)) (hf _ h1 k)
  have h1 := N.isFrameIdentification_exchange hμ (i := i) (h := j) (r := r) (e := e) (e' := e')
    fun p hp => (h0 hi hp).trans (h0 hj hp).symm
  have h2 : (N.core r i).symm.trans (N.core r j) = N.exchange i j r := by
    refine OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) (ext fun x => ?_)
    refine and_congr_right fun hx => ?_
    have h3 := (N.core r i).map_target hx
    rw [N.source_core hr] at h3
    exact iff_of_true ((N.source_core hr j).ge h3)
      ((N.isScaled j).source_eq.ge (ball_subset_ball hr h3))
  exact h2 ▸ h1

namespace AlignedField.PlugLine

variable {Λ : N.PlugLine s Z f he u} {Λ' : N.PlugLine s Z f he' u'}
  {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}

/-- **Where two lines in a plug are exchanged, they are one.** -/
theorem areExchanged (hN : N.IsExchangeScale s Z) (hΛ : Λ.AgreesWith Λ' m)
    (h₁ : Λ.AgreesWith Λ' 1) :
    (Λ.copy Λ' m (-1)).AreExchanged Z (Λ'.copy Λ m.transpose 1) where
  mixed_iff s i j := Iff.rfl
  unit_eq := rfl
  q'_eq {x i j} h := by
    have h1 (j : Fin g ⊕ Fin g) := hN.rayPlace_eq j (r := s.strip) (by
      rw [FineScale.strip]
      linarith [s.hasLongRay.add_le, s.hasLongRay.lt, s.room_pos])
    rw [hN.isStripSize.q'_eq]
    simp only [edgePlaces, h1]
  strip_eq x := ⟨by change 1 * _ = -(-1 * _); ring, by change 1 * _ = -(-1 * _); ring⟩
  source_eq i j x x' :=
    (N.source_core hN.right_add_le _).trans (N.source_core hN.right_add_le _).symm
  isFrameIdentification {i j x} h :=
    isFrameIdentification_core hN.μ_pos.ne' hN.right_add_le (Λ'.frame_eq _) (Λ.frame_eq _)
  eq {i j x} h {p} hp := by
    have h0 (j : Fin g ⊕ Fin g) : N.handle j p ∈ (N.core (s.right + s.room) j).target :=
      (N.core (s.right + s.room) j).map_source
        (((N.source_core hN.right_add_le _).trans (N.source_core hN.right_add_le _).symm).le hp)
    replace hp : p ∈ ball 0 (s.right + s.room) := (N.source_core hN.right_add_le _).le hp
    have hp' := ball_subset_ball hN.right_add_le hp
    have h1 : N.exchangeAngle s (N.handle (edgeHandle j x) p) =
        N.exchangeAngle s (N.handle (edgeHandle i x) p) :=
      (N.exchangeAngle_handle s _ hp').trans (N.exchangeAngle_handle s _ hp').symm
    refine ⟨hΛ.direction_eq h hp, ?_, ?_, ?_, fun hc ρ t => ?_⟩
    · change 1 * Real.cos (N.exchangeAngle s (N.handle (edgeHandle j x) p)) =
        -(-1 * Real.cos (N.exchangeAngle s (N.handle (edgeHandle i x) p)))
      rw [h1]
      ring
    · change 1 * Real.sin (N.exchangeAngle s (N.handle (edgeHandle j x) p)) =
        -(-1 * Real.sin (N.exchangeAngle s (N.handle (edgeHandle i x) p)))
      rw [h1]
      ring
    · change N.exchangeUnit Λ'.base.field (N.handle (edgeHandle j x) p) =
        N.exchangeUnit Λ.base.field (N.handle (edgeHandle i x) p)
      have h2 : zeroSign (edgeHandle j x) = zeroSign (edgeHandle i x) := by cases x <;> rfl
      have h3 := exchangeUnit_handle (N := N) h2 hp'
      rw [exchangeUnit, exchangeUnit] at h3 ⊢
      rwa [Λ'.base_eq (h0 _), Λ.base_eq (h0 _)]
    · replace hc : Real.cos (N.exchangeAngle s (N.handle (edgeHandle i x) p)) ≠ 0 :=
        right_ne_zero_of_mul hc
      have h2 := hΛ.pair_eq h hp hc ρ t
      have h3 := h₁.pair_eq (i := edgeHandle i x) (j := edgeHandle i x) (by simp) hp hc ρ t
      have h4 := h₁.pair_eq (i := edgeHandle j x) (j := edgeHandle j x) (by simp) hp (h1 ▸ hc) ρ t
      exact ⟨h3.1.trans h2.1.symm, h3.2.trans h2.2.symm, h4.1.symm.trans h2.1,
        h4.2.symm.trans h2.2⟩
  curve_eq {i j x} h {p} hp hc t hσ := by
    replace hp : p ∈ ball 0 (s.right + s.room) := (N.source_core hN.right_add_le _).le hp
    obtain ⟨h1, h2, t₀, p₀, hp₀, h3⟩ :=
      curve_eq_of_isOverStrip hN hΛ h hp (right_ne_zero_of_mul hc) t hσ
    exact ⟨h2, h1, t₀, p₀, (N.source_core hN.right_add_le _).ge hp₀, h3⟩
  wall_eq {i j x} hx h t :=
    Λ.isRayCurve.wall_eq_wall Λ'.isRayCurve hN (right_ne_zero_of_mul hx) i j t

end AlignedField.PlugLine

end SeibergWitten.HeegaardPlug
