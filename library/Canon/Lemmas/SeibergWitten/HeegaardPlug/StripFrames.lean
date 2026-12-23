/-
The frames of normal planes on the axes of the handles, for surfaces that consist of strips.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HasStrips

/-!
# Frames of strips on the axes of the handles

On the axes of the handles the strips of all surfaces have the same frames of their normal planes.
If there is a surface that consists of strips, then these frames are not degenerate.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips.injective_frame`
-/

open Complex Manifold SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {s : FineScale w d} {K κ h : ℝ} {τ : Fin g ≃ Fin g}
  {v : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B₁ : Fin g → Set ℝ}
  {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}

/-- **The frames on the axes** are not degenerate. -/
theorem AlignedField.SolvableSurface.HasStrips.injective_frame
    (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q) (hε : ε < 1 / 2) (hμ : 0 < μ)
    (j : Fin g ⊕ Fin g) {z : ℝ}
    (hz : z ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j)) :
    Function.Injective ((s.axis o ι a b c T L j).frame H ((N.delay j + (1 - 2 * ε) * z) / μ)) := by
  have hσ : (zeroSign j : ℝ) ^ 2 = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
  set ζ := edgeCoord (zeroSign j) z with hζ'
  have hζ : (edgeCoord (zeroSign j) ζ).re = z := by rw [edgeCoord_edgeCoord hσ, ofReal_re]
  obtain ⟨i, hi⟩ : ∃ i, j = .inl i ∨ j = .inr (τ i) := by
    rcases j with i | i
    exacts [⟨i, .inl rfl⟩, ⟨τ.symm i, .inr (by simp)⟩]
  have hw := hR.isWalledStrip i
  have h0 := hz.2
  have hU : ζ ∈ {z : ℂ | z.re ∈ Ioo (edgePlaces (N.rayPlace s s.strip) (τ i) false - 2 * (4 * μ))
      (1 - (1 - edgePlaces (N.rayPlace s s.strip) i true) + 2 * (4 * μ))} := by
    have h1 := hw.left.le.trans hw.left.nonpos
    have h2 := hw.right.le.trans hw.right.nonpos
    have h3 := (hR.lt_place (τ i)).2.1
    have h4 := (hR.lt_place i).2.2.1
    simp only [edgePlaces, if_true, Bool.false_eq_true, if_false] at h1 h2 h3 h4 ⊢
    obtain rfl | rfl := hi
    · have h5 : ζ.re = 1 - z := by simp [hζ', edgeCoord, zeroSign]; ring
      change ζ.re ∈ Ioo _ _
      rw [h5]
      exact ⟨by linarith, by linarith [hz.1]⟩
    · have h5 : ζ.re = z := by simp [hζ', edgeCoord, zeroSign]
      change ζ.re ∈ Ioo _ _
      rw [h5]
      exact ⟨by linarith [hz.1], by linarith⟩
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have h1 := (hR.followsAxis i j hi ζ (by rw [hζ]; linarith [hz.1])
    ((AlignedField.neckTime_nonpos_iff hμ hε).2 (hζ ▸ hz.2))).2.2.2
  obtain ⟨u', hu'⟩ : ∃ u' : ℂ, u' = j.elim (fun _ => v i) fun _ => 1 := ⟨_, rfl⟩
  have hu : u' ≠ 0 := by
    rw [hu']
    obtain rfl | rfl := hi
    exacts [hR.ne_zero i, one_ne_zero]
  rw [← hu'] at h1
  have h2 := h1 (u'⁻¹ * (μ * y))
  have h3 := h1 0
  have h4 : ((μ⁻¹ : ℝ) : ℂ) * (u' * (u'⁻¹ * (μ * y))) = y := by
    rw [mul_inv_cancel_left₀ hu, ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hμ.ne')]
  rw [AlignedField.neckTime, hζ] at h2 h3
  simp only [h4, hy, mul_zero, map_zero] at h2 h3
  have h5 := injective_tangentVector N.isFrame (h2.trans h3.symm)
  have h6 : tangentVector e (F₁ i ζ) 0 = 0 := by
    simp only [tangentVector, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
      Quaternion.imK_zero, zero_smul, add_zero]
    rfl
  have h7 := (hw.isSurfaceChart.norm_le ζ hU 0 (u'⁻¹ * (μ * y)) 0
    ((mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F₁ i) ζ).map_zero.trans h6.symm)).1
  rw [zero_add, h5, norm_zero, mul_zero, norm_le_zero_iff, Prod.mk_eq_zero] at h7
  simpa [hu, hμ.ne'] using h7.2

end SeibergWitten.HeegaardPlug
