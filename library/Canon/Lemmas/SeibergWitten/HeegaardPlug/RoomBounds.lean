/-
Surfaces with room for a barrier near the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeAngle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom

/-!
# Moving fields near the rays of the handles

If a surface has room for the barriers of a scale, then its field does not move near the rays of the
handles, and its section is explicit there. So nothing moves where two copies are exchanged, and the
section is not small off the rays.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.field_eq`: the field.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.exists_le_norm`: the section.
-/

open Metric FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {s : FineScale w d} (hR : R.HasRoom s)

include hR

/-- **Where something is exchanged** nothing moves. -/
theorem field_eq {y : M} (hy : Real.cos (N.exchangeAngle s y) ≠ 0) (t : ℝ) :
    (R.field t).field y = N.field y := by
  have h1 : N.coreFunction (fun _ => s.exchangeBox) y ≠ 0 := fun h => hy <| by
    rw [exchangeAngle, h, sub_zero, mul_one, Real.cos_pi_div_two]
  have h2 : ∃ j, y ∈ (N.handle j).target := by
    by_contra! h2
    exact h1 (N.coreFunction_eq_zero h2)
  obtain ⟨j, h2⟩ := h2
  have h3 := (N.handle j).map_target h2
  rw [← (N.handle j).right_inv h2] at h1 ⊢
  generalize (N.handle j).symm y = p at h1 h3 ⊢
  rw [N.coreFunction_handle ((N.isScaled j).source_eq ▸ h3)] at h1
  obtain ⟨h4, h5⟩ := s.mem_of_mem_tsupport (subset_tsupport _ h1)
  have h6 := (hR.eventually_eq j (⟨p 0, p 1⟩, p 2) ⟨by linarith [h4.1], by linarith [h4.2]⟩
    (h5.trans (by norm_num))).self_of_nhds.1 t
  rwa [show spacePoint (⟨p 0, p 1⟩, p 2) = p by ext k; fin_cases k <;> rfl] at h6

/-- **Off the rays the section of the surface is not small**, except where nothing moves. -/
theorem exists_le_norm (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hn₀ : ∀ j, ∃ n₀, ∀ y ∈ (N.handle j).target, direction he u y = n₀) (hμ : 0 < μ)
    (hB : s.right + s.room ≤ B) (hH : s.handle.IsRaised H s.left s.right)
    (hw : 1 / 4 < s.handle.tubeWidth) {r : ℝ} (hr : 0 < r) : ∃ c > 0, ∀ j,
    ∀ p : EuclideanSpace ℝ (Fin 3), p 0 ∈ Icc (-1 / 2) (s.right + 3 / 4 * s.room + 1 / 4) →
      p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 16 → (p 0 ≤ -r ∨ r ^ 2 ≤ p 1 ^ 2 + p 2 ^ 2) → ∀ t,
        c ≤ ‖R.σ t (N.handle j p)‖ ∨ N.handle j p ∈ R.still.carrier := by
  obtain ⟨c, hc, h1⟩ := exists_le_norm_axisSection hn hn₀ hB hH hw hr
  refine ⟨2 * μ * c, by positivity, fun j p hp hp' hp'' t => ?_⟩
  by_cases h2 : N.handle j p ∈ R.ends
  · exact .inr (interior_subset (R.hasSurface.subset_interior h2))
  left
  have h3 := (hR.eventually_eq j (⟨p 0, p 1⟩, p 2) ⟨hp.1, by linarith [hp.2]⟩
    hp').self_of_nhds.2.1
  rw [show spacePoint (⟨p 0, p 1⟩, p 2) = p by ext k; fin_cases k <;> rfl] at h3
  rw [h3 h2, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (h1 j p hp hp' hp'') (by positivity)

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom
