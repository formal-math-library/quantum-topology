/-
The strips of a surface are far from the zeros of the field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HasStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceStrips
import Canon.Lemmas.SeibergWitten.VortexEnd.StripSheetParts

/-!
# Strips far from the zeros

A surface of solutions may consist of strips between two handles. Their pages and sheets are far
from the zeros of the field, where nothing moves.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips.hasStripParts`
-/

open Complex Metric SeibergWitten.VortexEnd SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {s : FineScale w d}

/-- **The strips are far from the still set.** -/
theorem AlignedField.SolvableSurface.HasStrips.hasStripParts {K κ h : ℝ} {τ : Fin g ≃ Fin g}
    {v : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B₁ : Fin g → Set ℝ}
    {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ} {a' : Fin g → Bool → ℂ}
    {k₁ k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n' : Fin g → ℂ → ℂ} {S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
    {σ : ℝ → M → ℍ[ℝ]} {Z : StripSize g} {W : Set M} {S' r' : ℝ} {π₀ : ℝ × M → ℂ}
    (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q) (hroom : R.HasRoom s) (hs : 156 ≤ s.room)
    (hμ : 0 < μ) (hwind : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hZ : N.IsStripSize s Z) (hℓ : Z.ℓ ≤ 1 / 8) (hW : IsOpen W) (hNW : R.still.carrier ⊆ W)
    (hWs : ∀ p ∈ R.surface, p.2 ∈ W → ∃ j, ∃ r ∈ Icc 0 (s.start + s.room / 2 + 3 / 2),
      N.handle j (spacePoint (r, 0)) = p.2) (hr' : 2 * r' ≤ R.radius)
    (hπ : ∀ y, (π₀ y).re ∈ Icc 0 1 → ∃ i, F₁ i (π₀ y) = y) :
    R.still.HasStripParts R.cutoff (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m) ∅
      W S' r' σ Z.r (4 * Z.ℓ) ∅ Z.q Z.q' π₀ (stripSheets τ a' F₁ k₁ k' n' S₂) := by
  rw [hZ.r_eq, hZ.q_eq, hZ.q'_eq]
  refine R.still.hasStripParts_stripSheets hW hNW (by positivity) (by linarith) (fun i => ?_)
    (fun i => ?_) hπ (fun i z hz => ?_) fun i z hz j => image_eq_zero_of_notMem_tsupport fun h =>
      hR.notMem_handle i z hz j (image_mono (closedBall_subset_closedBall (by
        linarith [s.hasLongRay.add_le, s.hasLongRay.lt])) (hroom.tsupport_cutoff_subset hμ j h))
  · obtain ⟨h1, h2, h3, h4⟩ := hR.lt_place i
    exact ⟨h1.trans_le h2, h3.trans_lt h4⟩
  · have h1 := (hR.isWalledStrip (τ.symm i)).left
    have h2 := (hR.isWalledStrip i).right
    rw [τ.apply_symm_apply] at h1
    exact ⟨h1.le.trans h1.nonpos, by linarith [h2.le, h2.nonpos]⟩
  · obtain ⟨h1, -, h2, h3⟩ := hR.mem_surface i z ⟨by
      simp only [edgePlaces, Bool.false_eq_true, if_false] at hz
      linarith [hz.1], by
      simp only [edgePlaces, if_true] at hz
      linarith [hz.2]⟩
    have h4 {x : ℝ} (hx : x ≤ R.radius) : (F₁ i z).2 ∉ R.tube.image x := fun h4 => by
      have h5 := hwind _ (image_mono (fun _ hp => lt_of_lt_of_le hp (hx.trans R.radius_le)) h4)
      rw [h2] at h5
      norm_num at h5
    have h5 : 2 / 3 * R.tube.radius ≤ R.radius := by
      change 2 / 3 * R.radius ≤ R.radius
      linarith [R.radius_pos]
    refine ⟨fun _ => ⟨fun _ => h4 hr', fun _ _ => h4 h5, fun _ _ => h4 h5⟩, fun h6 => ?_,
      notMem_empty _⟩
    obtain ⟨j, r, hr, h7⟩ := hWs _ h1 h6
    exact h3 j ⟨_, mem_closedBall_zero_iff.2 (le_of_sq_le_sq (by
      simpa [norm_spacePoint_sq] using pow_le_pow_left₀ hr.1 hr.2 2) (hr.1.trans hr.2)), h7⟩

end SeibergWitten.HeegaardPlug
