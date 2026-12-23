/-
The walls of the strips of slides over the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripRays

/-!
# Walls over the rays

Between the barrier of a handle and the place where the strips end, they run along the ray of the
handle. There their walls are high, and they do not depend on the time.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips.wall_eq`: **the walls over the
  rays.**
-/

open Complex Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The numbers of the walls over the rays of the handles. -/
private theorem wall_ray {s : FineScale w d} (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d)
    (hH : s.handle.IsRaised H s.left s.right) (hμ : 0 < μ) (hε : ε ≤ 1 / 4) (j : Fin g ⊕ Fin g)
    {z : ℂ} (hz : (edgeCoord (zeroSign j) z).re ≤ N.rayPlace s (s.right + 3 * s.room / 4) j) :
    let Γ := s.axis o ι a b c T L j
    let t := N.neckTime j z
    t ≤ 0 ∧ (4 * μ)⁻¹ ≤ (1 - 2 * ε) / μ * Γ.mass H t ∧ Γ.shear H t = 0 := by
  intro Γ t
  have h1 := s.hasLongRay.add_le_tubeLength
  have hA := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
  obtain ⟨h2, h3⟩ := s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L)
    hs hw hd (r := s.right + 3 * s.room / 4) (by linarith) j
  have h4 : t ≤ Function.invFun Γ.point (s.right + 3 * s.room / 4) := by
    rw [AlignedField.rayPlace, AlignedField.axisPlace, le_div_iff₀ (by linarith)] at hz
    exact (div_le_iff₀' hμ).2 (by linarith)
  have h5 : Γ.point t ≤ s.right + 3 * s.room / 4 := (hA.strictMono.monotone h4).trans_eq h2
  obtain ⟨h6, h7, -⟩ := hA.ray (hH.mono (by
    rw [FineScale.strip]
    linarith [s.hasLongRay.add_le]) le_rfl) t (h5.trans (by linarith))
  refine ⟨h4.trans h3, ?_, h7⟩
  have h8 := (s.hasLongRay.rate_eq_of_le (Γ.point t) (by linarith)).ge.trans (hH.rate_le _)
  rw [h6, mul_inv, ← div_eq_mul_inv, div_mul_eq_mul_div]
  gcongr
  nlinarith

variable [MeasurableSpace M] [BorelSpace M] {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {s : FineScale w d} {K κ h : ℝ} {τ : Fin g ≃ Fin g}
  {v : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B₁ : Fin g → Set ℝ}
  {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}

/-- **The walls over the rays** of the handles do not depend on the time, and they are high. -/
theorem AlignedField.SolvableSurface.HasStrips.wall_eq
    (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q) (hs : 156 ≤ s.room) (hw : 0 < w)
    (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right) (hμ : 0 < μ) (hε : ε ≤ 1 / 4) {i : Fin g}
    {j : Fin g ⊕ Fin g} (hj : j = .inl i ∨ j = .inr (τ i)) {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈
      Icc (N.rayPlace s s.strip j) (N.rayPlace s (s.right + 3 * s.room / 4) j)) :
    m₁ i z = m₁ i z.re ∧ (4 * μ)⁻¹ ≤ m₁ i z ∧ c₁ i z = 0 := by
  have h1 : (edgeCoord (zeroSign j) z.re).re = (edgeCoord (zeroSign j) z).re := by simp [edgeCoord]
  have h2 : N.neckTime j z.re = N.neckTime j z := by simp only [AlignedField.neckTime, h1]
  have h3 := hR.followsAxis i j hj
  obtain ⟨h4, h5, h6⟩ := wall_ray hs hw hd hH hμ hε j hz.2
  obtain ⟨-, h7, h8, -⟩ := h3 z (by linarith [hz.1]) h4
  refine ⟨?_, h7 ▸ h5, by rw [h8, h6, mul_zero, mul_zero]⟩
  rw [h7, (h3 z.re (by rw [h1]; linarith [hz.1]) (h2 ▸ h4)).2.1, h2]

end SeibergWitten.HeegaardPlug
