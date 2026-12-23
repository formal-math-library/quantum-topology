/-
Solvable surfaces where the structure of the plug is a product.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStructure
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines

/-!
# Solvable surfaces in the pages

In the pages of a plug, and outside the plug, the moving field along a surface does not move, and
the almost complex structure is a product. So the linearised equation of the surface is complex
linear there.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.spinor_eq_zero_of_isProductAt`
-/

open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

/-- **The spinor `B` along a solvable surface** vanishes where the moving field is that of the plug,
of length one, and the structure is a product in the coordinates `φ`. -/
theorem AlignedField.SolvableSurface.spinor_eq_zero_of_isProductAt
    (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) {Ω : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]}
    {d' : ℝ} {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he u R.unit Ω σ P' B' d' foot R') {p : ℝ × M} (hp : p ∈ interior Ω)
    (hpR : p.2 ∉ R.ends) {h : S → ℝ} {φ : OpenPartialHomeomorph (S × ℝ) M}
    (hφ : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) φ) (hpφ : p.2 ∈ φ.target)
    (hF : ∀ᶠ y in 𝓝 p.2, F.toExactField.IsProductAt h φ (φ.symm y) ∧
      F.field y ⬝ᵥ F.field y = 1 ∧ (∀ t, (R.field t).field y = F.field y) ∧
        ∀ i, e i y = F.frame i y) (h0 : σ p.1 p.2 = 0) : B' p.1 p.2 = 0 := by
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 hF
  refine F.toExactField.spinor_eq_zero (h := h) hφ hWo (fun q hq hqW => ?_) hS hpφ hpW ?_ hp h0
  · obtain ⟨h1, h2, -⟩ := hW _ hqW
    exact ⟨φ.left_inv hq ▸ h1, h2⟩
  · filter_upwards [continuous_snd.continuousAt.eventually (hWo.mem_nhds hpW),
      continuous_snd.continuousAt.eventually ((R.isFilled 0).isClosed.isOpen_compl.mem_nhds hpR)]
      with x hx hxR
    obtain ⟨-, h1, h2, h3⟩ := hW _ hx
    have h4 := R.isFilled x.1
    have h5 := h4.field_eq x.2 hxR
    rw [h2] at h5
    rw [h5, smul_dotProduct, dotProduct_smul, h4.dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one,
      mul_self_eq_one_iff] at h1
    exact ⟨by rw [h5, h1.resolve_right (by linarith [h4.pos x.2]), one_smul], h3⟩

end SeibergWitten.HeegaardPlug
