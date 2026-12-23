/-
Normal sections of a surface with narrow tubes.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSections
import Canon.Lemmas.SeibergWitten.VortexSurface.NarrowTubes

/-!
# Normal sections with narrow tubes

The tube about the zeros of a normal section may be so narrow that its part over a closed set is
near this set.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.hasSections_and`
-/

open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
  {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
  {Q : (σ P B : ℝ → Y → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × Y → ℝ × Y) →
    (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop}

/-- **The tube about the surface may be narrow**: over a closed set `S` it is near `S`. -/
theorem StillSet.HasSurface.hasSections_and (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hQ : N.HasSections v μ T k m m' ν V a a' σ₀ Q) {S O : Set Y} (hS : IsClosed S) (hO : IsOpen O)
    (hSO : S ⊆ O) : N.HasSections v μ T k m m' ν V a a' σ₀ fun σ P B d foot R =>
      Q σ P B d foot R ∧ ∀ t y, ‖σ t y‖ < d → (foot (t, y)).2 ∈ S → y ∈ O := by
  have hv := h.isSteady_field
  intro l
  obtain ⟨V', hVV', hV', S₀, H⟩ := hQ l
  refine ⟨V', hVV', hV', S₀, fun s hs => ?_⟩
  obtain ⟨r₀, hr₀, H⟩ := H s hs
  refine ⟨r₀, hr₀, fun r hr hr' ε hε => ?_⟩
  obtain ⟨h1, σ, P, B, d, foot, R, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H r hr hr' ε hε
  obtain ⟨d₁, hd₁, h10, h11⟩ := h8.exists_coordinate (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) hv.contMDiff hv.exists_norm_le
    h.dotProduct_self h2.contMDiff h2.exists_norm_le h2.imQ_mul
  obtain ⟨d₂, hd₂, h12⟩ := IsCurveSetting.exists_forall_mem ⟨hu, hu0, hv.contMDiff,
    h.dotProduct_self, hv.exists_norm_le, h3, h10, h11⟩ h2 hS hO hSO
  exact ⟨h1, σ, P, B, d₂, foot, R, h2, h3, h4, h5, h6, h7, h10.mono hd₂.1 hd₂.2, fun d' hd' =>
    ⟨h9 d' ⟨hd'.1, hd'.2.trans (hd₂.2.trans hd₁)⟩, fun t y hy => h12 t y (hy.trans_le hd'.2)⟩⟩

end SeibergWitten.VortexEnd
