/-
Given sections that do not move.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenSection

/-!
# Given sections at rest

A normal section that is given near a closed set does not move on this set. Near a surface that does
not move, it may be replaced by a section that does not move anywhere.

## Main result

* `SeibergWitten.VortexEnd.StillSet.IsGivenSection.freeze`
-/

open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {T : ι → LinearTube e}
  {K K' : Set Y} {v : Y → Fin 3 → ℝ} {s : Y → ℍ[ℝ]} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : Y → Y}
  {R : Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **A given section may be at rest** near a surface that does not move. -/
theorem StillSet.IsGivenSection.freeze
    (h : N.IsGivenSection (fun _ => v) T (fun _ => s) K K' σ P B foot R)
    (hK : ∀ᶠ y in 𝓝ˢ K', ∀ t, σ t y = σ 0 y ∧ P t y = P 0 y ∧ B t y = B 0 y) :
    N.IsGivenSection (fun _ => v) T (fun _ => s) K K' (fun _ => σ 0) (fun _ => P 0) (fun _ => B 0)
      foot R := by
  have h0 {f : ℝ → Y → ℍ[ℝ]}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f 0) :=
    hf.comp (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
  have hn := h.isNormalSection
  have hσ := h0 hn.contMDiff
  have hP := h0 hn.contMDiff_form
  have hB := h0 hn.contMDiff_spinor
  have h1 (t : ℝ) {y : Y} (hy : y ∈ K') :
      ∀ᶠ p : ℝ × Y in 𝓝 (t, y), σ 0 p.2 = σ p.1 p.2 := by
    filter_upwards [continuousAt_snd.eventually (eventually_nhdsSet_iff_forall.1 hK y hy)] with p hp
    exact (hp p.1).1.symm
  have h2 {y : Y} (hy : y ∈ K') := (eventually_nhdsSet_iff_forall.1 hK y hy).self_of_nhds
  have h3 (t : ℝ) {y : Y} (hy : y ∈ K') (w : ℍ[ℝ]) :
      normalVector e (fun _ => σ 0) t y w = normalVector e σ t y w := by
    simp only [normalVector, VortexSurface.pathDeriv_congr (f := fun _ => σ 0) (h1 t hy)]
  exact {
    h with
    isSteady := fun j => by
      fin_cases j
      exacts [.const he hσ, .const he hP, .const he hB]
    isNormalSection := {
      contMDiff := hσ.comp contMDiff_snd
      contMDiff_form := hP.comp contMDiff_snd
      contMDiff_spinor := hB.comp contMDiff_snd
      exists_norm_le := fun l => by
        obtain ⟨C₁, k1⟩ := (IsSteady.const he hσ).toHasBoundedDerivs.exists_norm_le l
        obtain ⟨C₂, k2⟩ := (IsSteady.const he hP).toHasBoundedDerivs.exists_norm_le l
        obtain ⟨C₃, k3⟩ := (IsSteady.const he hB).toHasBoundedDerivs.exists_norm_le l
        exact ⟨max C₁ (max C₂ C₃), fun t y => ⟨(k1 t y).trans (le_max_left _ _),
          (k2 t y).trans ((le_max_left _ _).trans (le_max_right _ _)),
          (k3 t y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
      imQ_mul := fun _ => hn.imQ_mul 0
      imQ_mul_spinor := fun _ => hn.imQ_mul_spinor 0
      exists_pathDirac_le := by
        obtain ⟨C, hC⟩ := hn.exists_pathDirac_le
        refine ⟨C, fun t y hy => ?_⟩
        have h4 := hC t y hy
        have h5 : pathGradient e (fun _ z => ‖σ 0 z‖ ^ 2) t y =
            pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y := by
          simp only [pathGradient, VortexSurface.pathDeriv_congr (f := fun _ z => ‖σ 0 z‖ ^ 2)
            (g := fun s z => ‖σ s z‖ ^ 2) ((h1 t hy).mono fun p hp => by rw [hp])]
        rwa [pathDirac_congr (P := fun _ => P 0) (φ := fun _ => σ 0) (h2 hy t).2.1.symm (h1 t hy),
          h5, ← (h2 hy t).2.2, ← (h2 hy t).1]
      exists_normalVector_le := by
        obtain ⟨C, hC⟩ := hn.exists_normalVector_le
        refine ⟨C, fun t y hy w hw => ?_⟩
        have h4 := hC t y hy w hw
        rwa [h3 t hy, ← (h2 hy t).1] }
    exists_smul := by
      obtain ⟨c, C, hc, h4⟩ := h.exists_smul
      exact ⟨c, C, hc, h4.mono fun y hy _ => hy 0⟩
    eventually_eq := fun j p hp hpK => (h.eventually_eq j p hp hpK).mono fun y hy _ => hy 0
    eq_zero_time := fun _ _ _ => rfl
    apply_normalVector := fun y hy h0 w => by
      rw [h3 0 (interior_subset hy)]
      exact h.apply_normalVector y hy h0 w }

end SeibergWitten.VortexEnd
