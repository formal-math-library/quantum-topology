/-
Clocks for the pages outside a plug.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Curves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneClocks

/-!
# Clocks for the pages outside a plug

Means of the curvature measure the complex time of the pages near the middle of a disc that crosses
them.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.PageDisc.Clocks`: such clocks.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.PageDisc.nonempty_clocks`
-/

open Complex Filter Manifold MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot
open SeibergWitten.DiscSurface SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}

/-- Three clocks for the pages near the middle of the disc `X`, with supports in `O`. The first two
measure the complex time of these pages, and their densities are complex linear. The third one has
values between zero and one. It is one for the pages very near the middle, and zero for all pages
that are not near the middle. -/
structure PlugField.PageDisc.Clocks (X : F.PageDisc) (O : Set (ℝ × M)) where
  /-- The weights in the time. -/
  weight : Fin 3 → Weight
  /-- The factors of the one-forms. -/
  factor : Fin 3 → M → ℝ
  /-- The function whose derivative is in the one-forms. -/
  primitive : M → ℝ
  /-- The greatest distance from the middle that the clocks measure. -/
  size : ℝ
  size_mem : size ∈ Ioo 0 1
  contMDiff_factor (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (factor i)
  contMDiff_primitive : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ primitive
  prod_subset (i : Fin 3) : tsupport (weight i).1 ×ˢ tsupport (factor i) ⊆ O
  isPlaneTest (i : Fin 3) :
    IsPlaneTest univ (clockDensity (F.planeMap X.time) (weight i).1 (factor i) primitive)
  density_one_eq (z : ℂ) : clockDensity (F.planeMap X.time) (weight 1).1 (factor 1) primitive z =
    I * clockDensity (F.planeMap X.time) (weight 0).1 (factor 0) primitive z
  linearIndependent : LinearIndependent ℝ fun i : Fin 2 => ∫ z,
    clockDensity (F.planeMap X.time) (weight i.castSucc).1 (factor i.castSucc) primitive z
  planeIntegral_eq {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {σ : ℂ} :
    σ.im ∈ Ioo (5 / 2) (T + 1 / 2) →
      let V (i : Fin 3) σ :=
        -F.planeIntegral he (fun t y => (weight i).1 t • gradientForm e (factor i) primitive y, 0) σ
      V 2 σ ∈ Icc 0 1 ∧ (V 2 σ ≠ 0 → ‖σ - X.time‖ < size) ∧
        (‖σ - X.time‖ ≤ size / 8 → V 2 σ = 1) ∧
          (‖σ - X.time‖ ≤ size → V 0 σ - V 0 X.time = (σ - X.time).re ∧
            V 1 σ - V 1 X.time = (σ - X.time).im)

/-- **Clocks for the pages** near the middle of a disc. -/
theorem PlugField.PageDisc.nonempty_clocks [T2Space M] (hT : 6 < T) (X : F.PageDisc)
    {O : Set (ℝ × M)} (hO : O ∈ 𝓝 ((0 : ℝ), X.point 0)) : Nonempty (X.Clocks O) := by
  have hX : X.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X.im_time]
    constructor <;> linarith
  have h0 : ((0 : ℝ), X.point 0) = F.backMap (2 + I * X.time, X.place 0) := by
    rw [← F.planeMap_zero, ← X.planeMap_eq (z := 0) (by simpa using X.radius_pos.le), zero_re]
  obtain ⟨w, G, k, ε, hε, hwG, hk, htest, h1, h2, hV⟩ :=
    F.exists_clocks hX hT X.fderiv_ne_zero (h0 ▸ hO)
  refine ⟨⟨fun i => ⟨w i, (hwG i).1, (hwG i).2.1⟩, G, k, ε, hε, fun i => (hwG i).2.2.1, hk,
    fun i => (hwG i).2.2.2, htest, h2, ?_, fun he _ hσ => hV he _ hσ⟩⟩
  have h3 : (fun i : Fin 2 =>
      ∫ z, clockDensity (F.planeMap X.time) (w i.castSucc) (G i.castSucc) k z) = basisOneI :=
    funext fun i => by
    fin_cases i
    · exact h1.trans (by simp)
    · exact (integral_congr_ae (.of_forall h2)).trans (by rw [integral_const_mul, h1]; simp)
  exact h3 ▸ basisOneI.linearIndependent

end SeibergWitten.HeegaardPlug
