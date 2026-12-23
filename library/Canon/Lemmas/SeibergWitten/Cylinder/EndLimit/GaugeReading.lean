/-
Gauge images on necks: smoothness, conjugation by phases and readings.
-/
import Canon.Lemmas.SeibergWitten.Compactness.SmoothCoulomb
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.NeckChart
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Reading

/-!
# Gauge images on necks

Gauge images by functions of modulus one on an open set are smooth there.  Conjugating a gauge
image by a phase is the image by the product.  Along the coordinates of a neck the image in the
stretched frame is read as the image by the composition.

## Main results

* `SeibergWitten.contMDiffOn_gaugeField`: smoothness.
* `SeibergWitten.Cylinder.conjugate_gaugeField`: conjugation by a phase.
* `SeibergWitten.Cylinder.IsNeckCoordinates.flatReading_gaugeField`: the reading.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- A gauge image only sees the germ of the map. -/
theorem gaugeField_congr {g g' : M → ℂ} {x : M} (h : g =ᶠ[𝓝 x] g')
    (c : M → C₇) : gaugeField he u g c x = gaugeField he u g' c x := by
  have hd : ∀ i, frameDeriv e i g x = frameDeriv e i g' x := fun i => by
    unfold frameDeriv
    rw [h.mfderiv_eq]
    rfl
  simp only [gaugeField, h.eq_of_nhds, hd]

/-- **Gauge images by functions of modulus one on an open set** are smooth there. -/
theorem contMDiffOn_gaugeField (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {g : M → ℂ} {O : Set M} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x ∈ O, ‖g x‖ = 1)
    {v : M → C₇} (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v) :
    ContMDiffOn I 𝓘(ℝ, C₇) ∞ (gaugeField he u g v) O :=
  (contMDiff_conjGaugeImage he hu hg hv).contMDiffOn.congr fun x hx => by
    simp only [gaugeField, Complex.inv_eq_conj (h1 x hx)]

namespace Cylinder

/-- **Conjugation of a gauge image by a phase** is the image by the product. -/
theorem conjugate_gaugeField
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {g γ : M → ℂ} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (hγ : MDifferentiableAt I 𝓘(ℝ, ℂ) γ x)
    (hg1 : g x ≠ 0) (h1 : ∀ᶠ y in 𝓝 x, ‖γ y‖ = 1) {q : M → ℍ[ℝ]}
    (hq : q =ᶠ[𝓝 x] fun y => spinorSMul (direction he u y) (γ y)⁻¹ 1) (v : M → C₇) :
    ((gaugeField he u g v x).1 * q x, (gaugeField he u g v x).2 + conjugationForm he u q x) =
      gaugeField he u (fun y => g y * γ y) v x := by
  have hγ0 : γ x ≠ 0 := fun h => by simpa [h] using h1.self_of_nhds
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [gaugeField, hq.eq_of_nhds]
    rw [← spinorSMul_eq_mul_one, spinorSMul_spinorSMul (by
      have := hn x
      simp only [dotProduct, Fin.sum_univ_three] at this
      linarith [sq (direction he u x 0), sq (direction he u x 1), sq (direction he u x 2)]),
      mul_inv]
  · simp only [gaugeField, Pi.add_apply, conjugationForm_phase hdir hn hγ h1 hq i,
      frameDeriv_fun_mul e i hg hγ]
    rw [show (g x * γ x)⁻¹ * (g x * frameDeriv e i γ x + frameDeriv e i g x * γ x) =
      (γ x)⁻¹ * frameDeriv e i γ x + (g x)⁻¹ * frameDeriv e i g x by field_simp, Complex.add_im]
    ring

/-- **The reading of a gauge image** along coordinates of a neck. -/
theorem IsNeckCoordinates.flatReading_gaugeField [FiniteDimensional ℝ E] {U V : Set M} {τ : M → ℝ}
    {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)} {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hΦ : IsNeckCoordinates he u U τ Φ L A) (hU : IsCollar he u V τ) (hUV : U ⊆ V) {n : ℝ}
    {y : Fin 3 → ℝ} (hy : y ∈ slab (neckLength n)) {g : M → ℂ}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g (neckChart Φ n y)) (c : M → C₇) :
    flatReading he u (gaugeField (hU.isLocalFrameOn_stretchFrame
        (isNeckProfile_cappedProfile n)) u g c) (neckChart Φ n y) =
      gaugedFlat (fun z => g (neckChart Φ n z))
        (fun z => flatReading he u c (neckChart Φ n z)) y := by
  have hdir := hU.direction_stretchFrame (isNeckProfile_cappedProfile n)
  have hread : ∀ p : M → C₇, flatReading (hU.isLocalFrameOn_stretchFrame
      (isNeckProfile_cappedProfile n)) u p = flatReading he u p := fun p => funext fun x => by
    simp only [flatReading, hdir]
  simp only [← hread]
  exact (hU.isRotatedFlatRegion_stretchFrame (isNeckProfile_cappedProfile n)).flatReading_gaugeField
    (((hΦ.isTorusCollar_neckChart n).contMDiffAt hy).mdifferentiableAt (by simp))
    (hUV (hΦ.neckChart_mem hy).1) (fun k => hΦ.mfderiv_neckChart hU hUV hy k) hg c

end Cylinder

end SeibergWitten

end
