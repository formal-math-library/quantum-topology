/-
Bounds for variations near a curve, for the linearised equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveBound
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.DualExtension

/-!
# Bounds for variations near a curve: the linearised equations

At thin vortices along a holomorphic curve the linearised Seiberg-Witten equations and the products
with finitely many modes bound a variation on a part of the curve, if the adjoint of the linearised
equation of the curve can be solved there up to combinations of the normal fields of these modes.

## Main result

* `SeibergWitten.VortexSurface.IsDualSolvable.hasCurveBound`
-/

open MeasureTheory FurtherProofs.MonopoleKnot Set SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **The linearised equation with rows** bounds variations along the curve, if its adjoint can be
solved up to combinations of the fields `q i`. -/
theorem IsDualSolvable.hasCurveBound (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {Z Z' : Set (ℝ × Y)} (hZ : Z ⊆ Z') (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω) {m : ℕ}
    {q : Fin m → ℝ → Y → ℍ[ℝ]} (hq : ∀ i, IsTestField univ (q i) ∧
      (∀ t y, imQ (v t y) * q i t y = q i t y * imQ (direction he u y)) ∧
      ∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z')
    (hg : IsProfile κ g) (hκ : 0 < κ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (h : IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot Z') (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') K δ) {ι : Type*} [Fintype ι] [IsEmpty ι]
    {G : ι → ℝ → ℝ → Y → SpinorPair} : HasCurveBound he u v κ g σ P B d foot 1 G
      (fun i ρ => unitMode he u v κ g σ d foot (q i) ρ) Z Z' K δ := by
  intro Ω₀ β f hσ hΩ hΩ' hβ hβ01 hβZ hf hf1
  choose D hD using fun k => hβ.exists_norm_le [k]
  obtain ⟨D', hD'⟩ := Finite.exists_le D
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨C₀, hC₀, hC⟩ := exists_norm_le_discMap hS.exists_norm_le
  have h0 (i : Fin m) : IsTestField Ω₀ (spread σ d foot (q i)) :=
    isTestField_spread hσ.contMDiff hσ.imQ_mul hn hn1 hS.contMDiff hS.dotProduct_self
      hS.isRetraction hC₀ hC (hq i).1.1 (K := {p : ℝ × Y | σ p.1 p.2 = 0} ∩ Z' ∩
        tsupport fun p : ℝ × Y => q i p.1 p.2)
      ((hq i).1.2.1.isCompact.inter_left ((isClosed_eq hσ.contMDiff.continuous
        continuous_const).inter hZ'.1))
      (fun p hp => hS.isNormalSection.mem_regularSet hn1 hS.dotProduct_self
        (interior_subset (hZ'.2 hp.1.2)) hp.1.1)
      (fun t y ht hy => ⟨⟨ht, (hq i).2.2 t y ht hy⟩, subset_tsupport _ hy⟩)
      fun p _ hf => hΩ' fun _ => hf.1.2
  obtain ⟨C, ρ₀, h1⟩ := (h.extend hS hZ hZ' (fun i => ⟨(hq i).1, (hq i).2.2⟩)
    hσ).exists_pathMean_smul_le hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hσ hg hκ hS.isRetraction hS.exists_norm_le hΩ
    hΩ' hK hδ (fun i => ⟨(hq i).1, h0 i, (hq i).2.1⟩) hβ.contMDiff hβ01
    ⟨D', fun t y k => (hD k t y).trans (hD' k)⟩
    (fun p hp hpβ hp' => hβZ _ hpβ (hS.isRetraction.eq_zero p hp)) hf hf1
  refine ⟨C, ρ₀, fun ρ hρ V c hV => ?_⟩
  have h2 : ‖c‖ = 0 := by rw [Subsingleton.elim c 0, norm_zero]
  have h3 := Real.sqrt_nonneg (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2)
  have h4 := h1 ρ hρ V hV
  simp only [Finset.mul_sum] at h4
  simpa [h2, unitMode, real_inner_smul_left, integral_const_mul, abs_mul, abs_of_nonneg h3,
    -WithLp.prod_inner_apply] using h4

end SeibergWitten.VortexSurface
