/-
Regular fibres of maps to the circle on 3-manifolds.
-/
import Canon.Lemmas.CircleFibration.AngularSpeed
import Canon.Lemmas.Bordism.CompactSurface
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.MarkedSurfaceOfLevel

/-!
# Regular fibres of maps to the circle

A regular fibre of a smooth map to the circle on a compact oriented 3-manifold, regular also on
the boundary, is a compact oriented surface, so it has a complexity `χ₋`.

## Main results

* `Circle.isSmoothTwoSidedSurface_fibre`: regular fibres are smooth two-sided surfaces.
* `Circle.exists_hasChiMinus_fibre`: regular fibres have a complexity.
-/

open scoped Topology Manifold ContDiff
open Set

namespace Circle

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

omit [CompactSpace N] [T2Space N] in
/-- A regular fibre of a smooth map to the circle of a 3-manifold, regular also on the boundary,
is a smooth two-sided surface. -/
theorem isSmoothTwoSidedSurface_fibre {g : N → Circle}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (b : Circle)
    (hreg : ∀ x, g x = b → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) g x X ≠ 0) :
    Canon.IsSmoothTwoSidedSurface (g ⁻¹' {b}) := by
  set h : N → Circle := fun y => g y * b⁻¹ with hh
  have hhs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (h y : ℂ) :=
    contMDiff_mul hg contMDiff_const
  set U : Set N := {x | 0 < (h x : ℂ).re} with hU
  set f : N → ℝ := fun x => (h x : ℂ).im with hf
  have hUo : IsOpen U := isOpen_lt continuous_const (contMDiff_re hhs).continuous
  have hgc : Continuous g := continuous_induced_rng.2 hg.continuous
  have hone : ∀ x, g x = b ↔ x ∈ U ∧ f x = 0 := by
    intro x
    refine ⟨fun hx => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have : h x = 1 := by rw [hh]; simp [hx]
      simp [hU, hf, this]
    · have hn : (h x : ℂ).re * (h x : ℂ).re + (h x : ℂ).im * (h x : ℂ).im = 1 := by
        rw [← Complex.normSq_apply]; exact normSq_coe _
      have h2' : (h x : ℂ).im = 0 := h2
      have h1' : 0 < (h x : ℂ).re := h1
      have hre : (h x : ℂ).re = 1 := by rw [h2'] at hn; nlinarith
      have : h x = 1 := Circle.ext (Complex.ext (by simp [hre]) (by simp [h2']))
      exact mul_inv_eq_one.1 (this : g x * b⁻¹ = 1)
  refine ⟨isClosed_singleton.preimage hgc, U, f, hUo, (contMDiff_im hhs).contMDiffOn, ?_,
    fun x hx => ?_⟩
  · ext x
    exact hone x
  · obtain ⟨X, hX0, hX⟩ := hreg x hx
    refine ⟨X, hX0, fun h0 => hX ?_⟩
    have h1 : h x = 1 := by rw [hh]; simp [show g x = b from hx]
    have h2 : angularSpeed (𝓡∂ 3) h x X = angularSpeed (𝓡∂ 3) g x X := by
      rw [hh, angularSpeed_mul (hg.of_le (by simp)) contMDiff_const, angularSpeed_const, add_zero]
    rw [← h2, angularSpeed, h1]
    have h0' : realDifferential (𝓡∂ 3) (fun y => (h y : ℂ).im) x X = 0 := h0
    simp [h0']

/-- A regular fibre of a smooth map to the circle of a compact oriented 3-manifold, regular also
on the boundary, is a compact oriented surface and so has a complexity `χ₋`. -/
theorem exists_hasChiMinus_fibre (o : Manifold.Orientation (𝓡∂ 3) N) {g : N → Circle}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (b : Circle)
    (hreg : ∀ x, g x = b → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) g x X ≠ 0) :
    ∃ c : ℕ, Surface.HasChiMinus ↥(g ⁻¹' {b}) c := by
  have hgc : Continuous g := continuous_induced_rng.2 hg.continuous
  have hS := isSmoothTwoSidedSurface_fibre hg b hreg
  have hcpt : IsCompact (g ⁻¹' {b}) := (isClosed_singleton.preimage hgc).isCompact
  obtain ⟨T, e, -, -⟩ := hS.exists_markedSurface hcpt o.toOther
  obtain ⟨c, hc⟩ := BordismB.exists_hasChiMinus_of_compact (F := T.carrier)
    (Manifold.Orientation.ofOther T.orientation)
  exact ⟨c, hc.of_homeomorph e⟩

end Circle
