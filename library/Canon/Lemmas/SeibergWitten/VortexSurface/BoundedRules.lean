/-
Rules for the derivatives of functions with bounded derivatives.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds

/-!
# Derivatives of functions with bounded derivatives

The derivatives along a frame of sums, products and linear images of functions on `ℝ × Y` with
bounded derivatives of all orders.

## Main results

* `SeibergWitten.VortexSurface.HasBoundedDerivs.pathDeriv_bilin`: products.
* `SeibergWitten.VortexSurface.HasBoundedDerivs.pathDeriv_pathDeriv_bilin`: the second derivative of
  a product at a common zero.
-/

open Manifold Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {F G H : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {f f' : ℝ → Y → F} {g : ℝ → Y → G} {t : ℝ} {y : Y}

namespace HasBoundedDerivs

/-- Smooth functions are differentiable. -/
theorem mdifferentiableAt (hf : HasBoundedDerivs e f) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) (fun p : ℝ × Y => f p.1 p.2) (t, y) :=
  hf.contMDiff.mdifferentiableAt (by simp)

/-- Derivatives of products. -/
theorem pathDeriv_bilin (hf : HasBoundedDerivs e f) (hg : HasBoundedDerivs e g)
    (B : F →L[ℝ] G →L[ℝ] H) (X : ℍ[ℝ]) :
    VortexSurface.pathDeriv e (fun t y => B (f t y) (g t y)) t y X =
      B (VortexSurface.pathDeriv e f t y X) (g t y) +
        B (f t y) (VortexSurface.pathDeriv e g t y X) :=
  VortexSurface.pathDeriv_bilin B hf.mdifferentiableAt hg.mdifferentiableAt X

/-- The derivative of a product at a zero of the second factor. -/
theorem pathDeriv_bilin_of_eq_zero (hf : HasBoundedDerivs e f) (hg : HasBoundedDerivs e g)
    (B : F →L[ℝ] G →L[ℝ] H) (g0 : g t y = 0) (X : ℍ[ℝ]) :
    VortexSurface.pathDeriv e (fun t y => B (f t y) (g t y)) t y X =
      B (f t y) (VortexSurface.pathDeriv e g t y X) := by
  rw [hf.pathDeriv_bilin hg, g0, map_zero, zero_add]

/-- Derivatives of sums. -/
theorem pathDeriv_add (hf : HasBoundedDerivs e f) (hf' : HasBoundedDerivs e f') (X : ℍ[ℝ]) :
    VortexSurface.pathDeriv e (fun t y => f t y + f' t y) t y X =
      VortexSurface.pathDeriv e f t y X + VortexSurface.pathDeriv e f' t y X :=
  VortexSurface.pathDeriv_add hf.mdifferentiableAt hf'.mdifferentiableAt X

/-- Derivatives of differences. -/
theorem pathDeriv_sub (hf : HasBoundedDerivs e f) (hf' : HasBoundedDerivs e f') (X : ℍ[ℝ]) :
    VortexSurface.pathDeriv e (fun t y => f t y - f' t y) t y X =
      VortexSurface.pathDeriv e f t y X - VortexSurface.pathDeriv e f' t y X := by
  have h := VortexSurface.pathDeriv_add (e := e) (t := t) (y := y) (f := fun t y => f t y - f' t y)
    ((hf.contMDiff.sub hf'.contMDiff).mdifferentiableAt (by simp)) hf'.mdifferentiableAt X
  simp only [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- Derivatives of linear images. -/
theorem pathDeriv_clm (hf : HasBoundedDerivs e f) (L : F →L[ℝ] G) (X : ℍ[ℝ]) :
    VortexSurface.pathDeriv e (fun t y => L (f t y)) t y X =
      L (VortexSurface.pathDeriv e f t y X) := by
  have h := pathDeriv_comp (e := e) (t := t) (y := y) hf.mdifferentiableAt L.differentiableAt X
  rwa [L.fderiv] at h

/-- Derivatives of finite sums. -/
theorem pathDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → Y → F}
    (hf : ∀ i, HasBoundedDerivs e (f i)) (X : ℍ[ℝ]) :
    VortexSurface.pathDeriv e (fun t y => ∑ i ∈ s, f i t y) t y X =
      ∑ i ∈ s, VortexSurface.pathDeriv e (f i) t y X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pathDeriv_const (e := e) (t := t) (y := y) (0 : F) X
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [VortexSurface.pathDeriv_add (e := e) (hf i).mdifferentiableAt
      ((contMDiff_finsetSum fun i _ => (hf i).contMDiff).mdifferentiableAt (by simp)), ih]

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- The second derivative of a product at a common zero of the factors. -/
theorem pathDeriv_pathDeriv_bilin (hf : HasBoundedDerivs e f) (hg : HasBoundedDerivs e g)
    (B : F →L[ℝ] G →L[ℝ] H) (f0 : f t y = 0) (g0 : g t y = 0) (k : Fin 4) (X : ℍ[ℝ]) :
    VortexSurface.pathDeriv e (fun t y =>
        VortexSurface.pathDeriv e (fun t y => B (f t y) (g t y)) t y (unit k)) t y X =
      B (VortexSurface.pathDeriv e f t y (unit k)) (VortexSurface.pathDeriv e g t y X) +
        B (VortexSurface.pathDeriv e f t y X) (VortexSurface.pathDeriv e g t y (unit k)) := by
  have hf' := hf.pathDeriv he k
  have hg' := hg.pathDeriv he k
  have h1 (t : ℝ) (y : Y) := hf.pathDeriv_bilin hg B (t := t) (y := y) (unit k)
  have h2 := hf'.pathDeriv_bilin hg B (t := t) (y := y) X
  have h3 := hf.pathDeriv_bilin hg' B (t := t) (y := y) X
  simp only [h1]
  refine (VortexSurface.pathDeriv_add (e := e) ?_ ?_ X).trans ?_
  · exact (B.isBoundedBilinearMap.contDiff.comp_contMDiff (hf'.contMDiff.prodMk_space
      hg.contMDiff)).mdifferentiableAt (by simp)
  · exact (B.isBoundedBilinearMap.contDiff.comp_contMDiff (hf.contMDiff.prodMk_space
      hg'.contMDiff)).mdifferentiableAt (by simp)
  · rw [h2, h3, f0, g0]
    simp

end HasBoundedDerivs

end SeibergWitten.VortexSurface
