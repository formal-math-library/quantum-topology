/-
Functionals of monopole Floer theory for two fields which give the same spin-c structure.
-/
import Canon.Lemmas.MonopoleFloer.Conjugate.Norms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Points

/-!
# Functionals for conjugate data

Right multiplication of the spinors carries the gradient for one field to that for a conjugate
field.  So the functionals differ by a constant.

## Main results

* `MonopoleFloer.AreConjugate.isStationary`: zeros of the gradients.
* `MonopoleFloer.AreConjugate.sub_eq_sub`: **the functionals**.
-/

open Manifold MeasureTheory Quaternion FurtherProofs.MonopoleKnot SeibergWitten Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {g : Y → ℍ[ℝ]}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {q q' : Field Y → Field Y} {x y : Field Y}

/-- A perturbation for a conjugate field, carried back. -/
theorem areConjugate_carryBack (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu : ∀ y, u y ≠ 0) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ y, normSq (g y) = 1)
    (h : ∀ y, imQ (direction he u' y) = star (g y) * imQ (direction he u y) * g y)
    (q' : Field Y → Field Y) : AreConjugate he g u u' (fun x =>
      conjugateVariation (fun y => star (g y)) (q' (conjugateField he u g x))) q' where
  contMDiff_direction := hn
  field_ne_zero := hu
  contMDiff := hg
  normSq_eq_one := hg1
  imQ_direction := h
  perturbation x := by
    simpa only [star_star] using (conjugateVariation_star (g := fun y => star (g y))
      (fun y => (normSq_star (a := g y)).trans (hg1 y)) (q' (conjugateField he u g x))).symm

namespace AreConjugate

variable (h : AreConjugate he g u u' q q')
include h

/-- **Zeros of the gradients.** -/
theorem isStationary (hx : IsStationary he u q x) :
    IsStationary he u' q' (conjugateField he u g x) where
  smooth := hx.smooth.conjugateField h.contMDiff_direction h.contMDiff
  gradient_eq_zero := by
    rw [gradient_conjugateField h.contMDiff_direction h.field_ne_zero h.contMDiff h.normSq_eq_one
      h.imQ_direction hx.smooth (h.perturbation x), hx.gradient_eq_zero]
    exact Prod.ext rfl (funext fun y => zero_mul _)

/-- **The functionals for conjugate data** differ by a constant. -/
theorem sub_eq_sub [MeasurableSpace Y] [BorelSpace Y] {f f' : Field Y → ℝ}
    (hf : IsGradientOf e f (gradient he u q)) (hf' : IsGradientOf e f' (gradient he u' q'))
    (hx : IsSmoothField x) (hy : IsSmoothField y) :
    f' (conjugateField he u g x) - f' (conjugateField he u g y) = f x - f y := by
  have hxy : IsSmoothField (x - y) := ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩
  have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => f' (conjugateField he u g (y + s • (x - y))) -
      f (y + s • (x - y))) 0 s := by
    have h2 := (hf'.hasDerivAt_line (hy.conjugateField h.contMDiff_direction h.contMDiff)
      (isSmoothField_conjugateVariation h.contMDiff hxy) s).sub (hf.hasDerivAt_line hy hxy s)
    simp only [← conjugateField_add_smul] at h2
    rwa [gradient_conjugateField h.contMDiff_direction h.field_ne_zero h.contMDiff h.normSq_eq_one
      h.imQ_direction (isSmoothField_add_smul hy hxy s) (h.perturbation _),
      fieldInner_conjugateVariation h.normSq_eq_one, sub_self] at h2
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) 1 0
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h2
  linarith

end AreConjugate

end MonopoleFloer
