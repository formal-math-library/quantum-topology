/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandGerm

/-!
# The framing of an angle band against the framing of a band with the same core

Let a band of the thickened surface with triangle coordinates have its core over a curve of a
face, and let `β` be a differentiable map of the plane which reads the band in barycentric
coordinates.  The transversal derivative on the core of the reading of the angle band over the
curve (`Skein.angleBand`) is known (`Skein.fderiv_angleBary_core_snd`).  If it is a combination
of the two partial derivatives of `β` with a positive coefficient of the transversal one, the
framing of the angle band is not opposite to the framing of the band
(`Skein.pos_of_angleFrame_eq`): this is the hypothesis of
`Skein.KRel.framingHomotopic_of_not_opposite` at this point of the core.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein

open Surface Surface.IdealTriangulation KRel

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : Surface.IdealTriangulation S F E}
  {par : EuclideanSpace ℝ (Fin 2) → S} {pl : S → EuclideanSpace ℝ (Fin 2)} {f : F}
  {y : ℝ → Fin 3 → ℝ} {η φ : ℝ → ℝ}

/-- **From the frame equation to framings which are not opposite.**  Let the band `b` have its
core at the time `τ` over the curve `y` of the face `f` at the height `η τ`, and let `β` read
`b` in barycentric coordinates on the strip over the set `D` of times.  If the transversal
derivative on the core of the reading of the angle band is the combination of the two partial
derivatives of `β` with the coefficients `a₀` and `r > 0`, then in every expression of the
transversal derivative of the angle band by the two partial derivatives of `b` the coefficient
of the transversal one is positive. -/
theorem pos_of_angleFrame_eq (hP : IsTrianglePlane par pl)
    (hpar : ∀ (x : Fin 3 → ℝ) (hx : x ∈ idealTriangle),
      par (triangleToPlane x) = lam.faceMap f ⟨x, hx⟩)
    {b : ℝ × ℝ → S × ℝ} {D : Set ℝ} {τ : ℝ} (hτ : τ ∈ D)
    (hu : UniqueDiffWithinAt ℝ (D ×ˢ (univ : Set ℝ)) (τ, 0))
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b (D ×ˢ univ) (τ, 0))
    (hb' : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (angleBand lam f y η φ) (D ×ˢ univ) (τ, 0))
    (hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b (D ×ˢ univ) (τ, 0)))
    {β : ℝ × ℝ → (Fin 3 → ℝ) × ℝ} (hβ : DifferentiableAt ℝ β (τ, 0))
    (hβb : ∀ p ∈ D ×ˢ (univ : Set ℝ), baryCo pl (b p) = β p)
    (hy : ∀ i, ContDiff ℝ ∞ fun τ => y τ i) (hyD : ∀ τ ∈ D, y τ ∈ idealTriangle)
    (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ)
    (hcore : b (τ, 0) = (lam.arcCurve f y τ, η τ)) {a₀ r : ℝ} (hr : 0 < r)
    (hframe : (((Real.sin (φ τ) * (y τ 0 * y τ 1 * y τ 2) /
        (4 * (1 + ∑ i, deriv y τ i ^ 2))) • baryTurn (deriv y τ), Real.cos (φ τ)) :
          (Fin 3 → ℝ) × ℝ) = a₀ • fderiv ℝ β (τ, 0) (1, 0) + r • fderiv ℝ β (τ, 0) (0, 1))
    {α β' : ℝ}
    (h : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (angleBand lam f y η φ) (D ×ˢ univ)
        (τ, 0) (0, 1) =
      α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b (D ×ˢ univ) (τ, 0) (1, 0) +
        β' • mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b (D ×ˢ univ) (τ, 0) (0, 1)) :
    0 < β' := by
  have hp : ((τ, 0) : ℝ × ℝ) ∈ D ×ˢ (univ : Set ℝ) := ⟨hτ, mem_univ _⟩
  have h1 : fderivWithin ℝ (baryCo pl ∘ angleBand lam f y η φ) (D ×ˢ univ) (τ, 0) =
      fderiv ℝ (fun p : ℝ × ℝ => (angleShadow y φ p, η p.1 + p.2 * Real.cos (φ p.1)))
        (τ, 0) := by
    rw [← ((contDiff_angleBary hy hη hφ).differentiable (by simp)).differentiableAt.fderivWithin
      hu]
    exact fderivWithin_congr (fun p hp' => baryCo_angleBand hP hpar η φ (hyD p.1 hp'.1))
      (baryCo_angleBand hP hpar η φ (hyD τ hτ))
  have h2 : fderivWithin ℝ (baryCo pl ∘ b) (D ×ˢ univ) (τ, 0) = fderiv ℝ β (τ, 0) := by
    rw [← hβ.fderivWithin hu]
    exact fderivWithin_congr hβb (hβb _ hp)
  refine pos_of_mfderivWithin_eq_of_baryCo hP hb hb' hu
    ((angleBand_core lam f y η φ τ).trans hcore.symm) hinj hr (a₀ := a₀) ?_ h
  rw [h1, h2, fderiv_angleBary_core_snd hy hη hφ τ]
  exact hframe

end Skein
