/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandShadow
import Canon.Lemmas.QuantumTrace.Unique.ArcParam
import Canon.Lemmas.QuantumTrace.Unique.BaryGermDict

/-!
# Framings read in barycentric coordinates

A band of the thickened surface `S × ℝ` with triangle coordinates (`Skein.IsTrianglePlane`) is
read in barycentric coordinates by composing it with `Skein.baryCo pl`.  The differential of the
reading is the differential of the band followed by the injective differential of the
coordinates, so statements on the transversal derivatives of two bands with the same core
become statements on the derivatives of their readings.

## Main results

* `Skein.baryCo_arcCurve`, `Skein.baryCo_angleBand`: the barycentric coordinates and the height
  of a point over a curve of the face, and of a point of a band whose transversal makes a
  prescribed angle with the vertical (`Skein.angleBand`).
* `Skein.fderivWithin_baryCo_comp`: the chain rule for the reading of a band.
* `Skein.pos_of_mfderivWithin_eq_of_baryCo`: if the transversal derivative of the reading of a
  second band with the same core point is a combination of the two partial derivatives of the
  reading of the first band, with a positive coefficient `r` of the transversal one, then every
  expression of the transversal derivative of the second band by the partial derivatives of the
  first has the coefficient `r`; this is the hypothesis of
  `Skein.KRel.framingHomotopic_of_not_opposite`.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein

open KRel Surface

variable {S : Type u} [TopologicalSpace S] {par : EuclideanSpace ℝ (Fin 2) → S}

section Reading

variable {F E : Type*} {lam : IdealTriangulation S F E} {f : F}

/-- A point over a curve of the face with triangle coordinates is the point with the barycentric
coordinates of the curve. -/
theorem arcCurve_eq_baryUnco
    (hpar : ∀ (x : Fin 3 → ℝ) (hx : x ∈ idealTriangle),
      par (triangleToPlane x) = lam.faceMap f ⟨x, hx⟩)
    {x : ℝ → Fin 3 → ℝ} {τ : ℝ} (hx : x τ ∈ idealTriangle) (z : ℝ) :
    (lam.arcCurve f x τ, z) = baryUnco par (x τ, z) := by
  rw [lam.arcCurve_of_mem f hx, ← hpar _ hx]
  rfl

/-- A band whose transversal makes a prescribed angle with the vertical, over a curve of the
face with triangle coordinates, through the point with given barycentric coordinates and
height. -/
theorem angleBand_eq_baryUnco
    (hpar : ∀ (x : Fin 3 → ℝ) (hx : x ∈ idealTriangle),
      par (triangleToPlane x) = lam.faceMap f ⟨x, hx⟩)
    {y : ℝ → Fin 3 → ℝ} (η φ : ℝ → ℝ) {p : ℝ × ℝ} (hy : y p.1 ∈ idealTriangle) :
    angleBand lam f y η φ p =
      baryUnco par (angleShadow y φ p, η p.1 + p.2 * Real.cos (φ p.1)) :=
  arcCurve_eq_baryUnco (x := fun _ => angleShadow y φ p) (τ := 0) hpar
    (angleShadow_mem_idealTriangle φ hy) _

variable [ChartedSpace (EuclideanHalfSpace 2) S] {pl : S → EuclideanSpace ℝ (Fin 2)}

/-- The barycentric coordinates and the height of a point over a curve of the face with triangle
coordinates. -/
theorem baryCo_arcCurve (hP : IsTrianglePlane par pl)
    (hpar : ∀ (x : Fin 3 → ℝ) (hx : x ∈ idealTriangle),
      par (triangleToPlane x) = lam.faceMap f ⟨x, hx⟩)
    {x : ℝ → Fin 3 → ℝ} {τ : ℝ} (hx : x τ ∈ idealTriangle) (z : ℝ) :
    baryCo pl (lam.arcCurve f x τ, z) = (x τ, z) := by
  rw [arcCurve_eq_baryUnco hpar hx, baryCo_baryUnco hP hx]

/-- **The angle bands in barycentric coordinates.**  The barycentric coordinates of a point of
a band whose transversal makes a prescribed angle with the vertical are those of its shadow,
and its height is the height of the core plus the transversal variable times the cosine of the
angle. -/
theorem baryCo_angleBand (hP : IsTrianglePlane par pl)
    (hpar : ∀ (x : Fin 3 → ℝ) (hx : x ∈ idealTriangle),
      par (triangleToPlane x) = lam.faceMap f ⟨x, hx⟩)
    {y : ℝ → Fin 3 → ℝ} (η φ : ℝ → ℝ) {p : ℝ × ℝ} (hy : y p.1 ∈ idealTriangle) :
    baryCo pl (angleBand lam f y η φ p) =
      (angleShadow y φ p, η p.1 + p.2 * Real.cos (φ p.1)) := by
  rw [angleBand_eq_baryUnco hpar η φ hy,
    baryCo_baryUnco hP (angleShadow_mem_idealTriangle φ hy)]

end Reading

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {pl : S → EuclideanSpace ℝ (Fin 2)}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The chain rule for the reading of a band.**  The derivative of the reading in barycentric
coordinates of a band is the differential of the band followed by the differential of the
coordinates. -/
theorem fderivWithin_baryCo_comp (hP : IsTrianglePlane par pl) {b : ℝ × ℝ → S × ℝ}
    {T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p)
    (hu : UniqueDiffWithinAt ℝ T p) :
    fderivWithin ℝ (baryCo pl ∘ b) T p =
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (baryCo pl) (b p)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p) := by
  have hcd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (baryCo pl) (b p) :=
    (contMDiff_baryCo hP _).mdifferentiableAt (by simp)
  have h := mfderiv_comp_mfderivWithin p hcd hb (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
  rw [mfderivWithin_eq_fderivWithin] at h
  exact h

/-- The reading in barycentric coordinates of a band has an injective derivative where the band
has an injective differential. -/
theorem injective_fderivWithin_baryCo_comp (hP : IsTrianglePlane par pl) {b : ℝ × ℝ → S × ℝ}
    {T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p)
    (hu : UniqueDiffWithinAt ℝ T p)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p)) :
    Function.Injective (fderivWithin ℝ (baryCo pl ∘ b) T p) := by
  rw [fderivWithin_baryCo_comp hP hb hu]
  exact (injective_mfderiv_baryCo hP (b p)).comp hinj

/-- **Framings compared in barycentric coordinates.**  Let `b` and `b'` be bands of the
thickened surface with the same point at the parameter `p`, the differential of `b` being
injective there.  If the transversal derivative of the reading of `b'` is the combination of
the two partial derivatives of the reading of `b` with the coefficients `a₀` and `r`, then in
every expression of the transversal derivative of `b'` as a combination of the two partial
derivatives of `b` the coefficient of the transversal one is `r`. -/
theorem eq_of_mfderivWithin_eq_of_baryCo (hP : IsTrianglePlane par pl) {b b' : ℝ × ℝ → S × ℝ}
    {T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p)
    (hb' : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b' T p)
    (hu : UniqueDiffWithinAt ℝ T p) (hpp : b' p = b p)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p))
    {a₀ r : ℝ}
    (hN : fderivWithin ℝ (baryCo pl ∘ b') T p (0, 1) =
      a₀ • fderivWithin ℝ (baryCo pl ∘ b) T p (1, 0) +
        r • fderivWithin ℝ (baryCo pl ∘ b) T p (0, 1))
    {α β : ℝ}
    (h : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b' T p (0, 1) =
      α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p (1, 0) +
        β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p (0, 1)) : β = r := by
  -- the differentials as linear maps of the model spaces
  set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (baryCo pl) (b p) with hLdef
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p with hD
  set D' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b' T p with hD'
  have e : fderivWithin ℝ (baryCo pl ∘ b) T p = L.comp D := fderivWithin_baryCo_comp hP hb hu
  have e' : fderivWithin ℝ (baryCo pl ∘ b') T p = L.comp D' := by
    have h0 : fderivWithin ℝ (baryCo pl ∘ b') T p =
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (baryCo pl) (b' p) :
          EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] (Fin 3 → ℝ) × ℝ).comp D' :=
      fderivWithin_baryCo_comp hP hb' hu
    rw [h0, hpp]
    rfl
  have h' : D' (0, 1) = α • D (1, 0) + β • D (0, 1) := h
  -- the transversal derivative of the reading of `b'`, in two ways
  have h1 : fderivWithin ℝ (baryCo pl ∘ b') T p (0, 1) =
      α • fderivWithin ℝ (baryCo pl ∘ b) T p (1, 0) +
        β • fderivWithin ℝ (baryCo pl ∘ b) T p (0, 1) := by
    rw [e', e]
    simp only [ContinuousLinearMap.comp_apply]
    rw [h', map_add, map_smul, map_smul]
  have hinjB : Function.Injective (fderivWithin ℝ (baryCo pl ∘ b) T p) :=
    injective_fderivWithin_baryCo_comp hP hb hu hinj
  have h2 : fderivWithin ℝ (baryCo pl ∘ b) T p (α - a₀, β - r) = 0 := by
    have h3 : ((α - a₀, β - r) : ℝ × ℝ) = (α - a₀) • ((1 : ℝ), (0 : ℝ)) + (β - r) • (0, 1) := by
      simp
    rw [h3, map_add, map_smul, map_smul, sub_smul, sub_smul]
    rw [hN] at h1
    linear_combination (exp := 1) -h1
  have h4 := hinjB (h2.trans (map_zero _).symm)
  exact sub_eq_zero.1 (Prod.mk.inj h4).2

/-- **Framings which are not opposite, in barycentric coordinates.**  In the situation of
`Skein.eq_of_mfderivWithin_eq_of_baryCo` with `r > 0`, the coefficient of the transversal
derivative of `b` in every expression of the transversal derivative of `b'` is positive: the
hypothesis of `Skein.KRel.framingHomotopic_of_not_opposite` at the parameter `p`. -/
theorem pos_of_mfderivWithin_eq_of_baryCo (hP : IsTrianglePlane par pl) {b b' : ℝ × ℝ → S × ℝ}
    {T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p)
    (hb' : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b' T p)
    (hu : UniqueDiffWithinAt ℝ T p) (hpp : b' p = b p)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p))
    {a₀ r : ℝ} (hr : 0 < r)
    (hN : fderivWithin ℝ (baryCo pl ∘ b') T p (0, 1) =
      a₀ • fderivWithin ℝ (baryCo pl ∘ b) T p (1, 0) +
        r • fderivWithin ℝ (baryCo pl ∘ b) T p (0, 1))
    {α β : ℝ}
    (h : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b' T p (0, 1) =
      α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p (1, 0) +
        β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b T p (0, 1)) : 0 < β := by
  rw [eq_of_mfderivWithin_eq_of_baryCo hP hb hb' hu hpp hinj hN h]
  exact hr

end Skein
