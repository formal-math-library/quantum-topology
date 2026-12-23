/-
The feet of perpendiculars on an axis and how they move.
-/
import Canon.Lemmas.Teichmuller.Penner.WPGeodesic

/-!
# Feet of perpendiculars on an axis

An axis is given by two vectors `e₊`, `e₋` over its ends, eigenvectors of its generator with
eigenvalues `1/2` and `-1/2`.  In the coordinate that puts the axis on the imaginary axis the
common perpendicular with the axis of a generator `B` has its foot at height
`|[B e₋ e₋] / [e₊ B e₊]| ^ (1/2)`.  The logarithm of this height is unchanged to first order
when everything moves by one infinitesimal motion, and increases at unit speed when only the
second axis moves by the generator of the first.
-/

namespace Teichmuller.Penner

open Matrix

variable {K : Type*} [Field K]

/-- The variation of the logarithm of a determinant of two moving vectors. -/
def dlogDet (u v δu δv : Fin 2 → K) : K :=
  (det (of ![δu, v]) + det (of ![u, δv])) / det (of ![u, v])

/-- The variation of the foot of the common perpendicular with the axis of `B`. -/
def axisFootVar (B δB : Matrix (Fin 2) (Fin 2) K) (ep em δep δem : Fin 2 → K) : K :=
  (dlogDet (B *ᵥ em) em (δB *ᵥ em + B *ᵥ δem) δem -
      dlogDet ep (B *ᵥ ep) δep (δB *ᵥ ep + B *ᵥ δep)) / 2

/-- Moving two vectors by one traceless matrix keeps their determinant to first order. -/
theorem dlogDet_mulVec {A : Matrix (Fin 2) (Fin 2) K} (hA : A 0 0 + A 1 1 = 0)
    (u v : Fin 2 → K) : dlogDet u v (A *ᵥ u) (A *ᵥ v) = 0 := by
  rw [dlogDet, det_mulVec_add_det_mulVec hA, zero_div]

/-- A foot on an axis does not move under a common motion. -/
theorem axisFootVar_mulVec {A : Matrix (Fin 2) (Fin 2) K} (hA : A 0 0 + A 1 1 = 0)
    (B : Matrix (Fin 2) (Fin 2) K) (ep em : Fin 2 → K) :
    axisFootVar B (A * B - B * A) ep em (A *ᵥ ep) (A *ᵥ em) = 0 := by
  have h : ∀ x : Fin 2 → K, (A * B - B * A) *ᵥ x + B *ᵥ (A *ᵥ x) = A *ᵥ (B *ᵥ x) := fun x => by
    rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
  rw [axisFootVar, h, h, dlogDet_mulVec hA, dlogDet_mulVec hA, sub_zero, zero_div]

/-- The variations of the feet on axes are linear in the motion. -/
theorem axisFootVar_add (B δB δB' : Matrix (Fin 2) (Fin 2) K)
    (ep em δep δep' δem δem' : Fin 2 → K) :
    axisFootVar B (δB + δB') ep em (δep + δep') (δem + δem') =
      axisFootVar B δB ep em δep δem + axisFootVar B δB' ep em δep' δem' := by
  simp only [axisFootVar, dlogDet, add_mulVec, mulVec_add, det_pair_add_left, det_pair_add_right]
  ring

/-- Moving the first of two vectors by the generator, when the second is its eigenvector. -/
theorem det_mulVec_left {A : Matrix (Fin 2) (Fin 2) K} (hA : A 0 0 + A 1 1 = 0)
    {u e : Fin 2 → K} {c : K} (he : A *ᵥ e = c • e) :
    det (of ![A *ᵥ u, e]) = -c * det (of ![u, e]) := by
  have h := det_mulVec_add_det_mulVec hA u e
  rw [he] at h
  simp only [det_pair, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination h

/-- Moving the second of two vectors by the generator, when the first is its eigenvector. -/
theorem det_mulVec_right {A : Matrix (Fin 2) (Fin 2) K} (hA : A 0 0 + A 1 1 = 0)
    {u e : Fin 2 → K} {c : K} (he : A *ᵥ e = c • e) :
    det (of ![e, A *ᵥ u]) = -c * det (of ![e, u]) := by
  have h := det_mulVec_add_det_mulVec hA e u
  rw [he] at h
  simp only [det_pair, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination h

variable [NeZero (2 : K)]

/-- The generator of the axis moves a foot on another axis at unit speed. -/
theorem axisFootVar_twist {A : Matrix (Fin 2) (Fin 2) K} (hA : A 0 0 + A 1 1 = 0)
    (B : Matrix (Fin 2) (Fin 2) K) {ep em : Fin 2 → K} (hp : A *ᵥ ep = (2⁻¹ : K) • ep)
    (hm : A *ᵥ em = (-2⁻¹ : K) • em)
    (h₁ : det (of ![B *ᵥ em, em]) ≠ 0) (h₂ : det (of ![ep, B *ᵥ ep]) ≠ 0) :
    axisFootVar B (A * B - B * A) ep em 0 0 = 1 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have z₁ : det (of ![B *ᵥ em, (0 : Fin 2 → K)]) = 0 := by simp [det_pair]
  have z₂ : det (of ![(0 : Fin 2 → K), B *ᵥ ep]) = 0 := by simp [det_pair]
  have hc : ∀ x : Fin 2 → K, (A * B - B * A) *ᵥ x + B *ᵥ (0 : Fin 2 → K) =
      A *ᵥ (B *ᵥ x) - B *ᵥ (A *ᵥ x) := fun x => by
    rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_zero, add_zero]
  have d₁ : det (of ![A *ᵥ (B *ᵥ em) - B *ᵥ (A *ᵥ em), em]) = det (of ![B *ᵥ em, em]) := by
    have h := det_mulVec_left hA (u := B *ᵥ em) hm
    rw [hm, mulVec_smul]
    simp only [det_pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    field_simp at h ⊢
    linear_combination h
  have d₂ : det (of ![ep, A *ᵥ (B *ᵥ ep) - B *ᵥ (A *ᵥ ep)]) = -det (of ![ep, B *ᵥ ep]) := by
    have h := det_mulVec_right hA (u := B *ᵥ ep) hp
    rw [hp, mulVec_smul]
    simp only [det_pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    field_simp at h ⊢
    linear_combination h
  rw [axisFootVar, dlogDet, dlogDet, hc, hc, d₁, d₂, z₁, z₂]
  field_simp
  ring

end Teichmuller.Penner
