/-
The annulus of two ideal triangles, developed in the hyperbolic plane.
-/
import Canon.Lemmas.Surface.IdealRealization.CyclicCover
import Canon.Lemmas.Teichmuller.AnnulusLoop
import Canon.Lemmas.Teichmuller.DevelopedFaces

/-!
# The developed annulus

The annulus with one puncture on each boundary component is cut into two ideal triangles by a
diagonal and by an arc joining the two punctures (`Teichmuller.annulusSide`).  Its infinite
cyclic covering space is a strip of triangles, the copies `(n, 0)` and `(n, 1)` of the two faces
for the integers `n`.  The strip has the vertices `(n, 0)` on one side and `(n, 1)` on the other
side; the copy `(n, 0)` is the triangle with vertices `(n, 0), (n + 1, 0), (n, 1)` and the copy
`(n, 1)` the triangle with vertices `(n + 1, 0), (n + 1, 1), (n, 1)`.

For `ℓ > 0` and a real number `β` the strip is developed in the upper half-plane: the vertices
`(n, 0)` and `(n, 1)` go to the points at infinity `exp (ℓ n)` and `- exp β * exp (ℓ n)`, and
every triangle goes to the ideal triangle with the corresponding vertices, in its parametrisation
by quadratic forms.  The shift of the strip by `1` becomes the dilation `z ↦ exp ℓ * z`.  This is
a hyperbolic structure on the annulus whose shear parameters are
`L (1 + B) ^ 2 / (B (L - 1) ^ 2)` along the diagonal and `B (L - 1) ^ 2 / (L + B) ^ 2` along the
other interior edge, where `L = exp ℓ` and `B = exp β`.  Every pair of positive numbers is the
pair of the shear parameters of one of these structures.

## Main definitions and statements

* `Teichmuller.AnnulusCover`, `Teichmuller.annulusProj`: the strip of triangles and its
  projection to the annulus.
* `Teichmuller.annulusVertex`: the vectors of the vertices of the triangles of the strip.
* `Teichmuller.annulusDev`: the development of the strip of triangles;
  `Teichmuller.isDevelopment_annulusDev`.
* `Teichmuller.annulusShear`, `Teichmuller.developedFaces_annulusDev`: the shear parameters, and
  the relative positions of the developed faces.
* `Teichmuller.exists_annulusShear_eq`: the structures fill the plane of the shear parameters.
-/

open Topology Filter UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

open Surface Surface.IdealRealization

/-! ### The strip of triangles -/

/-- The integers attached to the sides of the two triangles of the annulus: crossing the side `0`
of the face `1` leads to the next copy of the face `0`. -/
def annulusShift : Fin 2 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0]]

/-- The infinite cyclic covering space of the annulus cut into two triangles: the strip made of
the copies `(n, 0)` and `(n, 1)` of the two triangles. -/
abbrev AnnulusCover : Type :=
  IdealRealization (cyclicSide annulusSide annulusShift)

/-- The projection of the strip of triangles to the annulus. -/
def annulusProj : AnnulusCover → IdealRealization annulusSide :=
  cyclicProj annulusSide annulusShift

/-- Two different sides of the triangles of the annulus with the same label. -/
theorem annulusSide_eq {f g : Fin 2} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (h : annulusSide f k = annulusSide g l) :
    (f = 0 ∧ k = 1 ∧ g = 1 ∧ l = 2) ∨ (f = 1 ∧ k = 2 ∧ g = 0 ∧ l = 1) ∨
      (f = 0 ∧ k = 2 ∧ g = 1 ∧ l = 0) ∨ (f = 1 ∧ k = 0 ∧ g = 0 ∧ l = 2) := by
  revert f g k l
  decide

/-- Two different sides of the triangles of the strip with the same label: the sides `1` and `2`
of the copies `(n, 0)` and `(n, 1)`, or the sides `2` and `0` of the copies `(n, 0)` and
`(n - 1, 1)`. -/
theorem annulusCover_side_eq {p q : ℤ × Fin 2} {k l : Fin 3} (hne : (p, k) ≠ (q, l))
    (h : cyclicSide annulusSide annulusShift p k = cyclicSide annulusSide annulusShift q l) :
    (p.2 = 0 ∧ k = 1 ∧ q = (p.1, 1) ∧ l = 2) ∨ (p.2 = 1 ∧ k = 2 ∧ q = (p.1, 0) ∧ l = 1) ∨
      (p.2 = 0 ∧ k = 2 ∧ q = (p.1 - 1, 1) ∧ l = 0) ∨
      (p.2 = 1 ∧ k = 0 ∧ q = (p.1 + 1, 0) ∧ l = 2) := by
  obtain ⟨n, f⟩ := p
  obtain ⟨m, g⟩ := q
  simp only [cyclicSide, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hne' : (f, k) ≠ (g, l) := by
    rintro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    exact hne (by rw [show n = m by omega])
  rcases annulusSide_eq hne' h2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · left
    simp only [annulusShift] at h1
    simp at h1
    simp [h1]
  · right; left
    simp only [annulusShift] at h1
    simp at h1
    simp [h1]
  · right; right; left
    simp only [annulusShift] at h1
    simp at h1
    refine ⟨rfl, rfl, ?_, rfl⟩
    rw [Prod.mk.injEq]
    exact ⟨by omega, rfl⟩
  · right; right; right
    simp only [annulusShift] at h1
    simp at h1
    refine ⟨rfl, rfl, ?_, rfl⟩
    rw [Prod.mk.injEq]
    exact ⟨by omega, rfl⟩

/-- Two points of the strip of triangles have the same projection to the annulus exactly when a
shift carries one to the other. -/
theorem annulusProj_eq_iff {a b : AnnulusCover} :
    annulusProj a = annulusProj b ↔ ∃ n : ℤ, n +ᵥ b = a :=
  cyclicProj_eq_iff annulusShift Fact.out

/-! ### The vectors of the vertices -/

/-- The vector `(s, s⁻¹)` of the plane; for `s ≠ 0` its point at infinity is `s ^ 2`. -/
noncomputable def posVec (s : ℝ) : ℝ × ℝ := (s, s⁻¹)

/-- The vector `(-s, s⁻¹)` of the plane; for `s ≠ 0` its point at infinity is `-s ^ 2`. -/
noncomputable def negVec (s : ℝ) : ℝ × ℝ := (-s, s⁻¹)

/-- The determinant of the vectors `(s, s⁻¹)` and `(t, t⁻¹)`. -/
theorem vecDet_posVec_posVec {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    vecDet (posVec s) (posVec t) = (s ^ 2 - t ^ 2) / (s * t) := by
  simp only [vecDet, posVec]
  field_simp

/-- The determinant of the vectors `(s, s⁻¹)` and `(-t, t⁻¹)`. -/
theorem vecDet_posVec_negVec {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    vecDet (posVec s) (negVec t) = (s ^ 2 + t ^ 2) / (s * t) := by
  simp only [vecDet, posVec, negVec]
  field_simp
  ring

/-- The determinant of the vectors `(-s, s⁻¹)` and `(t, t⁻¹)`. -/
theorem vecDet_negVec_posVec {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    vecDet (negVec s) (posVec t) = -((s ^ 2 + t ^ 2) / (s * t)) := by
  simp only [vecDet, posVec, negVec]
  field_simp
  ring

/-- The determinant of the vectors `(-s, s⁻¹)` and `(-t, t⁻¹)`. -/
theorem vecDet_negVec_negVec {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    vecDet (negVec s) (negVec t) = (t ^ 2 - s ^ 2) / (s * t) := by
  simp only [vecDet, negVec]
  field_simp
  ring

/-- The diagonal matrix with entries `exp t`, `exp (-t)` sends the vector `(s, s⁻¹)` to the vector
of the same form with `exp t * s` in the place of `s`. -/
theorem mobVec_dil_posVec (t s : ℝ) : mobVec (dil t) (posVec s) = posVec (Real.exp t * s) := by
  simp [mobVec, posVec, dil_apply, Real.exp_neg, mul_comm]

/-- The diagonal matrix with entries `exp t`, `exp (-t)` sends the vector `(-s, s⁻¹)` to the vector
of the same form with `exp t * s` in the place of `s`. -/
theorem mobVec_dil_negVec (t s : ℝ) : mobVec (dil t) (negVec s) = negVec (Real.exp t * s) := by
  simp [mobVec, negVec, dil_apply, Real.exp_neg, mul_comm]

/-- The vectors of the three vertices of the triangles of the annulus placed at the scale `e`,
for the parameters `σ = exp (ℓ / 2)` and `b = exp (β / 2)`: the points at infinity are
`e ^ 2, σ ^ 2 e ^ 2, - b ^ 2 e ^ 2` for the face `0` and
`σ ^ 2 e ^ 2, - b ^ 2 σ ^ 2 e ^ 2, - b ^ 2 e ^ 2` for the face `1`. -/
noncomputable def annulusTri (σ b e : ℝ) : Fin 2 → Fin 3 → ℝ × ℝ :=
  ![![posVec e, posVec (σ * e), negVec (b * e)],
    ![posVec (σ * e), negVec (b * (σ * e)), negVec (b * e)]]

/-- The vectors of the three vertices of the copy `p` of a triangle of the strip, for the
parameters `ℓ` and `β`: the vertices `(n, 0)` and `(n, 1)` of the strip have their points at
infinity at `exp (ℓ n)` and at `- exp β * exp (ℓ n)`. -/
noncomputable def annulusVertex (ℓ β : ℝ) (p : ℤ × Fin 2) : Fin 3 → ℝ × ℝ :=
  annulusTri (Real.exp (ℓ / 2)) (Real.exp (β / 2)) (Real.exp (ℓ / 2) ^ p.1) p.2

/-- The three vertices of the triangles of the annulus follow each other counterclockwise. -/
theorem annulusTri_pos {σ b e : ℝ} (hσ : 1 < σ) (hb : 0 < b) (he : 0 < e) (f : Fin 2) :
    0 < vecDet3 (annulusTri σ b e f 0) (annulusTri σ b e f 1) (annulusTri σ b e f 2) := by
  have hσ0 : 0 < σ := by linarith
  have hσ2 : 1 < σ ^ 2 := by nlinarith
  have he2 : 0 < e ^ 2 := by positivity
  have h1 : e ^ 2 - (σ * e) ^ 2 < 0 := by
    nlinarith [mul_pos he2 (sub_pos.2 hσ2)]
  fin_cases f
  · change 0 < vecDet (posVec e) (posVec (σ * e)) * vecDet (posVec (σ * e)) (negVec (b * e)) *
      vecDet (negVec (b * e)) (posVec e)
    rw [vecDet_posVec_posVec he.ne' (by positivity), vecDet_posVec_negVec (by positivity)
      (by positivity), vecDet_negVec_posVec (by positivity) he.ne']
    have a1 : (e ^ 2 - (σ * e) ^ 2) / (e * (σ * e)) < 0 := div_neg_of_neg_of_pos h1 (by positivity)
    have a2 : 0 < ((σ * e) ^ 2 + (b * e) ^ 2) / (σ * e * (b * e)) := by positivity
    have a3 : 0 < ((b * e) ^ 2 + e ^ 2) / (b * e * e) := by positivity
    nlinarith [mul_pos a2 a3, mul_pos (neg_pos.2 a1) (mul_pos a2 a3)]
  · change 0 < vecDet (posVec (σ * e)) (negVec (b * (σ * e))) *
      vecDet (negVec (b * (σ * e))) (negVec (b * e)) * vecDet (negVec (b * e)) (posVec (σ * e))
    rw [vecDet_posVec_negVec (by positivity) (by positivity), vecDet_negVec_negVec (by positivity)
      (by positivity), vecDet_negVec_posVec (by positivity) (by positivity)]
    have a1 : ((b * e) ^ 2 - (b * (σ * e)) ^ 2) / (b * (σ * e) * (b * e)) < 0 := by
      refine div_neg_of_neg_of_pos ?_ (by positivity)
      have hb2 : 0 < b ^ 2 := by positivity
      nlinarith [mul_pos hb2 (mul_pos he2 (sub_pos.2 hσ2))]
    have a2 : 0 < ((σ * e) ^ 2 + (b * (σ * e)) ^ 2) / (σ * e * (b * (σ * e))) := by positivity
    have a3 : 0 < ((b * e) ^ 2 + (σ * e) ^ 2) / (b * e * (σ * e)) := by positivity
    nlinarith [mul_pos a2 a3, mul_pos (neg_pos.2 a1) (mul_pos a2 a3)]

/-- The points at infinity of the three vectors of every triangle of the strip follow each other
counterclockwise: the product of the three determinants is positive. -/
theorem annulusVertex_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) (p : ℤ × Fin 2) :
    0 < vecDet3 (annulusVertex ℓ β p 0) (annulusVertex ℓ β p 1) (annulusVertex ℓ β p 2) :=
  annulusTri_pos (Real.one_lt_exp_iff.2 (by linarith)) (Real.exp_pos _)
    (zpow_pos (Real.exp_pos _) _) p.2

/-- The cross-ratio of the four vertices around the diagonal of the annulus. -/
theorem annulusTri_shear_zero {σ b e : ℝ} (hσ : 1 < σ) (hb : 0 < b) (he : 0 < e) :
    -(vecDet (negVec (b * e)) (posVec e) * vecDet (posVec (σ * e)) (negVec (b * (σ * e)))) /
        (vecDet (posVec e) (posVec (σ * e)) * vecDet (negVec (b * (σ * e))) (negVec (b * e))) =
      σ ^ 2 * (1 + b ^ 2) ^ 2 / (b ^ 2 * (σ ^ 2 - 1) ^ 2) := by
  have hσ0 : 0 < σ := by linarith
  have hσ2 : σ ^ 2 - 1 ≠ 0 := by nlinarith
  have hσ2' : 1 - σ ^ 2 ≠ 0 := by nlinarith
  rw [vecDet_negVec_posVec (by positivity) he.ne', vecDet_posVec_negVec (by positivity)
    (by positivity), vecDet_posVec_posVec he.ne' (by positivity),
    vecDet_negVec_negVec (by positivity) (by positivity)]
  have n1 : e ^ 2 - (σ * e) ^ 2 ≠ 0 := by
    have e1 : e ^ 2 - (σ * e) ^ 2 = -(e ^ 2 * (σ ^ 2 - 1)) := by ring
    rw [e1]
    exact neg_ne_zero.2 (mul_ne_zero (by positivity) hσ2)
  have n2 : (b * e) ^ 2 - (b * (σ * e)) ^ 2 ≠ 0 := by
    have e1 : (b * e) ^ 2 - (b * (σ * e)) ^ 2 = -(b ^ 2 * e ^ 2 * (σ ^ 2 - 1)) := by ring
    rw [e1]
    exact neg_ne_zero.2 (mul_ne_zero (by positivity) hσ2)
  field_simp
  ring

/-- The cross-ratio of the four vertices around the diagonal of the annulus, read from the other
triangle. -/
theorem annulusTri_shear_zero' {σ b e : ℝ} (hσ : 1 < σ) (hb : 0 < b) (he : 0 < e) :
    -(vecDet (posVec (σ * e)) (negVec (b * (σ * e))) * vecDet (negVec (b * e)) (posVec e)) /
        (vecDet (negVec (b * (σ * e))) (negVec (b * e)) * vecDet (posVec e) (posVec (σ * e))) =
      σ ^ 2 * (1 + b ^ 2) ^ 2 / (b ^ 2 * (σ ^ 2 - 1) ^ 2) := by
  rw [← annulusTri_shear_zero hσ hb he, mul_comm (vecDet (posVec (σ * e)) _),
    mul_comm (vecDet (negVec (b * (σ * e))) _)]

/-- The cross-ratio of the four vertices around the second interior edge of the annulus. -/
theorem annulusTri_shear_one {σ b e : ℝ} (hσ : 1 < σ) (hb : 0 < b) (he : 0 < e) :
    -(vecDet (posVec e) (posVec (σ * e)) * vecDet (negVec (b * e)) (negVec (b * (σ⁻¹ * e)))) /
        (vecDet (posVec (σ * e)) (negVec (b * e)) * vecDet (negVec (b * (σ⁻¹ * e))) (posVec e)) =
      b ^ 2 * (σ ^ 2 - 1) ^ 2 / (σ ^ 2 + b ^ 2) ^ 2 := by
  have hσ0 : 0 < σ := by linarith
  rw [vecDet_posVec_posVec he.ne' (by positivity), vecDet_negVec_negVec (by positivity)
    (by positivity), vecDet_posVec_negVec (by positivity) (by positivity),
    vecDet_negVec_posVec (by positivity) he.ne']
  field_simp
  ring

/-- The cross-ratio of the four vertices around the second interior edge of the annulus, read
from the other triangle. -/
theorem annulusTri_shear_one' {σ b e : ℝ} (hσ : 1 < σ) (hb : 0 < b) (he : 0 < e) :
    -(vecDet (negVec (b * (σ * e))) (negVec (b * e)) *
          vecDet (posVec (σ * e)) (posVec (σ * (σ * e)))) /
        (vecDet (negVec (b * e)) (posVec (σ * e)) *
          vecDet (posVec (σ * (σ * e))) (negVec (b * (σ * e)))) =
      b ^ 2 * (σ ^ 2 - 1) ^ 2 / (σ ^ 2 + b ^ 2) ^ 2 := by
  have hσ0 : 0 < σ := by linarith
  rw [vecDet_negVec_negVec (by positivity) (by positivity), vecDet_posVec_posVec (by positivity)
    (by positivity), vecDet_negVec_posVec (by positivity) (by positivity),
    vecDet_posVec_negVec (by positivity) (by positivity)]
  field_simp
  ring

/-! ### The development of the strip -/

/-- Two triangles of the strip glued along a side have the same vectors at the two ends of this
side. -/
theorem annulusVertex_share (ℓ β : ℝ) (p : ℤ × Fin 2) (k : Fin 3) (q : ℤ × Fin 2) (l : Fin 3)
    (hne : (p, k) ≠ (q, l))
    (hs : cyclicSide annulusSide annulusShift p k = cyclicSide annulusSide annulusShift q l) :
    annulusVertex ℓ β q l = annulusVertex ℓ β p (k + 1) ∧
      annulusVertex ℓ β q (l + 1) = annulusVertex ℓ β p k := by
  have hσ0 : Real.exp (ℓ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hsub : ∀ n : ℤ, Real.exp (ℓ / 2) ^ (n - 1) = (Real.exp (ℓ / 2))⁻¹ * Real.exp (ℓ / 2) ^ n :=
    fun n => by rw [zpow_sub_one₀ hσ0, mul_comm]
  have hadd : ∀ n : ℤ, Real.exp (ℓ / 2) ^ (n + 1) = Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n :=
    fun n => by rw [zpow_add_one₀ hσ0, mul_comm]
  have hcan : ∀ n : ℤ, Real.exp (ℓ / 2) * ((Real.exp (ℓ / 2))⁻¹ * Real.exp (ℓ / 2) ^ n) =
      Real.exp (ℓ / 2) ^ n := fun n => by rw [← mul_assoc, mul_inv_cancel₀ hσ0, one_mul]
  obtain ⟨n, f⟩ := p
  rcases annulusCover_side_eq hne hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · simp only [annulusVertex, annulusTri, hsub, hcan]
    exact ⟨rfl, rfl⟩
  · simp only [annulusVertex, annulusTri, hadd]
    exact ⟨rfl, rfl⟩

/-- The developed triangles of the strip form a family of developed faces, for `ℓ > 0`. -/
theorem isDevelopedFamily_annulus {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) :
    IsDevelopedFamily (cyclicSide annulusSide annulusShift)
      (kleinFace (annulusVertex ℓ β) (annulusVertex_pos hℓ β))
      (kleinNorm (annulusVertex ℓ β) (annulusVertex_pos hℓ β))
      (fun e => (![Real.exp ℓ * (1 + Real.exp β) ^ 2 / (Real.exp β * (Real.exp ℓ - 1) ^ 2),
        Real.exp β * (Real.exp ℓ - 1) ^ 2 / (Real.exp ℓ + Real.exp β) ^ 2, 1, 1] :
          Fin 4 → ℝ) e.2) := by
  have hσ : 1 < Real.exp (ℓ / 2) := Real.one_lt_exp_iff.2 (by linarith)
  have hσ0 : Real.exp (ℓ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hb : 0 < Real.exp (β / 2) := Real.exp_pos _
  have eL : Real.exp ℓ = Real.exp (ℓ / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have eB : Real.exp β = Real.exp (β / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hsub : ∀ n : ℤ, Real.exp (ℓ / 2) ^ (n - 1) = (Real.exp (ℓ / 2))⁻¹ * Real.exp (ℓ / 2) ^ n :=
    fun n => by rw [zpow_sub_one₀ hσ0, mul_comm]
  have hadd : ∀ n : ℤ, Real.exp (ℓ / 2) ^ (n + 1) = Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n :=
    fun n => by rw [zpow_add_one₀ hσ0, mul_comm]
  refine isDevelopedFamily_kleinFace _ _ (annulusVertex_share ℓ β) ?_
  rintro ⟨n, f⟩ k q l hne hs
  have he : 0 < Real.exp (ℓ / 2) ^ n := zpow_pos (Real.exp_pos _) _
  rcases annulusCover_side_eq hne hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [eL, eB]
    exact (annulusTri_shear_zero hσ hb he).symm
  · rw [eL, eB]
    exact (annulusTri_shear_zero' hσ hb he).symm
  · rw [eL, eB]
    have h := annulusTri_shear_one hσ hb he
    simp only [annulusVertex, annulusTri, hsub]
    exact h.symm
  · rw [eL, eB]
    have h := annulusTri_shear_one' hσ hb he
    simp only [annulusVertex, annulusTri, hadd]
    exact h.symm

/-- The development of the strip of triangles in the upper half-plane, for the parameters
`ℓ > 0` and `β`: every triangle of the strip goes to the ideal triangle with vertices at the
points at infinity of its three vectors `Teichmuller.annulusVertex`.  For `ℓ ≤ 0` these vectors
do not span triangles, and the map is the constant map to the point `i`. -/
noncomputable def annulusDev (ℓ β : ℝ) : AnnulusCover → ℍ :=
  if hℓ : 0 < ℓ then (isDevelopedFamily_annulus hℓ β).dev else fun _ => UpperHalfPlane.I

/-- For `ℓ > 0` the development of the strip is the map glued from its developed triangles. -/
theorem annulusDev_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) :
    annulusDev ℓ β = (isDevelopedFamily_annulus hℓ β).dev :=
  dif_pos hℓ

/-- The development of the strip of triangles on the copy `p` of a triangle: the point with
barycentric coordinates `y` goes to the point of the quadratic form which is the combination,
with the coefficients `y`, of the squares of the linear forms of the three vertices. -/
theorem annulusDev_mk {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) (p : ℤ × Fin 2) (y : idealTriangle) :
    (annulusDev ℓ β (mk _ p y) : ℂ) =
      kleinTri (annulusVertex ℓ β p 0) (annulusVertex ℓ β p 1) (annulusVertex ℓ β p 2)
        ((y : Fin 3 → ℝ) 0) ((y : Fin 3 → ℝ) 1) ((y : Fin 3 → ℝ) 2) := by
  rw [annulusDev_of_pos hℓ]
  rfl

/-- The development of the strip of triangles is continuous. -/
theorem continuous_annulusDev (ℓ β : ℝ) : Continuous (annulusDev ℓ β) := by
  unfold annulusDev
  split_ifs with h
  · exact (isDevelopedFamily_annulus h β).continuous_dev
  · exact continuous_const

/-- The combination of the values of a function `φ` at the three vectors of a triangle of the
strip, with the barycentric coordinates of a point as coefficients, as a function on the strip:
for `φ v = v.1 ^ 2`, `v.1 * v.2` and `v.2 ^ 2` these are the three coefficients of the quadratic
form of the point. -/
noncomputable def annulusCoeff (ℓ β : ℝ) (φ : ℝ × ℝ → ℝ) : AnnulusCover → ℝ :=
  lift (kleinCoeff (annulusVertex ℓ β) φ) (kleinCoeff_glue (annulusVertex_share ℓ β) φ)

/-- The combination on the copy `p` of a triangle, at the point with barycentric coordinates `y`. -/
theorem annulusCoeff_mk (ℓ β : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℤ × Fin 2) (y : idealTriangle) :
    annulusCoeff ℓ β φ (mk _ p y) = (y : Fin 3 → ℝ) 0 * φ (annulusVertex ℓ β p 0) +
      (y : Fin 3 → ℝ) 1 * φ (annulusVertex ℓ β p 1) +
      (y : Fin 3 → ℝ) 2 * φ (annulusVertex ℓ β p 2) :=
  rfl

/-- The coefficients of the quadratic forms of the points of the strip are continuous. -/
theorem continuous_annulusCoeff (ℓ β : ℝ) (φ : ℝ × ℝ → ℝ) : Continuous (annulusCoeff ℓ β φ) := by
  refine continuous_lift _ fun p => ?_
  have c : ∀ i : Fin 3, Continuous fun y : idealTriangle => (y : Fin 3 → ℝ) i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  exact (((c 0).mul continuous_const).add ((c 1).mul continuous_const)).add
    ((c 2).mul continuous_const)

/-- The development of a point of the strip is the point of its quadratic form. -/
theorem annulusDev_eq_kleinPoint {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) (a : AnnulusCover) :
    (annulusDev ℓ β a : ℂ) = kleinPoint (annulusCoeff ℓ β (fun v => v.1 ^ 2) a)
      (annulusCoeff ℓ β (fun v => v.1 * v.2) a) (annulusCoeff ℓ β (fun v => v.2 ^ 2) a) := by
  obtain ⟨p, y, rfl⟩ := exists_rep a
  rw [annulusDev_of_pos hℓ]
  rfl

/-- A diagonal matrix multiplies the scale of the triangles of the annulus. -/
theorem mobVec_dil_annulusTri (σ b e t : ℝ) (f : Fin 2) (k : Fin 3) :
    mobVec (dil t) (annulusTri σ b e f k) = annulusTri σ b (Real.exp t * e) f k := by
  fin_cases f <;> fin_cases k <;>
    simp [annulusTri, mobVec_dil_posVec, mobVec_dil_negVec, mul_left_comm]

/-- The shift of the strip by `n` multiplies the vectors of the vertices by the diagonal matrix
with entries `exp (ℓ n / 2)` and `exp (-ℓ n / 2)`. -/
theorem annulusVertex_vadd (ℓ β : ℝ) (n m : ℤ) (f : Fin 2) (k : Fin 3) :
    annulusVertex ℓ β (n + m, f) k = mobVec (dil (ℓ * n / 2)) (annulusVertex ℓ β (m, f) k) := by
  have et : Real.exp (ℓ * n / 2) = Real.exp (ℓ / 2) ^ n := by
    rw [← Real.rpow_intCast, ← Real.exp_mul]
    congr 1
    ring
  rw [annulusVertex, annulusVertex, mobVec_dil_annulusTri, et,
    zpow_add₀ (Real.exp_pos _).ne' n m]

/-- The shift of the strip of triangles by `n` becomes, under the development, the dilation
`z ↦ exp (ℓ n) * z`. -/
theorem annulusDev_vadd {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) (n : ℤ) (a : AnnulusCover) :
    annulusDev ℓ β (n +ᵥ a) = dil (ℓ * n / 2) • annulusDev ℓ β a := by
  obtain ⟨⟨m, f⟩, y, rfl⟩ := exists_rep a
  apply UpperHalfPlane.ext
  obtain ⟨h1, h2, h3⟩ := vecDet3_ne_zero (annulusVertex_pos hℓ β (m, f))
  rw [vadd_mk, annulusDev_mk hℓ, smul_kleinTri (dil (ℓ * n / 2)) h1 h2 h3
    (idealTriangle_nonneg y.2 0) (idealTriangle_nonneg y.2 1) (idealTriangle_nonneg y.2 2)
    (by have := idealTriangle_sum_three y.2; have := idealTriangle_lt_one y.2 2; linarith)
    (by have := idealTriangle_sum_three y.2; have := idealTriangle_lt_one y.2 0; linarith)
    (by have := idealTriangle_sum_three y.2; have := idealTriangle_lt_one y.2 1; linarith)
    (annulusDev_mk hℓ β (m, f) y), annulusVertex_vadd, annulusVertex_vadd, annulusVertex_vadd]

/-- For `ℓ > 0` the development of the strip of triangles is a developing map of a hyperbolic
structure on the annulus: the covering transformations are the shifts, and the holonomy of the
shift by `1` is the dilation `z ↦ exp ℓ * z`. -/
theorem isDevelopment_annulusDev {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) :
    IsDevelopment annulusProj (annulusDev ℓ β) := by
  refine ⟨(isAddQuotientCoveringMap_cyclicProj annulusShift Fact.out).isCoveringMap,
    continuous_annulusDev ℓ β, fun a => ?_, fun a b hab => ?_⟩
  · rw [annulusDev_of_pos hℓ]
    exact (isDevelopedFamily_annulus hℓ β).exists_injOn_dev
      (sideLeTwo_cyclicSide annulusShift Fact.out) a
  · obtain ⟨n, rfl⟩ := annulusProj_eq_iff.1 hab.symm
    exact ⟨Homeomorph.vadd n, dil (ℓ * n / 2), rfl, fun c => cyclicProj_vadd _ _ n c,
      fun c => annulusDev_vadd hℓ β n c⟩

/-! ### Shear parameters -/

/-- The projection of the strip of triangles to the annulus is surjective. -/
theorem surjective_annulusProj : Function.Surjective annulusProj :=
  (isAddQuotientCoveringMap_cyclicProj annulusShift Fact.out).surjective

/-- The shear parameters of the hyperbolic structure of the annulus given by the development of
the strip with the parameters `ℓ` and `β`: `L (1 + B) ^ 2 / (B (L - 1) ^ 2)` along the diagonal
and `B (L - 1) ^ 2 / (L + B) ^ 2` along the other interior edge, where `L = exp ℓ` and
`B = exp β`, and `1` along the two boundary edges. -/
noncomputable def annulusShear (ℓ β : ℝ) : Fin 4 → ℝ :=
  ![Real.exp ℓ * (1 + Real.exp β) ^ 2 / (Real.exp β * (Real.exp ℓ - 1) ^ 2),
    Real.exp β * (Real.exp ℓ - 1) ^ 2 / (Real.exp ℓ + Real.exp β) ^ 2, 1, 1]

/-- The shear parameters of the developed annulus are positive. -/
theorem annulusShear_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) (e : Fin 4) : 0 < annulusShear ℓ β e := by
  have hL : 1 < Real.exp ℓ := Real.one_lt_exp_iff.2 hℓ
  have hB : 0 < Real.exp β := Real.exp_pos β
  have h1 : 0 < Real.exp ℓ - 1 := sub_pos.2 hL
  fin_cases e
  · exact div_pos (mul_pos (by linarith) (pow_pos (by linarith) 2)) (mul_pos hB (pow_pos h1 2))
  · exact div_pos (mul_pos hB (pow_pos h1 2)) (pow_pos (by linarith) 2)
  · exact one_pos
  · exact one_pos

/-- The boundary edges of the annulus are the edges `2` and `3`, where the shear parameters of
the developed annulus are `1`. -/
theorem annulusShear_of_isBoundaryEdge (ℓ β : ℝ) (e : Fin 4)
    (he : annulusTriangulation.IsBoundaryEdge e) : annulusShear ℓ β e = 1 := by
  fin_cases e
  · exfalso
    obtain ⟨p, -, huniq⟩ := he
    have a := huniq (0, 1) rfl
    have b := huniq (1, 2) rfl
    exact absurd (a.trans b.symm) (by decide)
  · exfalso
    obtain ⟨p, -, huniq⟩ := he
    have a := huniq (0, 2) rfl
    have b := huniq (1, 0) rfl
    exact absurd (a.trans b.symm) (by decide)
  · rfl
  · rfl

/-- For `ℓ > 0` the development of the strip sends every lifted face of the annulus onto an
ideal triangle, and two lifted faces that meet along an edge `e` onto two ideal triangles in the
relative position given by the number `Teichmuller.annulusShear ℓ β e`: the two conditions on
the lifted faces in the definition of the shear parameters. -/
theorem developedFaces_annulusDev {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) :
    (∀ (f : Fin 2) (J : idealTriangle → AnnulusCover),
      IsFaceLift annulusTriangulation annulusProj f J →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • annulusDev ℓ β (J y)) 0) ∧
    ∀ (f f' : Fin 2) (k k' : Fin 3), (f, k) ≠ (f', k') →
      annulusTriangulation.side f k = annulusTriangulation.side f' k' →
      ∀ J J' : idealTriangle → AnnulusCover, IsFaceLift annulusTriangulation annulusProj f J →
        IsFaceLift annulusTriangulation annulusProj f' J' →
        (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
          annulusTriangulation.faceMap f y = annulusTriangulation.faceMap f' y' → J y = J' y') →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • annulusDev ℓ β (J y)) k ∧
          Set.range (fun y => g • annulusDev ℓ β (J' y)) =
            shearedTriangle (annulusShear ℓ β (annulusTriangulation.side f k)) := by
  have hdev := isDevelopment_annulusDev hℓ β
  rw [annulusDev_of_pos hℓ] at hdev ⊢
  refine (isDevelopedFamily_annulus hℓ β).developedFaces (φ := Prod.snd) hdev
    (fun p y => rfl) (fun f => (0, f)) (fun f => rfl) ?_
  intro f f' k k' hne hs
  refine ⟨(0 + annulusShift f k - annulusShift f' k', f'), rfl, fun e => hne ?_, ?_, rfl⟩
  · rw [Prod.mk.injEq, Prod.mk.injEq] at e
    exact Prod.ext e.1.2 e.2
  · exact Prod.ext (by simp [cyclicSide]) hs

/-- For positive numbers `a` and `b` there is a number `s > 1` with
`s + s⁻¹ = a b + b / a + 1 / (a b)`; in polynomial form. -/
theorem exists_one_lt_sq_add_one_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ s : ℝ, 1 < s ∧ a * b * s ^ 2 + a * b = (a ^ 2 * b ^ 2 + b ^ 2 + 1) * s := by
  have hab : 0 < a * b := mul_pos ha hb
  set t := (a ^ 2 * b ^ 2 + b ^ 2 + 1) / (a * b) with ht
  have ht2 : 2 < t := by
    rw [ht, lt_div_iff₀ hab]
    nlinarith [sq_nonneg (a * b - 1), sq_pos_of_pos hb]
  have hd : 0 ≤ t ^ 2 - 4 := by nlinarith
  refine ⟨(t + Real.sqrt (t ^ 2 - 4)) / 2, by linarith [Real.sqrt_nonneg (t ^ 2 - 4)], ?_⟩
  have hsq := Real.sq_sqrt hd
  have hts : a ^ 2 * b ^ 2 + b ^ 2 + 1 = a * b * t := by
    rw [ht]
    field_simp
  rw [hts]
  set r := Real.sqrt (t ^ 2 - 4)
  have : a * b * (((t + r) / 2) ^ 2 + 1 - t * ((t + r) / 2)) = 0 := by
    have e : ((t + r) / 2) ^ 2 + 1 - t * ((t + r) / 2) = (r ^ 2 - (t ^ 2 - 4)) / 4 := by ring
    rw [e, hsq]
    ring
  linarith

/-- The structures of the annulus given by the developments of the strip fill the plane of the
shear parameters: for all positive numbers `a` and `b` there are parameters `ℓ > 0` and `β`
such that the shear parameters are `a ^ 2` along the diagonal and `b ^ 2` along the other
interior edge.  The parameter `ℓ` is then given by
`exp (ℓ / 2) + exp (-ℓ / 2) = a b + a⁻¹ b + a⁻¹ b⁻¹`. -/
theorem exists_annulusShear_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ℓ β : ℝ, 0 < ℓ ∧
      Real.exp (ℓ / 2) + Real.exp (-(ℓ / 2)) = a * b + a⁻¹ * b + a⁻¹ * b⁻¹ ∧
      annulusShear ℓ β = ![a ^ 2, b ^ 2, 1, 1] := by
  obtain ⟨s, hs, hR⟩ := exists_one_lt_sq_add_one_eq ha hb
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s ^ 2 - 1 := by nlinarith
  have hsb : 0 < s * b ^ 2 := mul_pos hs0 (pow_pos hb 2)
  -- the two factors `D = s - a b` and `N = a b s - 1` of `s b ^ 2` are positive
  obtain ⟨D, hDe⟩ : ∃ D : ℝ, D = s - a * b := ⟨_, rfl⟩
  obtain ⟨N, hNe⟩ : ∃ N : ℝ, N = a * b * s - 1 := ⟨_, rfl⟩
  have hDN : D * N = s * b ^ 2 := by
    rw [hDe, hNe]
    linear_combination hR
  have hD : 0 < D := by
    by_contra hneg
    have h1 : D ≤ 0 := not_lt.1 hneg
    have h2 : N ≤ 0 := by
      by_contra h3
      nlinarith [not_le.1 h3]
    rw [hDe] at h1
    rw [hNe] at h2
    nlinarith [mul_pos ha hb]
  have hN : 0 < N := (pos_iff_pos_of_mul_pos (hDN ▸ hsb)).1 hD
  have hB : 0 < s * N / D := div_pos (mul_pos hs0 hN) hD
  have h1 : 1 + s * N / D = a * b * (s ^ 2 - 1) / D := by
    rw [eq_div_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne', hDe, hNe]
    ring
  have h2 : s ^ 2 + s * N / D = s * (s ^ 2 - 1) / D := by
    rw [eq_div_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne', hDe, hNe]
    ring
  have e1 : s ^ 2 * (1 + s * N / D) ^ 2 / (s * N / D * (s ^ 2 - 1) ^ 2) = a ^ 2 := by
    have e : s ^ 2 * (a * b * (s ^ 2 - 1) / D) ^ 2 / (s * N / D * (s ^ 2 - 1) ^ 2) =
        a ^ 2 * (s * b ^ 2) / (D * N) := by
      field_simp
    rw [h1, e, hDN, mul_div_assoc, div_self hsb.ne', mul_one]
  have e2 : s * N / D * (s ^ 2 - 1) ^ 2 / (s ^ 2 + s * N / D) ^ 2 = b ^ 2 := by
    have e : s * N / D * (s ^ 2 - 1) ^ 2 / (s * (s ^ 2 - 1) / D) ^ 2 = D * N / s := by
      field_simp
    rw [h2, e, hDN, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hs0.ne']
  have hℓ : 0 < 2 * Real.log s := mul_pos two_pos (Real.log_pos hs)
  have eL : Real.exp (2 * Real.log s) = s ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hs0, sq]
  have eh : Real.exp (2 * Real.log s / 2) = s := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hs0]
  refine ⟨2 * Real.log s, Real.log (s * N / D), hℓ, ?_, ?_⟩
  · rw [Real.exp_neg, eh]
    field_simp
    linear_combination hR
  · rw [annulusShear, eL, Real.exp_log hB, e1, e2]

end Teichmuller
