/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.QuantumTrace.Lead.CutArcTrans
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.Lemmas.Surface.ModelTriangle

/-!
# Straight chords of the model triangle

The straight segment between a point of a side of the triangle of barycentric coordinates and a
point of another side is a regular arc of the triangle (`Surface.IdealRealization.IsFaceArc`).
In the model triangle it gives an arc with explicit end points, which is smooth and regular,
injective, and meets the boundary exactly at its two ends, on the two given sides.

## Main definitions

* `Surface.chordPoint A B τ`: the point at the parameter `τ` of the segment from `A` to `B`, in
  barycentric coordinates.
* `Surface.ModelTriangle.chordArc A B`: the arc of the model triangle along this segment.

## Main statements

* `Surface.isFaceArc_chordPoint`: a chord between two different sides is a regular arc of a face.
* `Surface.ModelTriangle.chordArc_zero`, `Surface.ModelTriangle.chordArc_one`: the end points
  of the arc.
* `Surface.ModelTriangle.contMDiffOn_chordArc`,
  `Surface.ModelTriangle.mfderivWithin_chordArc_ne_zero`,
  `Surface.ModelTriangle.injOn_chordArc`, `Surface.ModelTriangle.chordArc_mem_boundary_iff`,
  `Surface.ModelTriangle.chordArc_zero_mem_edgeSet`,
  `Surface.ModelTriangle.chordArc_one_mem_edgeSet`: the arc is a regular arc from a side to a
  side.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Surface

open IdealRealization

/-- The point at the time `τ` of the straight segment from `A` to `B`, in barycentric
coordinates. -/
def chordPoint (A B : Fin 3 → ℝ) (τ : ℝ) : Fin 3 → ℝ := fun i => (1 - τ) * A i + τ * B i

@[simp]
theorem chordPoint_apply (A B : Fin 3 → ℝ) (τ : ℝ) (i : Fin 3) :
    chordPoint A B τ i = (1 - τ) * A i + τ * B i := rfl

@[simp]
theorem chordPoint_zero (A B : Fin 3 → ℝ) : chordPoint A B 0 = A := by
  funext i
  simp

@[simp]
theorem chordPoint_one (A B : Fin 3 → ℝ) : chordPoint A B 1 = B := by
  funext i
  simp

section

variable {a b : Fin 3} {A B : Fin 3 → ℝ}

/-- The coordinates of a point of the side `a` other than the coordinate which vanishes on the
side are positive. -/
theorem idealTriangle_pos_of_ne (hA : A ∈ idealTriangle) (hA0 : A (a + 2) = 0) {i : Fin 3}
    (hi : i ≠ a + 2) : 0 < A i := by
  have h := idealTriangle_pos_of_side hA hA0
  have hcases : ∀ a i : Fin 3, i ≠ a + 2 → i = a ∨ i = a + 1 := by decide
  rcases hcases a i hi with rfl | rfl
  · exact h.1
  · exact h.2

/-- The points of a chord between two points of the triangle are points of the triangle. -/
theorem chordPoint_mem (hA : A ∈ idealTriangle) (hB : B ∈ idealTriangle) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : chordPoint A B τ ∈ idealTriangle := by
  have h1 : 0 ≤ 1 - τ := by linarith [hτ.2]
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · exact add_nonneg (mul_nonneg h1 (idealTriangle_nonneg hA i))
      (mul_nonneg hτ.1 (idealTriangle_nonneg hB i))
  · have hsA := hA.1.2
    have hsB := hB.1.2
    rw [Fin.sum_univ_three] at hsA hsB ⊢
    simp only [chordPoint_apply]
    linear_combination (1 - τ) * hsA + τ * hsB
  · have hA1 := idealTriangle_lt_one hA i
    have hB1 := idealTriangle_lt_one hB i
    refine ne_of_lt ?_
    rw [chordPoint_apply]
    have h2 : (1 - τ) * A i ≤ 1 - τ := by nlinarith
    have h3 : τ * B i ≤ τ := by nlinarith [hτ.1]
    rcases le_or_gt τ (1 / 2) with h | h
    · have h4 : (1 - τ) * A i < 1 - τ := by nlinarith
      linarith
    · have h4 : τ * B i < τ := by nlinarith
      linarith

/-- **A chord between two sides is a regular arc of a face.**  The straight segment from a
point of the side `a` of a triangle to a point of another side `b` is a regular arc of every
face whose sides are glued to no other side. -/
theorem isFaceArc_chordPoint {F E : Type*} {side : F → Fin 3 → E} {f : F}
    (hb : ∀ j, IsBoundarySide side f j) (hab : a ≠ b) (hA : A ∈ idealTriangle)
    (hB : B ∈ idealTriangle) (hA0 : A (a + 2) = 0) (hB0 : B (b + 2) = 0) :
    IsFaceArc side f (chordPoint A B) where
  contDiff := fun i => by
    change ContDiff ℝ ∞ fun τ : ℝ => (1 - τ) * A i + τ * B i
    fun_prop
  sum_eq := fun τ => by
    have hsA := hA.1.2
    have hsB := hB.1.2
    rw [Fin.sum_univ_three] at hsA hsB
    simp only [chordPoint_apply]
    linear_combination (1 - τ) * hsA + τ * hsB
  mem := fun τ hτ => chordPoint_mem hA hB hτ
  deriv_ne := fun τ _ => ⟨a + 2, by
    have hBa : 0 < B (a + 2) :=
      idealTriangle_pos_of_ne hB hB0 fun h => hab (add_right_cancel h)
    have hd : HasDerivAt (fun s : ℝ => chordPoint A B s (a + 2)) (B (a + 2)) τ := by
      have h := ((hasDerivAt_id τ).const_sub 1).mul_const (A (a + 2)) |>.add
        ((hasDerivAt_id τ).mul_const (B (a + 2)))
      simp only [hA0, mul_zero, zero_add, one_mul] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [hA0])
    rw [hd.deriv]
    exact hBa.ne'⟩
  injOn := fun τ _ τ' _ h => by
    have hBa : 0 < B (a + 2) :=
      idealTriangle_pos_of_ne hB hB0 fun h => hab (add_right_cancel h)
    have h' := congrFun h (a + 2)
    simp only [chordPoint_apply, hA0, mul_zero, zero_add] at h'
    exact mul_right_cancel₀ hBa.ne' h'
  eq_zero_iff := fun τ hτ => by
    constructor
    · rintro ⟨j, hj⟩
      by_contra hne
      rw [not_or] at hne
      have h0 : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hne.1)
      have h1 : 0 < 1 - τ := sub_pos.2 (lt_of_le_of_ne hτ.2 hne.2)
      have hAj := idealTriangle_nonneg hA j
      have hBj := idealTriangle_nonneg hB j
      rw [chordPoint_apply] at hj
      have hA' : A j = 0 := by nlinarith
      have hB' : B j = 0 := by nlinarith
      have ja : j = a + 2 := by
        by_contra h
        exact (idealTriangle_pos_of_ne hA hA0 h).ne' hA'
      have jb : j = b + 2 := by
        by_contra h
        exact (idealTriangle_pos_of_ne hB hB0 h).ne' hB'
      exact hab (add_right_cancel (ja.symm.trans jb))
    · rintro (rfl | rfl)
      · exact ⟨a + 2, by simp [hA0]⟩
      · exact ⟨b + 2, by simp [hB0]⟩
  boundary₀ := fun j _ => hb j
  boundary₁ := fun j _ => hb j

end

namespace ModelTriangle

/-- The arc of the model triangle along the straight segment from `A` to `B`. -/
def chordArc (A B : Fin 3 → ℝ) : ℝ → ModelTriangle.{u} :=
  faceCurve modelTriangleSide.{u} PUnit.unit (chordPoint A B)

variable {a b : Fin 3} {A B : Fin 3 → ℝ}

/-- Every side of the model triangle is glued to no other side. -/
theorem isBoundarySide_modelTriangleSide (j : Fin 3) :
    IsBoundarySide modelTriangleSide.{u} PUnit.unit j :=
  fun _ hq => Prod.ext (Subsingleton.elim _ _) hq

/-- The chord between two different sides is a regular arc of the face of the model triangle. -/
theorem isFaceArc_chordPoint (hab : a ≠ b) (hA : A ∈ idealTriangle) (hB : B ∈ idealTriangle)
    (hA0 : A (a + 2) = 0) (hB0 : B (b + 2) = 0) :
    IsFaceArc modelTriangleSide.{u} PUnit.unit (chordPoint A B) :=
  Surface.isFaceArc_chordPoint isBoundarySide_modelTriangleSide hab hA hB hA0 hB0

/-- The arc along a chord starts at its first point. -/
theorem chordArc_zero (hA : A ∈ idealTriangle) :
    chordArc.{u} A B 0 = IdealRealization.mk modelTriangleSide PUnit.unit ⟨A, hA⟩ := by
  have h : chordPoint A B 0 ∈ idealTriangle := by rwa [chordPoint_zero]
  rw [chordArc, faceCurve_of_mem PUnit.unit h]
  congr 1
  exact Subtype.ext (chordPoint_zero A B)

/-- The arc along a chord ends at its second point. -/
theorem chordArc_one (hB : B ∈ idealTriangle) :
    chordArc.{u} A B 1 = IdealRealization.mk modelTriangleSide PUnit.unit ⟨B, hB⟩ := by
  have h : chordPoint A B 1 ∈ idealTriangle := by rwa [chordPoint_one]
  rw [chordArc, faceCurve_of_mem PUnit.unit h]
  congr 1
  exact Subtype.ext (chordPoint_one A B)

/-- The arc along a chord between two different sides is smooth on `[0, 1]`. -/
theorem contMDiffOn_chordArc (hab : a ≠ b) (hA : A ∈ idealTriangle) (hB : B ∈ idealTriangle)
    (hA0 : A (a + 2) = 0) (hB0 : B (b + 2) = 0) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (chordArc.{u} A B) (Icc 0 1) := fun τ hτ =>
  have hx := isFaceArc_chordPoint.{u} hab hA hB hA0 hB0
  (mfderivWithin_faceCurve_ne_zero PUnit.unit hx.contDiff hx.sum_eq hx.mem hτ
    (uniqueDiffOn_Icc_zero_one τ hτ) (hx.deriv_ne τ hτ)).1

/-- The arc along a chord between two different sides is regular on `[0, 1]`. -/
theorem mfderivWithin_chordArc_ne_zero (hab : a ≠ b) (hA : A ∈ idealTriangle)
    (hB : B ∈ idealTriangle) (hA0 : A (a + 2) = 0) (hB0 : B (b + 2) = 0) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (chordArc.{u} A B) (Icc 0 1) τ ≠ 0 :=
  have hx := isFaceArc_chordPoint.{u} hab hA hB hA0 hB0
  (mfderivWithin_faceCurve_ne_zero PUnit.unit hx.contDiff hx.sum_eq hx.mem hτ
    (uniqueDiffOn_Icc_zero_one τ hτ) (hx.deriv_ne τ hτ)).2

/-- The arc along a chord between two different sides is injective on `[0, 1]`. -/
theorem injOn_chordArc (hab : a ≠ b) (hA : A ∈ idealTriangle) (hB : B ∈ idealTriangle)
    (hA0 : A (a + 2) = 0) (hB0 : B (b + 2) = 0) : InjOn (chordArc.{u} A B) (Icc 0 1) :=
  (isFaceArc_chordPoint.{u} hab hA hB hA0 hB0).injOn_faceCurve sideLeTwo_modelTriangleSide

/-- The arc along a chord between two different sides meets the boundary of the model triangle
exactly at its two ends. -/
theorem chordArc_mem_boundary_iff (hab : a ≠ b) (hA : A ∈ idealTriangle)
    (hB : B ∈ idealTriangle) (hA0 : A (a + 2) = 0) (hB0 : B (b + 2) = 0) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    chordArc.{u} A B τ ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ↔ τ = 0 ∨ τ = 1 :=
  (isFaceArc_chordPoint.{u} hab hA hB hA0 hB0).faceCurve_mem_boundary_iff hτ

/-- The arc along a chord from a point of the side `a` starts on the edge `a`. -/
theorem chordArc_zero_mem_edgeSet (hA : A ∈ idealTriangle) (hA0 : A (a + 2) = 0) :
    chordArc.{u} A B 0 ∈ triangulation.{u}.edgeSet a := by
  rw [chordArc_zero hA]
  exact (IdealTriangulation.faceMap_mem_edgeSet_side_iff triangulation.{u} ()
    (IdealTriangulation.side_unit_injective _) a ⟨A, hA⟩).2 hA0

/-- The arc along a chord to a point of the side `b` ends on the edge `b`. -/
theorem chordArc_one_mem_edgeSet (hB : B ∈ idealTriangle) (hB0 : B (b + 2) = 0) :
    chordArc.{u} A B 1 ∈ triangulation.{u}.edgeSet b := by
  rw [chordArc_one hB]
  exact (IdealTriangulation.faceMap_mem_edgeSet_side_iff triangulation.{u} ()
    (IdealTriangulation.side_unit_injective _) b ⟨B, hB⟩).2 hB0

end ModelTriangle

end Surface
