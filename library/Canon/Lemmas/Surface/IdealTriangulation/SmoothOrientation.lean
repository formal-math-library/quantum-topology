/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation

/-!
# A smooth ideal triangulation determines the orientation

The faces of a smooth ideal triangulation are immersed triangles whose sides follow each other
counterclockwise for the orientation of the surface.  So the triangulation is compatible with
one orientation at most, and a triangulation with a face is never smooth for an orientation and
for its reverse.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.orientation_eq`: the orientation is determined.
* `Surface.IdealTriangulation.IsSmooth.not_neg`: the reversed orientation is not compatible.
-/

open scoped Manifold ContDiff Topology
open Module

namespace Surface.IdealTriangulation

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Every point of the ideal triangle is the image of a point of the plane under the affine
parametrisation of the triangle. -/
theorem exists_planeToTriangle_eq (y : idealTriangle) :
    ∃ p : EuclideanSpace ℝ (Fin 2), planeToTriangle p = y := by
  refine ⟨!₂[(y : Fin 3 → ℝ) 1, (y : Fin 3 → ℝ) 2], ?_⟩
  have hs := idealTriangle_sum_three y.2
  funext i
  fin_cases i
  · change 1 - (y : Fin 3 → ℝ) 1 - (y : Fin 3 → ℝ) 2 = (y : Fin 3 → ℝ) 0
    linarith
  · rfl
  · rfl

/-- **A smooth ideal triangulation determines the orientation of the surface.**  It is
compatible with one orientation at most: at every point of a face, both orientations are that
of the image of the standard basis of the plane under the differential of the face. -/
theorem IsSmooth.orientation_eq {o o' : Manifold.Orientation I S} {T : IdealTriangulation S F E}
    (h : T.IsSmooth I o) (h' : T.IsSmooth I o') : o = o' := by
  obtain ⟨hd, hg⟩ := h
  obtain ⟨_, hg'⟩ := h'
  have key : ∀ x, o.toFun x = o'.toFun x := by
    intro x
    obtain ⟨f, y, rfl⟩ := T.exists_faceMap_eq x
    obtain ⟨p, hp⟩ := exists_planeToTriangle_eq y
    have hpm : planeToTriangle p ∈ idealTriangle := hp ▸ y.2
    have hy : (⟨planeToTriangle p, hpm⟩ : idealTriangle) = y := Subtype.ext hp
    obtain ⟨g, hgf, -, hgb⟩ := hg f
    obtain ⟨g', hgf', -, hgb'⟩ := hg' f
    obtain ⟨b, hb1, hb2⟩ := hgb p hpm
    obtain ⟨b', hb1', hb2'⟩ := hgb' p hpm
    have hgg : g p = g' p := by rw [hgf p hpm, hgf' p hpm]
    have hm : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
        (planeToTriangle ⁻¹' idealTriangle) p
        = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g'
          (planeToTriangle ⁻¹' idealTriangle) p :=
      mfderivWithin_congr (fun q hq => by rw [hgf q hq, hgf' q hq]) hgg
    have hbi : ∀ i, (b i : E') = (b' i : E') := fun i => by
      rw [hb1 i, hb1' i]
      exact DFunLike.congr_fun hm _
    have hu : g p = T.faceMap f y := by rw [hgf p hpm, hy]
    have hu' : g' p = T.faceMap f y := by rw [hgf' p hpm, hy]
    generalize g p = u at hu b hb1 hb2 hbi
    generalize g' p = u' at hu' b' hb1' hb2' hbi
    subst hu
    subst hu'
    rw [← hb2, ← hb2', Basis.eq_of_apply_eq hbi]
  cases o
  cases o'
  congr
  funext x
  exact key x

/-- **The reversed orientation is not compatible.**  A triangulation with at least one face
which is smooth for an orientation is not smooth for the reversed orientation: the sides of its
faces follow each other counterclockwise, not clockwise. -/
theorem IsSmooth.not_neg [Nonempty F] {o : Manifold.Orientation I S}
    {T : IdealTriangulation S F E} (h : T.IsSmooth I o) : ¬ T.IsSmooth I (-o) := by
  intro h'
  obtain ⟨f⟩ := ‹Nonempty F›
  have x : S := T.faceMap f ⟨![1 / 3, 1 / 3, 1 / 3], by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
    · fin_cases i <;> norm_num⟩
  have hx : (-o).toFun x = o.toFun x := by rw [h'.orientation_eq h]
  exact Module.Ray.ne_neg_self (o.toFun x) hx.symm

end Surface.IdealTriangulation
