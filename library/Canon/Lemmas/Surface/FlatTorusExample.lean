/-
Homeomorphisms and curves of the flat torus.
-/
import Canon.Surface.Homeotopy
import Canon.Surface.Multicurve
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferentiable
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.Manifold.FlatTorusMatrix
import Canon.Lemmas.Surface.Curve
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Translations, the quarter turn, meridian and longitude of the flat torus

The translations and the quarter turn of the flat torus as orientation-preserving homeomorphisms,
the two coordinate circles, which are not isotopic and which the quarter turn exchanges, and a
map of order six which does not exchange them.
-/

namespace Surface.FlatTorusExample

open Manifold Set
open scoped Manifold ContDiff

noncomputable section

/-- A homeomorphism from an orientation-preserving diffeomorphism of the torus. -/
def member (f : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ FlatTorus 2)
    (hf : (FlatTorus.orientation 2).Preserves (FlatTorus.orientation 2) f) :
    homeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  ⟨f.toHomeomorph, Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt
    (fun x _ => f.mdifferentiable (by simp) x) fun x _ => hf x,
    fun x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx,
    Set.image_empty _⟩

/-- The translation by `a`. -/
def translation (a : FlatTorus 2) :
    homeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  member (FlatTorus.addDiffeo a) (FlatTorus.preserves_addDiffeo a)

/-- The matrix with rows `(0, -1)` and `(1, 0)`. -/
def quarterMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The quarter turn. -/
def quarterTurn :
    homeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  member (FlatTorus.matrixDiffeo quarterMatrix) (FlatTorus.preserves_matrixDiffeo quarterMatrix)

/-- The coordinates of the torus. -/
def toCircles : FlatTorus 2 ≃ₜ Circle × Circle :=
  (Homeomorph.piFinTwo fun _ => AddCircle (1 : ℝ)).trans
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero))

/-- The meridian of the flat torus. -/
def meridian : Set (FlatTorus 2) := toCircles ⁻¹' {p | p.2 = 1}

/-- The longitude of the flat torus. -/
def longitude : Set (FlatTorus 2) := toCircles ⁻¹' {p | p.1 = 1}

/-- The meridian is where the second coordinate vanishes. -/
theorem mem_meridian {q : FlatTorus 2} : q ∈ meridian ↔ q 1 = 0 := by
  show AddCircle.homeomorphCircle one_ne_zero (q 1) = 1 ↔ _
  rw [← AddCircle.toCircle_zero (T := (1 : ℝ)),
    ← AddCircle.homeomorphCircle_apply one_ne_zero,
    (AddCircle.homeomorphCircle one_ne_zero).injective.eq_iff]

/-- The longitude is where the first coordinate vanishes. -/
theorem mem_longitude {q : FlatTorus 2} : q ∈ longitude ↔ q 0 = 0 := by
  show AddCircle.homeomorphCircle one_ne_zero (q 0) = 1 ↔ _
  rw [← AddCircle.toCircle_zero (T := (1 : ℝ)),
    ← AddCircle.homeomorphCircle_apply one_ne_zero,
    (AddCircle.homeomorphCircle one_ne_zero).injective.eq_iff]

/-- The quarter turn carries the meridian to the longitude. -/
theorem quarterTurn_image : quarterTurn.1 '' meridian = longitude := by
  ext q
  have hval : ∀ p : FlatTorus 2, quarterTurn.1 p 0 = -(p 1) ∧ quarterTurn.1 p 1 = p 0 := fun p =>
    ⟨show ∑ j, quarterMatrix.1 0 j • p j = _ by simp [quarterMatrix, Fin.sum_univ_two],
      show ∑ j, quarterMatrix.1 1 j • p j = _ by simp [quarterMatrix, Fin.sum_univ_two]⟩
  refine ⟨fun ⟨p, hp, e⟩ => mem_longitude.2 ?_, fun hq => ?_⟩
  · rw [← e, (hval p).1, mem_meridian.1 hp, neg_zero]
  · obtain ⟨p, rfl⟩ := quarterTurn.1.surjective q
    refine ⟨p, mem_meridian.2 ?_, rfl⟩
    rw [← neg_eq_zero, ← (hval p).1]
    exact mem_longitude.1 hq

/-- Meridian and longitude of the flat torus are not isotopic. -/
theorem not_isotopicB_meridian_longitude : ¬ IsotopicB meridian longitude := by
  intro h
  refine not_isotopic_torus_meridian_longitude ?_
  have h' := h.image toCircles
  rwa [meridian, longitude, toCircles.image_preimage, toCircles.image_preimage] at h'

/-- The matrix with rows `(0, -1)` and `(1, 1)`. -/
def sixthMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- The linear map of order six. -/
def sixthTurn :
    homeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  member (FlatTorus.matrixDiffeo sixthMatrix) (FlatTorus.preserves_matrixDiffeo sixthMatrix)

/-- The map of order six sends `(x, y)` to `(-y, x + y)`. -/
theorem sixthTurn_apply (p : FlatTorus 2) :
    sixthTurn.1 p 0 = -(p 1) ∧ sixthTurn.1 p 1 = p 0 + p 1 :=
  ⟨show ∑ j, sixthMatrix.1 0 j • p j = _ by simp [sixthMatrix, Fin.sum_univ_two],
    show ∑ j, sixthMatrix.1 1 j • p j = _ by simp [sixthMatrix, Fin.sum_univ_two]⟩

/-- The linear map of order six carries the meridian to the longitude. -/
theorem sixthTurn_image : sixthTurn.1 '' meridian = longitude := by
  ext q
  refine ⟨fun ⟨p, hp, e⟩ => mem_longitude.2 ?_, fun hq => ?_⟩
  · rw [← e, (sixthTurn_apply p).1, mem_meridian.1 hp, neg_zero]
  · obtain ⟨p, rfl⟩ := sixthTurn.1.surjective q
    refine ⟨p, mem_meridian.2 ?_, rfl⟩
    rw [← neg_eq_zero, ← (sixthTurn_apply p).1]
    exact mem_longitude.1 hq

/-- The linear map of order six does not carry the longitude to a curve isotopic to the
meridian: the shear which carries the one to the image of the other fixes the meridian. -/
theorem not_isotopicB_sixthTurn_longitude : ¬ IsotopicB (sixthTurn.1 '' longitude) meridian := by
  intro h
  let M : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let U : FlatTorus 2 ≃ₜ FlatTorus 2 := (FlatTorus.matrixDiffeo M).toHomeomorph
  have hU : ∀ p : FlatTorus 2, U p 0 = p 0 + p 1 ∧ U p 1 = p 1 := fun p =>
    ⟨show ∑ j, M.1 0 j • p j = _ by simp [M, Fin.sum_univ_two],
      show ∑ j, M.1 1 j • p j = _ by simp [M, Fin.sum_univ_two]⟩
  have hm : U '' meridian = meridian := by
    ext q
    refine ⟨fun ⟨p, hp, e⟩ => mem_meridian.2 (by rw [← e, (hU p).2, mem_meridian.1 hp]),
      fun hq => ?_⟩
    obtain ⟨p, rfl⟩ := U.surjective q
    exact ⟨p, mem_meridian.2 (by rw [← (hU p).2, mem_meridian.1 hq]), rfl⟩
  have hl : U '' (sixthTurn.1 '' longitude) = longitude := by
    ext q
    refine ⟨fun ⟨_, ⟨p, hp, rfl⟩, e⟩ => mem_longitude.2 ?_, fun hq => ?_⟩
    · rw [← e, (hU _).1, (sixthTurn_apply p).1, (sixthTurn_apply p).2, mem_longitude.1 hp]
      simp
    · obtain ⟨r, rfl⟩ := U.surjective q
      obtain ⟨p, rfl⟩ := sixthTurn.1.surjective r
      refine ⟨_, ⟨p, mem_longitude.2 ?_, rfl⟩, rfl⟩
      have := mem_longitude.1 hq
      rw [(hU _).1, (sixthTurn_apply p).1, (sixthTurn_apply p).2] at this
      simpa using this
  have h' := h.image U
  rw [hm, hl] at h'
  exact not_isotopicB_meridian_longitude h'.symm

end

end Surface.FlatTorusExample
