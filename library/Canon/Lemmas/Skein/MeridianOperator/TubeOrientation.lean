/-
Every orientation of the complement of a knot is that of the collar of some tube.
-/
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Skein.MeridianOperator.TubeCollar
import Canon.Lemmas.Surface.TorusOrientation
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Tubes whose collar carries a given orientation

Conjugating the discs of a tube of a knot inverts the first circle of its collar, hence reverses
the orientation that the collar carries to the complement of the knot.  So for each orientation of
the complement some tube gives an end collar for that orientation.

## Main results

* `Skein.tubeCollar_conj`: the collar of the conjugate tube.
* `Skein.exists_isCollarOfEnd_tubeCollar`: every orientation of the complement is carried by the
  collar of some tube.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The collar of the conjugate tube is the collar of the tube with the first circle inverted. -/
theorem tubeCollar_conj (T : Knot.Tube K) :
    tubeCollar T.conj =
      tubeCollar T ∘ Prod.map (Prod.map (fun z : Circle => z⁻¹) id) (id : ℝ → ℝ) := by
  funext p
  apply Subtype.ext
  rw [comp_apply, coe_tubeCollar, coe_tubeCollar, Knot.Tube.conj_apply]
  rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj]
  rfl

/-- Inverting the first circle reverses the orientation of the thickened torus at each point. -/
theorem preservesAt_neg_prodMap_inv_fst (q : (Circle × Circle) × ℝ) :
    (thickenedOrientation Surface.torusOrientation).PreservesAt
      (-thickenedOrientation Surface.torusOrientation)
      (Prod.map (Prod.map (fun z : Circle => z⁻¹) id) (id : ℝ → ℝ)) q := by
  have hinv : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => z⁻¹) q.1.1 :=
    (contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero
  have h1 : Surface.torusOrientation.PreservesAt (-Surface.torusOrientation)
      (Prod.map (fun z : Circle => z⁻¹) (id : Circle → Circle)) q.1 := by
    rw [Surface.torusOrientation, ← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.PreservesAt.prodMap
      (Surface.reverses_circleOrientation_inv q.1.1) (Manifold.Orientation.preservesAt_id _ q.1.2)
      hinv mdifferentiableAt_id
  rw [thickenedOrientation, ← Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.PreservesAt.prodMap h1 (Manifold.Orientation.preservesAt_id _ q.2)
    (hinv.prodMap mdifferentiableAt_id) mdifferentiableAt_id

/-- **Every orientation of the complement of a knot is that of the collar of a tube**: for each
orientation some tube of the knot gives an end collar, the torus with its standard orientation. -/
theorem exists_isCollarOfEnd_tubeCollar
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) K.complement) :
    ∃ T : Knot.Tube K, IsCollarOfEnd Surface.torusOrientation o (tubeCollar T) := by
  obtain ⟨T, -⟩ := Knot.Tube.exists_closedTube_subset_sphere K isOpen_univ (subset_univ _)
  rcases isCollarOfEnd_tubeCollar_or_neg T o with h | h
  · exact ⟨T, h⟩
  rcases isCollarOfEnd_tubeCollar_or_neg T.conj o with h' | h'
  · exact ⟨T.conj, h'⟩
  exfalso
  set p : (Circle × Circle) × ℝ := ((1, 1), 0)
  have hinv : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Prod.map (fun z : Circle => z⁻¹) id) (id : ℝ → ℝ)) :=
    ((contMDiff_inv (𝓡 1) ∞).prodMap (contMDiff_id (I := 𝓡 1) (M := Circle))).prodMap
      contMDiff_id
  have h1 := h'.2.2.1 p
  rw [tubeCollar_conj] at h1
  have h2 := (h.2.2.1 _).of_neg_right.comp
    (preservesAt_neg_prodMap_inv_fst p) ((h.1 _).mdifferentiableAt (by simp))
    (hinv.mdifferentiableAt (by simp))
  exact h2.not_neg h1

end Skein
