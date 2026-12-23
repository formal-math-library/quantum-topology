/-
Existence and uniqueness of the peripheral action of a knot.
-/
import Canon.Skein.PeripheralAction
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Skein.MeridianOperator.TubeIndependence
import Canon.Lemmas.Skein.MeridianOperator.TubeOrientation

/-!
# The peripheral action of a knot

Some zero-framed tube of a knot gives a collar that is compatible with the orientations, and all
of them give one action, so a knot has exactly one peripheral action.

## Main results

* `Skein.exists_isKnotPeripheralAction`: every knot has a peripheral action.
* `Skein.IsKnotPeripheralAction.unique`: it is the only one.
* `Skein.existsUnique_isKnotPeripheralAction`: both together.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Skein

/-- Every knot has a peripheral action: some zero-framed tube gives a compatible collar. -/
theorem exists_isKnotPeripheralAction
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (R : Type*) [CommRing R]
    (A : Rˣ) : ∃ ρ, IsKnotPeripheralAction K A ρ := by
  obtain ⟨T, hT, -, -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  set o := (Manifold.sphereOrientation 3).restrictOpens K.complement
  rcases isCollarOfEnd_tubeCollar_or_neg T o with h | h
  · exact ⟨_, T, hT, h, rfl⟩
  rcases isCollarOfEnd_tubeCollar_or_neg T.conj o with h' | h'
  · exact ⟨_, T.conj, (Knot.Tube.isZeroFramed_conj_iff T).2 hT, h', rfl⟩
  exfalso
  set p : (Circle × Circle) × ℝ := ((1, 1), 0)
  have hinv : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Prod.map (fun z : Circle => z⁻¹) id) (id : ℝ → ℝ)) :=
    ((contMDiff_inv (𝓡 1) ∞).prodMap (contMDiff_id (I := 𝓡 1) (M := Circle))).prodMap
      contMDiff_id
  have h1 := h'.2.2.1 p
  rw [tubeCollar_conj] at h1
  exact ((h.2.2.1 _).of_neg_right.comp (preservesAt_neg_prodMap_inv_fst p)
    ((h.1 _).mdifferentiableAt (by simp)) (hinv.mdifferentiableAt (by simp))).not_neg h1

/-- A knot has only one peripheral action: it does not depend on the zero-framed tube. -/
theorem IsKnotPeripheralAction.unique
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {R : Type*} [CommRing R]
    {A : Rˣ} {ρ ρ'} (hρ : IsKnotPeripheralAction K A ρ)
    (hρ' : IsKnotPeripheralAction K A ρ') : ρ = ρ' := by
  obtain ⟨T, hT, h, rfl⟩ := hρ
  obtain ⟨T', hT', h', rfl⟩ := hρ'
  show (collarAction h R A).comp _ = (collarAction h' R A).comp _
  rw [collarAction_eq_of_isZeroFramed hT hT' h h']

/-- Every knot has exactly one peripheral action. -/
theorem existsUnique_isKnotPeripheralAction
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (R : Type*) [CommRing R]
    (A : Rˣ) : ∃! ρ, IsKnotPeripheralAction K A ρ := by
  obtain ⟨ρ, hρ⟩ := exists_isKnotPeripheralAction K R A
  exact ⟨ρ, hρ, fun _ h => h.unique hρ⟩

end Skein

end
