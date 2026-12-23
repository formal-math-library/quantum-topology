/-
The seams of a cut manifold as necks with coordinates.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndField
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndReference
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.NeckChart
import Canon.Lemmas.SeibergWitten.HalfTurnDual
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Form
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.EndCoordinates

/-!
# The necks of a cut manifold

The collar of a seam has coordinates in which the turned fields of a field with the direction of
the necks are the coordinate fields, and its periods are dense along the second coordinate.  On
the stretched necks the stretched form of a one-form which is `r` times the direction there is,
read in the turned fields, `r` times the first coordinate two-form.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_neckCoordinates`: the coordinates.
* `SeibergWitten.TorsionSide.TorusCut.dense_seamPeriods`: the periods are dense.
* `SeibergWitten.TorsionSide.TorusCut.Neck.stretchedForm_flatField`: the form there.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut

open Cylinder

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- **The periods of a seam are dense** along the second coordinate. -/
theorem dense_seamPeriods (k : Fin C.numSeams) :
    Dense ((fun l : Fin 3 → ℝ => l 1) '' (C.seamPeriods d k : Set (Fin 3 → ℝ))) :=
  (d _).dense_endPeriods (C.side (k, false)).2

namespace Neck

variable (N : C.Neck d) {u : M.Field}

/-- **Coordinates of a seam** for a field with the direction of the necks. -/
theorem exists_neckCoordinates (h : C.IsMatched d r)
    (hud : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x)
    (k : Fin C.numSeams) :
    ∃ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ),
      IsNeckCoordinates N.isFrame u (C.seamCollar d k '' slab 1) (C.seamHeight d)
        (C.seamCollar d k) (C.seamPeriods d k) A := by
  have hΦ : IsTorusCollar (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) (1 / 4) :=
    IsMatched.isTorusCollar_seamCollar k _
  obtain ⟨A, hA2, hA1, hA⟩ := hΦ.exists_periodEquiv
  have hsub : slab (1 / 4) ⊆ slab 1 := fun y hy =>
    lt_trans (show |y 2| < 1 / 4 from hy) (by norm_num)
  refine ⟨A, hΦ, fun y hy => mem_image_of_mem _ (hsub hy),
    fun y hy => h.seamHeight_seamCollar k (hsub hy), ?_, fun y hy i => ?_, hA2, hA1, hA⟩
  · rintro _ ⟨y, hy, rfl⟩ h4
    rw [h.seamHeight_seamCollar k hy] at h4
    exact ⟨y, h4, rfl⟩
  · have hy1 := hsub hy
    refine flatField_eq_single (he := N.isFrame) (t := N.angle k y) ?_
      ((N.isAdaptedFrame k).apply_eq y hy1) i
    rw [hud _ (mem_iUnion.2 ⟨k, mem_image_of_mem _ hy1⟩), N.direction_seamCollar k hy1]

/-- **The stretched form on the necks**, read in the turned fields. -/
theorem stretchedForm_flatField (h : C.IsMatched d r) {κ : M.carrier → Fin 3 → ℝ}
    (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
    (hU : IsCollar N.isFrame u (C.seamRegion d 1) (C.seamHeight d))
    (hud : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x)
    {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) {x : M.carrier} (hx : x ∈ C.seamRegion d 1) (k : Fin 3) :
    stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ ρ x
        ![flatField (hU.isLocalFrameOn_stretchFrame hρ) u (k + 1) x,
          flatField (hU.isLocalFrameOn_stretchFrame hρ) u (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k := by
  rw [eq_frameTwoForm_of_apply_succ (hU.isLocalFrameOn_stretchFrame hρ)
    (fun z i => N.stretchedForm_apply_eq h hκU hρ z i)]
  refine Eq.trans ?_ ((hU.isRotatedFlatRegion_stretchFrame hρ).frameTwoForm_flatField hx r k)
  have hval : κ x = fun i => r * direction (hU.isLocalFrameOn_stretchFrame hρ) u x i := by
    rw [hU.direction_stretchFrame hρ, hud x hx, hκU x hx]
    rfl
  simp only [frameTwoForm, hval]

end Neck

end SeibergWitten.TorsionSide.TorusCut

end
