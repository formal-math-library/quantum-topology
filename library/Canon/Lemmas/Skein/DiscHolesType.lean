/-
The closed unit disc of the complex plane with round holes is a surface of genus zero.
-/
import Canon.Skein.BoundaryEdgeSurface.PuncturedMonogon
import Canon.Lemmas.Surface.PlanarType

/-!
# The type of the disc with holes

## Main statements

* `Skein.isOfType_discWithHoles`: the closed unit disc of the complex plane with `n` holes,
  `Skein.discWithHoles c r` for a configuration of `n` holes, is a compact surface of genus zero
  with `n + 1` boundary circles.
-/

open Metric Set Surface

namespace Skein

/-- The closed unit disc of the complex plane with `n` holes is a surface of genus zero with
`n + 1` boundary circles. -/
theorem isOfType_discWithHoles {n : ℕ} {c : Fin n → ℂ} {r : Fin n → ℝ}
    (h : IsHoleConfiguration c r) : IsOfType (discWithHoles c r) 0 (n + 1) 0 := by
  have himg : Complex.orthonormalBasisOneI.repr '' discWithHoles c r =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
        ⋃ i, ball (Complex.orthonormalBasisOneI.repr (c i)) (r i) := by
    rw [discWithHoles, image_sdiff Complex.orthonormalBasisOneI.repr.injective, image_iUnion,
      LinearIsometryEquiv.image_closedBall, map_zero]
    simp only [LinearIsometryEquiv.image_ball]
  have hT := isOfType_closedBall_diff_balls
    (fun i => Complex.orthonormalBasisOneI.repr (c i)) r (fun i => (h.1 i).1)
    (fun i => by
      have h1 := image_mono (f := Complex.orthonormalBasisOneI.repr) (h.1 i).2
      rwa [LinearIsometryEquiv.image_closedBall, LinearIsometryEquiv.image_ball, map_zero] at h1)
    (fun i j hij => by
      have h1 := (disjoint_image_iff Complex.orthonormalBasisOneI.repr.injective).2 (h.2 hij)
      rwa [LinearIsometryEquiv.image_closedBall, LinearIsometryEquiv.image_closedBall] at h1)
  exact hT.of_homeomorph
    ((Complex.orthonormalBasisOneI.repr.toHomeomorph.image (discWithHoles c r)).trans
      (Homeomorph.setCongr himg)).symm

end Skein
