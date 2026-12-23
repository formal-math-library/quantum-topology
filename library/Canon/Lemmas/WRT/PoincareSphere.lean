/-
Surgery on a knot of the 3-sphere with framing `± 1` is an integral homology sphere; the
Poincaré homology sphere as surgery on the left-handed trefoil with framing `-1`, and its mirror
image as surgery on the right-handed trefoil with framing `1`.
-/
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Manifold3.SurgeryHomology

/-!
# Homology spheres by surgery on a knot

A knot of the 3-sphere with an integral framing `k` has a result of surgery whose first homology
is cyclic of order `|k|`.  For `k = ± 1` this is an integral homology sphere.  The surgery on the
left-handed trefoil with framing `-1` is the Poincaré homology sphere: here it is built, and so
is the surgery on the right-handed trefoil with framing `1`, its mirror image.

## Main results

* `Kirby.exists_isSurgery_isIntegralHomologySphere_iff`: a framed knot `L` of the 3-sphere has a
  result of surgery, a Hausdorff oriented smooth 3-manifold, which is an integral homology sphere
  if and only if the framing is `1` or `-1`.
* `WRT.PoincareSphere.exists_isSurgery_leftTrefoil`: a result of surgery on the left-handed
  trefoil with framing `-1` which is an integral homology sphere.
* `WRT.PoincareSphere.exists_isSurgery_rightTrefoil`: a result of surgery on the right-handed
  trefoil with framing `1` which is an integral homology sphere.
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- **Surgery on a framed knot.**  A framed knot `L` of the 3-sphere has a result of surgery,
a Hausdorff oriented smooth manifold modelled on the Euclidean 3-space, which is an integral
homology sphere if and only if the framing of the knot is `1` or `-1`. -/
theorem exists_isSurgery_isIntegralHomologySphere_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      T2Space M ∧ IsSurgery L M o ∧
        (Manifold3.IsIntegralHomologySphere (𝓡 3) M ↔ L.framing 0 = 1 ∨ L.framing 0 = -1) := by
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  have hdet : ∀ i : Fin 1, (fun _ : Fin 1 => (0 : ℤ)) i * (fun _ : Fin 1 => (0 : ℤ)) i -
      (fun _ : Fin 1 => (1 : ℤ)) i * (fun _ : Fin 1 => (-1 : ℤ)) i = 1 := fun _ => by norm_num
  obtain ⟨oM, hs⟩ :=
    Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT hdet
  obtain ⟨h, g, h1, h2, h3⟩ := Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  have hk : T.HasFraming 0 (L.framing 0) :=
    (T.abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0
      ((Knot.Tube.preservesOrientation_sphere_iff T).1 hT 0 (0, 0)) (T.parallelLoop 0)
      (T.meridianLoop 0) (fun _ => rfl) (fun _ => rfl) (L.framing 0)).2 (hlk 0)
  refine ⟨_, inferInstance, inferInstance, inferInstance, oM, hs.1,
    ⟨inferInstance, T, hlk, h, g, h1, h2, h3⟩, ?_⟩
  rw [hs.isIntegralHomologySphere_iff hk]
  simp

end Kirby

namespace WRT.PoincareSphere

/-- **The Poincaré homology sphere, built.**  The left-handed trefoil of the 3-sphere with
framing `-1` has a result of surgery, a Hausdorff oriented smooth manifold modelled on the
Euclidean 3-space, which is an integral homology sphere. -/
theorem exists_isSurgery_leftTrefoil :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      T2Space M ∧ Kirby.IsSurgery ⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ M o ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨M, i₁, i₂, i₃, o, hT2, hs, hiff⟩ :=
    Kirby.exists_isSurgery_isIntegralHomologySphere_iff ⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩
  exact ⟨M, i₁, i₂, i₃, o, hT2, hs, hiff.2 (Or.inr rfl)⟩

/-- **The mirror image of the Poincaré homology sphere, built.**  The right-handed trefoil of
the 3-sphere with framing `1` has a result of surgery, a Hausdorff oriented smooth manifold
modelled on the Euclidean 3-space, which is an integral homology sphere. -/
theorem exists_isSurgery_rightTrefoil :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      T2Space M ∧ Kirby.IsSurgery ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩ M o ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨M, i₁, i₂, i₃, o, hT2, hs, hiff⟩ :=
    Kirby.exists_isSurgery_isIntegralHomologySphere_iff ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩
  exact ⟨M, i₁, i₂, i₃, o, hT2, hs, hiff.2 (Or.inl rfl)⟩

end WRT.PoincareSphere
