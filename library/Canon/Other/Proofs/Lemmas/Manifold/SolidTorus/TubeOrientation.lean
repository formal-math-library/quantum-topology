import Canon.Other.Proofs.Lemmas.Manifold.SplitEquivOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Reparametrisation
import Canon.Other.Proofs.Manifold.LensSpace.Orientation

/-!
# The orientation of a solid torus read in the coordinates of space

A map of the solid torus preserves the orientation where it does so in the coordinates of space,
so a positively oriented tube in a three-manifold preserves the orientation of the solid torus.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace Canon

namespace SolidTorus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {τ : Circle × ℂ → M}

/-- A smooth map of the solid torus preserves the orientation where it does so in the coordinates
of space. -/
theorem preservesOrientationAt_of_solidTorusCoord {v : EuclideanSpace ℝ (Fin 3)}
    (hτ : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ (solidTorusCoord v))
    (h : PreservesOrientationAt (standardOrientation 3) o (τ ∘ solidTorusCoord) v) :
    PreservesOrientationAt orientation o τ (solidTorusCoord v) := by
  have hc := contMDiff_cover.mdifferentiableAt (by simp) (x := UnknotTube.splitEquiv v)
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v :=
    (UnknotTube.splitEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  have hs : PreservesOrientationAt (standardOrientation 3) coverManifoldOrientation
      UnknotTube.splitEquiv v := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v = _ from
      ((UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).hasFDerivAt.hasMFDerivAt
        ).mfderiv]
    exact preservesOrientation_splitEquiv
  exact PreservesOrientationAt.of_comp_right (f := cover) (x := UnknotTube.splitEquiv v)
    (o := coverManifoldOrientation) (preserves_orientation_cover _)
    (PreservesOrientationAt.of_comp_right (g := τ ∘ cover) hs h
      (MDifferentiableAt.comp (g := τ) (f := cover) (UnknotTube.splitEquiv v) hτ hc) hd) hτ hc

/-- A positively oriented tube preserves the orientation of the solid torus. -/
theorem isOrientationPreserving_of_isOrientedTube {K : Set M} (hτ : IsOrientedTube o K τ) :
    IsOrientationPreserving orientation o τ := fun p => by
  obtain ⟨v, rfl⟩ : ∃ v, solidTorusCoord v = p :=
    ⟨!₂[Complex.arg p.1, p.2.re, p.2.im],
      Prod.ext (by simp [solidTorusCoord, Circle.exp_arg]) (by simp [solidTorusCoord])⟩
  exact preservesOrientationAt_of_solidTorusCoord
    ((hτ.isLocalDiffeomorph _).mdifferentiableAt (by simp)) (hτ.preservesOrientationAt_coord v)

end SolidTorus

end Canon
