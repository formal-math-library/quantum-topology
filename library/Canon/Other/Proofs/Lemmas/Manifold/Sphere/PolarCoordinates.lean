import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceModel
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# Polar and stereographic coordinates are local diffeomorphisms

Inverse stereographic projection is a local diffeomorphism of space into the three-sphere, and
`(t, q) ↦ exp t • q` one of the line times the sphere into four-space.

## Main results

* `Canon.isLocalDiffeomorphAt_toSphereThree`, `Canon.isLocalDiffeomorphAt_exp_smul`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- Inverse stereographic projection is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_toSphereThree (x : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree x :=
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
    toSphereThree_injective.injOn
    (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ _)

/-- Radius and direction are coordinates of four-space off the origin. -/
theorem isLocalDiffeomorphAt_exp_smul (z : ℝ × SphereThree) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (fun z : ℝ × SphereThree => Real.exp z.1 • (z.2 : EuclideanSpace ℝ (Fin 4))) z :=
  ((Diffeomorph.prodComm 𝓘(ℝ) (𝓡 3) ℝ SphereThree ∞).isLocalDiffeomorph z).comp (K := 𝓡 4)
    (P := EuclideanSpace ℝ (Fin 4))
    ⟨RokhlinTrace.polarChart, mem_univ _, fun _ _ => rfl⟩

end Canon

end
