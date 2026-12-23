/-
Cyclic surgeries on knots other than torus knots are integral.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.KnotIntegrality
import Canon.Manifold3.CyclicSurgery.Proofs

/-!
# Integrality of cyclic surgery slopes

* `Knot.eq_one_or_eq_neg_one_of_isCyclic_surgery_proved`: cyclic surgeries on a knot that is no
  torus knot are integral.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Knot

open Manifold3 Manifold3.CyclicSurgery

-- The statement reads the norm of `ℂ` through the normed field, not through its C⋆-algebra.
attribute [local instance 2000] NormedField.toNormedCommRing in
/-- **Cyclic surgeries on a knot other than a torus knot are integral**: the exterior has no
Seifert fibration, and the meridian is a slope with simply connected filling.

Route: as in the source, from the cyclic surgery theorem of Culler, Gordon, Luecke and Shalen. Its
bound on the distance of two slopes, `slopeDistance_le_one_of_isCyclic_proved`, is applied to the
meridian and the surgery slope by `CyclicSurgery.eq_one_or_eq_neg_one_of_forall`; that the exterior
is irreducible and has no Seifert fibration is `Knot.exists_exterior_and_fillings`. -/
theorem eq_one_or_eq_neg_one_of_isCyclic_surgery_proved
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : IsTube K ν) (hK : ¬ IsTorusKnot K) (p q : ℤ) (hq : q ≠ 0)
    (W : Type*) [TopologicalSpace W] (hW : Manifold3.IsDehnSurgeryAlong ν p q W)
    (x : W) (hc : IsCyclic (FundamentalGroup W x)) :
    q = 1 ∨ q = -1 :=
  eq_one_or_eq_neg_one_of_forall @slopeDistance_le_one_of_isCyclic_proved
    K ν hν hK p q hq W hW x hc

end Knot

end
