import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# The meridian of a tube generates normally

The group of the complement of the core of a tube in the three-sphere is the normal closure of
the class of the meridian, as a homomorphism that kills the meridian is trivial.

## Main results

* `Canon.IsTube.normalClosure_meridianClass`
-/

noncomputable section

namespace Canon

/-- The class of the meridian of a tube in the sphere normally generates the group of the
complement of the core. -/
theorem IsTube.normalClosure_meridianClass {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    Subgroup.normalClosure {hτ.meridianClass} = ⊤ := by
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hm : hτ.slopeLoopClass 1 0 = hτ.meridianClass :=
    mapOfEq_torusBaseClass _ hτ.meridianLoop 1 0
      (fun z => by simp [IsTube.meridianLoop, torusCurve]; rfl) rfl
  have hψ := hτ.eq_one_of_meridian (EuclideanSpace ℝ (Fin 3))
    (QuotientGroup.mk' (Subgroup.normalClosure {hτ.meridianClass}))
    ((congrArg _ hm).trans ((QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure (Set.mem_singleton _))))
  exact (Subgroup.eq_top_iff' _).2 fun g =>
    (QuotientGroup.eq_one_iff g).1 (DFunLike.congr_fun hψ g)

end Canon

end
