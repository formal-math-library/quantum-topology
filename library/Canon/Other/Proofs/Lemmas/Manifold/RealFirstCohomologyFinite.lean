import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteFirstHomology
import Canon.Other.Proofs.Manifold.Surface.CupForm

/-!
# The first real cohomology of a compact manifold is finite dimensional

A class is determined by its values on generators of the first homology group.
-/

noncomputable section

namespace Canon

open scoped _root_.Manifold

/-- If first homology is finitely generated then first real cohomology is finite dimensional. -/
theorem RealFirstCohomology.finiteDimensional (X : Type) [TopologicalSpace X]
    [AddGroup.FG (singularHomology 1 X)] : FiniteDimensional ℝ (RealFirstCohomology X) := by
  obtain ⟨S, hS⟩ := AddGroup.fg_def.1 (inferInstance : AddGroup.FG (singularHomology 1 X))
  let f : RealFirstCohomology X →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun u g => u g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f fun u v h =>
    AddMonoidHom.eq_of_eqOn_dense hS fun g hg => congrFun h ⟨g, hg⟩

instance ClosedOrientedManifold.finiteDimensional_realFirstCohomology {d : ℕ}
    (S : ClosedOrientedManifold d) : FiniteDimensional ℝ (RealFirstCohomology S.carrier) :=
  have := addGroup_fg_singularHomology_one (X := S.carrier)
    (hasConvexNhds_of_modelWithCorners (𝓡 d))
  RealFirstCohomology.finiteDimensional S.carrier

end Canon

end
