/-
The unit and the counit of an intermediate algebra are those of an inclusion of algebras.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.Composite
import Canon.Published3.Subfactor.InclusionCounit

/-!
# The unit and the counit of an intermediate algebra

Let `P ≤ M` be subalgebras of a complex algebra `B`.  The two maps of bimodules between `P` and `M`,
the inclusion and the expectation, are defined in `FarTopology.Subfactor.CompositeSetting` for
algebras inside `B`.  Regarded as a subalgebra of the algebra `M`, the algebra `P` has the unit
`Subfactor.inclusionBimodule.unit` and the counit `Published3.Subfactor.inclusionCounit`.  These are
the same maps.

## Main results

* `Published3.Links.InclusionCounit.overUnit_eq`: the units agree.
* `Published3.Links.InclusionCounit.overCounit_eq`: the counits agree.
-/

namespace Published3.Links.InclusionCounit

open _root_.Subfactor FarTopology.Subfactor

universe u

variable {B : Type u} [Ring B] [Algebra ℂ B] {P M : Subalgebra ℂ B} {N : Subalgebra ℂ P} {δ : ℝ}
  (S : CompositeSetting P M N δ)

/-- The smaller algebra as a subalgebra of the larger one. -/
abbrev inner : Subalgebra ℂ M := (Subalgebra.inclusion S.le).range

/-- An element of the smaller algebra as an element of this subalgebra. -/
noncomputable def innerEquiv : P ≃ₐ[ℂ] inner S :=
  AlgEquiv.ofInjective (Subalgebra.inclusion S.le) (Subalgebra.inclusion_injective S.le)

/-- The expectation of the larger algebra onto the smaller one. -/
noncomputable def expectation : M →ₗ[ℂ] inner S :=
  (innerEquiv S).toLinearMap ∘ₗ
    (S.F.codRestrict (Subalgebra.toSubmodule P) S.F_mem) ∘ₗ M.val.toLinearMap

/-- The expectation is a map of bimodules. -/
theorem expectation_mul_mul (a b : inner S) (m : M) :
    expectation S (a * m * b) = a * expectation S m * b := by
  obtain ⟨a, rfl⟩ := (innerEquiv S).surjective a
  obtain ⟨b, rfl⟩ := (innerEquiv S).surjective b
  refine Subtype.ext (Subtype.ext ?_)
  change S.F (a * m * b) = a * S.F m * b
  rw [S.F_mul_right _ b.2, S.F_mul_left _ a.2]

/-- **The units agree**: both send an element of `P` to itself. -/
theorem overUnit_eq (a : P) :
    (overBimod.equiv S.le).symm (S.overUnit.hom (regularBimod.equiv ℂ P a)) =
      (inclusionBimodule.equiv (inner S)).symm ((inclusionBimodule.unit (inner S)).hom
        (regularBimod.equiv ℂ (inner S) (innerEquiv S a))) := by
  rw [S.overUnit_apply, AddEquiv.symm_apply_apply]
  rfl

/-- **The counits agree**: both are the expectation. -/
theorem overCounit_eq (m : M) :
    innerEquiv S ((regularBimod.equiv ℂ P).symm (S.overCounit.hom (overBimod.equiv S.le m))) =
      (regularBimod.equiv ℂ (inner S)).symm ((Subfactor.inclusionCounit (expectation S)
        (expectation_mul_mul S)).hom (inclusionBimodule.equiv (inner S) m)) := by
  rw [S.overCounit_apply, AddEquiv.symm_apply_apply, Subfactor.inclusionCounit_apply,
    AddEquiv.symm_apply_apply]
  rfl

end Published3.Links.InclusionCounit
