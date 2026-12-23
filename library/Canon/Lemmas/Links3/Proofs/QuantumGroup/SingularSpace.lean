import Canon.Bridge.Proofs.QuantumGroup.Modules
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.SingularSpace
import Canon.Published3.QuantumGroup.SingularSpace

/-!
# Singular vectors at a value of the parameter

The proofs use modules over `Canon.LusztigSpecialisation`, the official definitions representations
of the restricted quantum group.  The singular vectors of a module are those of the representation
that it is by the isomorphism of the two algebras.

## Main results

* `Published3.Links.SingularSpace.singularSpace_eq`
-/

open QuantumGroup

namespace Published3.Links.SingularSpace

/-- **The spaces of singular vectors** agree. -/
theorem singularSpace_eq {I : Type} (C : CartanDatum I) {k : Type*} [Field k] [CharZero k]
    [Algebra ℚ k] (ζ : kˣ) (V : Type*) [AddCommGroup V] [Module k V]
    [Module (Canon.LusztigSpecialisation C.toOther ζ) V]
    [IsScalarTower k (Canon.LusztigSpecialisation C.toOther ζ) V] (x : I → ℤ) :
    Canon.LusztigSpecialisation.singularSpace C.toOther ζ V x =
      Published3.QuantumGroup.singularSpace (RestrictedUq.otherRep C ζ V) x := by
  ext v
  rw [Canon.LusztigSpecialisation.mem_singularSpace, Published3.QuantumGroup.singularSpace,
    RestrictedUq.weightSpace_otherRep]
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, RestrictedUq.otherRep_apply,
    RestrictedUq.otherEquiv_E, Nat.one_le_iff_ne_zero]

end Published3.Links.SingularSpace
