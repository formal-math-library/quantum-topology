import Canon.Bridge.Proofs.QuantumGroup.RMatrixTransfer
import Canon.Lemmas.SharedLemmasB.Proofs.CartanFiniteType
import Canon.Published3.QuantumGroup.GreatestWeight

/-!
# Weights at a value of the parameter

The proofs use modules over `Canon.LusztigSpecialisation`, the official definitions representations
of the restricted quantum group `QuantumGroup.RestrictedUq`.  A module `V` of the first algebra is a
representation `QuantumGroup.RestrictedUq.otherRep C ζ V` of the second one, by the isomorphism of
the two algebras.  The weight spaces, the modules of type 1 and the greatest weights are the same.
-/

open QuantumGroup

namespace Published3.Links.SpecialisationWeights

variable {I : Type} (C : CartanDatum I) {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)
  (V : Type*) [AddCommGroup V] [Module k V] [Module (Canon.LusztigSpecialisation C.toOther ζ) V]
  [IsScalarTower k (Canon.LusztigSpecialisation C.toOther ζ) V]

/-- **The weight spaces** agree. -/
theorem weightSpace_eq (x : I → ℤ) :
    Canon.LusztigSpecialisation.weightSpace C.toOther ζ V x =
      RestrictedUq.weightSpace (RestrictedUq.otherRep C ζ V) x :=
  (RestrictedUq.weightSpace_otherRep C ζ V x).symm

/-- **The modules of type 1** agree. -/
theorem isTypeOne_iff :
    Canon.LusztigSpecialisation.IsTypeOne C.toOther ζ V ↔
      RestrictedUq.IsTypeOne (RestrictedUq.otherRep C ζ V) :=
  (RestrictedUq.isTypeOne_otherRep C ζ V).symm

/-- **The greatest weights** agree, for a Cartan datum of finite type. -/
theorem isGreatestWeight_iff [Fintype I] (hC : C.IsFiniteType) (x : I → ℤ) :
    Canon.LusztigSpecialisation.IsGreatestWeight C.toOther ζ V x ↔
      IsGreatestWeight (RestrictedUq.otherRep C ζ V) x := by
  simp only [IsGreatestWeight, ← weightSpace_eq, Canon.LusztigSpecialisation.IsGreatestWeight,
    C.mem_closure_range_simpleRoot_iff, C.rootHom_weightLattice_toOther]
  refine (and_iff_right (C.isFiniteType_toOther hC)).trans
    (and_congr_right fun _ => forall_congr' fun y => imp_congr_right fun _ => ?_)
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨β, hβ, by abel⟩
  · rintro ⟨β, hβ, e⟩
    exact ⟨Finsupp.equivFunOnFinite.symm β, hβ, by
      rw [Finsupp.coe_equivFunOnFinite_symm, ← e]; abel⟩

end Published3.Links.SpecialisationWeights
