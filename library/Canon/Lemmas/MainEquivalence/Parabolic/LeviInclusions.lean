import Canon.Lemmas.MainEquivalence.Parabolic.StandardDatum

/-!
# Parabolic subgroups of a given Levi subgroup

A closed subgroup `M` is the Levi subgroup of a parabolic subgroup if it is the subgroup of the
fixed points of a one-parameter group.

## Main results

* `MainEquivalence.exists_isLeviDatum`
-/

universe u

open HopfAlgebra SatakeTheory.Parabolic PositiveGradedBialgebra

namespace MainEquivalence

variable {k H Λ B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing B]
  [HopfAlgebra k B]

/-- **The fixed points of a one-parameter group** are the Levi subgroup of its attractor. -/
theorem exists_isLeviDatum {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {j : H →ₐc[k] B}
    (hj : Function.Surjective j) (hker : RingHom.ker j = fixedIdeal (innerAction φ) l) :
    ∃ (π : H →ₐc[k] H ⧸ attractorIdeal (innerAction φ) l) (ι : _ →ₐc[k] B) (ρ : B →ₐc[k] _)
      (ζ : B →ₐc[k] AddMonoidAlgebra k ℤ), IsLeviDatum φ l π ι ρ ζ ∧ ι.comp π = j := by
  have hD := isLeviDatum_leviHom φ l
  let e : (H ⧸ fixedIdeal (innerAction φ) l) ≃ₐc[k] B :=
    .ofBijective (quotientHom j fun a ha => hker.ge ha)
      ⟨(injective_iff_map_eq_zero _).2 fun b hb => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hker.le hb), fun b => by
        obtain ⟨a, rfl⟩ := hj b
        exact ⟨Ideal.Quotient.mk _ a, rfl⟩⟩
  refine ⟨_, (e : _ →ₐc[k] B).comp (inclusionHom (attractorIdeal_le_fixedIdeal _ l)),
    (leviHom (innerAction φ) l).comp (e.symm : B →ₐc[k] _),
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp (leviTorus φ l)).comp (e.symm : B →ₐc[k] _),
    ⟨hD.surjective, hD.ker_eq, ?_, BialgHom.ext fun b => ?_, BialgHom.ext fun a => ?_⟩, rfl⟩
  · exact hker
  · exact (congrArg e (DFunLike.congr_fun hD.comp_eq (e.symm b))).trans (e.apply_symm_apply b)
  · exact (congrArg ((AddMonoidAlgebra.mapDomainBialgHom k l).comp (leviTorus φ l))
      (e.symm_apply_apply (Ideal.Quotient.mk _ a))).trans (DFunLike.congr_fun hD.comp_comp_eq a)

end MainEquivalence
