import Canon.Lemmas.SatakeTheory.Parabolic.Contraction
import Canon.MainEquivalence.ParabolicStack

/-!
# The opposite parabolic subgroup

The attractors of a one-parameter group and of its inverse have the same subgroup of fixed points.

## Main results

* `MainEquivalence.IsLeviDatum.exists_neg`: the attractor of the inverse with the same subgroup.
-/

universe u

open HopfAlgebra SatakeTheory.Parabolic

noncomputable section

namespace MainEquivalence

variable {k H Λ A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **The opposite parabolic subgroup** with the same Levi subgroup. -/
theorem IsLeviDatum.exists_neg (hD : IsLeviDatum φ l π ι ρ ζ) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : HopfAlgebra k A') (π' : H →ₐc[k] A') (ι' : A' →ₐc[k] B)
      (ρ' : B →ₐc[k] A') (ζ' : B →ₐc[k] AddMonoidAlgebra k ℤ),
      IsLeviDatum φ (-l) π' ι' ρ' ζ' ∧ ι'.comp π' = ι.comp π := by
  let T := innerAction φ
  have hker : ∀ a, (ι.comp π) a = 0 ↔ a ∈ fixedIdeal T (-l) := fun a => by
    rw [show fixedIdeal T (-l) = fixedIdeal T l by simp [fixedIdeal], ← hD.ker_comp_eq]
    exact Iff.rfl
  let κ : (H ⧸ fixedIdeal T (-l)) →ₐc[k] B := quotientHom (ι.comp π) fun a ha => (hker a).2 ha
  have hκ : Function.Bijective κ := by
    refine ⟨(injective_iff_map_eq_zero κ).2 fun b hb => ?_, fun b => ?_⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker a).1 hb)
    · obtain ⟨a, ha⟩ := hD.surjective (ρ b)
      exact ⟨Ideal.Quotient.mk _ a, (congrArg ι ha).trans (DFunLike.congr_fun hD.comp_eq b)⟩
  let κ' := BialgEquiv.ofBijective κ hκ
  refine ⟨H ⧸ attractorIdeal T (-l), inferInstance, inferInstance,
    Bialgebra.Quotient.mkBialgHom (R := k) _,
    κ.comp (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T (-l))),
    (leviHom T (-l)).comp (κ'.symm : B →ₐc[k] H ⧸ fixedIdeal T (-l)),
    (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ)).comp ζ,
    ⟨Ideal.Quotient.mk_surjective, Ideal.mk_ker, ?_, ?_, ?_⟩, rfl⟩
  · exact Ideal.ext hker
  · refine BialgHom.ext fun b => ?_
    exact (congrArg κ (inclusionHom_leviHom T (-l) (κ'.symm b))).trans (κ'.apply_symm_apply b)
  · refine BialgHom.ext fun a => ?_
    refine (congrArg (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ))
      (DFunLike.congr_fun hD.comp_comp_eq a)).trans ?_
    exact AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom ..

end MainEquivalence
