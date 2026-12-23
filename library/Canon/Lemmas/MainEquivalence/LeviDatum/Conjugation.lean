import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Canon.MainEquivalence.ParabolicStack

/-!
# Conjugate parabolic subgroups

A homomorphism of groups that maps a torus to a torus maps the functions of a degree to those of the
image of the degree.  So conjugation by a point that normalises a torus maps the attractor of a
one-parameter group to that of another one.

## Main results

* `MainEquivalence.map_mem_grading`: homomorphisms and degrees.
* `MainEquivalence.IsLeviDatum.comp_pointConjugationHom`: conjugation moves the attractor.
-/

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic

noncomputable section

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ}

/-- **Homomorphisms and degrees** under the conjugation by tori. -/
theorem map_mem_grading {H' Λ' : Type u} [CommRing H'] [HopfAlgebra k H'] [AddCommGroup Λ']
    {φ' : H' →ₐc[k] AddMonoidAlgebra k Λ'} {c : H →ₐc[k] H'} {s : Λ →+ Λ'}
    (hs : φ'.comp c = (AddMonoidAlgebra.mapDomainBialgHom k s).comp φ) {x : Λ} {a : H}
    (ha : a ∈ (innerAction φ).grading x) : c a ∈ (innerAction φ').grading (s x) := by
  let t := AddMonoidAlgebra.of H' Λ'
  have ht : Points.comap c (torusPoint (φ' : H' →ₐ[k] AddMonoidAlgebra k Λ') t) =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) (t.comp (AddMonoidHom.toMultiplicative s)) := by
    refine Units.ext (WithConv.ext (AlgHom.ext fun b => ?_))
    refine (congrArg (AddMonoidAlgebra.lift k _ _ t) (DFunLike.congr_fun hs b)).trans ?_
    refine DFunLike.congr_fun (f := (AddMonoidAlgebra.lift k _ _ t).comp
      (AddMonoidAlgebra.mapDomainBialgHom k s : _ →ₐ[k] _)) (g := AddMonoidAlgebra.lift k _ _
        (t.comp (AddMonoidHom.toMultiplicative s))) (algHom_ext_single fun y => ?_) (φ b)
    simp
  have h : (innerAction φ').coaction (c a) =
      pointHom ((innerAction φ).act (t.comp (AddMonoidHom.toMultiplicative s))
        (Points.comap c CharacterAction.genericPoint)) a := by
    change pointHom (Points.comap c (torusPoint (φ' : H' →ₐ[k] _) t * CharacterAction.genericPoint *
      (torusPoint (φ' : H' →ₐ[k] _) t)⁻¹)) a = _
    rw [map_mul, map_mul, map_inv, ht]
    rfl
  rw [CharacterAction.mem_grading, h, CharacterAction.pointHom_act_apply,
    (innerAction φ).mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  exact (AddMonoidAlgebra.single_mul_single ..).trans
    (congrArg₂ AddMonoidAlgebra.single (zero_add _) (mul_one _))

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Conjugation moves the attractor.** -/
theorem IsLeviDatum.comp_pointConjugationHom (hD : IsLeviDatum φ l π ι ρ ζ) {g : H →ₐ[k] k}
    {s : Λ ≃+ Λ} (hs : φ.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k (s : Λ →+ Λ)).comp φ) :
    IsLeviDatum φ (l.comp s) (π.comp (pointConjugationHom g)) ι ρ ζ := by
  let e := pointConjugationEquiv g
  have he : φ.comp (e.symm : H →ₐc[k] H) =
      (AddMonoidAlgebra.mapDomainBialgHom k (s.symm : Λ →+ Λ)).comp φ := by
    refine BialgHom.ext fun a => ?_
    obtain ⟨b, rfl⟩ := e.surjective a
    refine (congrArg φ (e.symm_apply_apply b)).trans (Eq.trans ?_ (congrArg
      (AddMonoidAlgebra.mapDomainBialgHom k (s.symm : Λ →+ Λ)) (DFunLike.congr_fun hs b)).symm)
    refine Eq.trans ?_ (AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom ..).symm
    rw [show (s.symm : Λ →+ Λ).comp (s : Λ →+ Λ) = .id Λ from
      AddMonoidHom.ext s.symm_apply_apply, AddMonoidAlgebra.mapDomainBialgHom_id]
    rfl
  have key {s : Λ ≃+ Λ} {c : H →ₐc[k] H} (hs : φ.comp c =
      (AddMonoidAlgebra.mapDomainBialgHom k (s : Λ →+ Λ)).comp φ) (l : Λ →+ ℤ) (p : ℤ → Prop) :
      Ideal.span {a | ∃ x, p (l (s x)) ∧ a ∈ (innerAction φ).grading x} ≤
        (Ideal.span {a | ∃ x, p (l x) ∧ a ∈ (innerAction φ).grading x}).comap c :=
    Ideal.span_le.2 fun a ⟨x, hx, ha⟩ => Ideal.subset_span ⟨s x, hx, map_mem_grading hs ha⟩
  have hI (p : ℤ → Prop) : (Ideal.span {a | ∃ x, p (l x) ∧ a ∈ (innerAction φ).grading x}).comap
      (pointConjugationHom g) =
        Ideal.span {a | ∃ x, p (l (s x)) ∧ a ∈ (innerAction φ).grading x} := by
    refine le_antisymm (fun a ha => ?_) (key hs l p)
    have h := key he (l.comp s) p
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_coe, AddEquiv.apply_symm_apply] at h
    exact e.symm_apply_apply a ▸ h ha
  refine ⟨hD.surjective.comp e.surjective, ?_, ?_, hD.comp_eq, ?_⟩
  · refine Eq.trans ?_ (hI (· < 0))
    exact congrArg (Ideal.comap (pointConjugationHom g)) hD.ker_eq
  · refine Eq.trans ?_ (hI (· ≠ 0))
    exact congrArg (Ideal.comap (pointConjugationHom g)) hD.ker_comp_eq
  · refine BialgHom.ext fun a => ?_
    refine (DFunLike.congr_fun hD.comp_comp_eq (pointConjugationHom g a)).trans ?_
    exact (congrArg (AddMonoidAlgebra.mapDomainBialgHom k l) (DFunLike.congr_fun hs a)).trans
      (AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom ..)

end MainEquivalence
