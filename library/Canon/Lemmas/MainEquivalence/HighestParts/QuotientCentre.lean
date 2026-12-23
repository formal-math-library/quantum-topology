import Canon.Lemmas.MainEquivalence.HighestParts.DegreeZeroFunctions
import Canon.Lemmas.MainEquivalence.HighestParts.PointExtension
import Canon.Lemmas.StatementNotions.HopfHomomorphism

/-!
# Central points of a quotient by a part of the centre

Let `φ` be the inclusion of the centre of a group, and let `H'` be the functions on a quotient of
the group whose degrees are the multiples of an element `l`.  A central point of this quotient acts
on the part of degree `n • l` of each representation by a scalar that depends only on `n`.

## Main results

* `MainEquivalence.pointConjugation_of_commute`: central points act trivially by conjugation.
* `MainEquivalence.exists_comp_eq_of_commute`: central points come from the centre.
* `MainEquivalence.exists_forall_act_eq_smul_of_quotient`: central points of a quotient.
-/

noncomputable section

universe u

open FDComod HopfAlgebra SatakeTheory SatakeTheory.MainEquivalence WithConv
open LanglandsStatement (IsCentreInclusion)
open scoped TensorProduct

namespace MainEquivalence

section Points

variable {k A H Z : Type u} [Field k] [CommRing A] [Bialgebra k A] [CommRing H] [HopfAlgebra k H]
  [CommRing Z] [HopfAlgebra k Z]

/-- A point that acts on the line of a character by a bijection is not zero at the character. -/
theorem apply_ne_zero_of_bijective_act {g : A} (hg : IsGroupLikeElem k g) {p : A →ₐ[k] k}
    (hp : Function.Bijective (act p.toLinearMap (characterObj g hg))) : p g ≠ 0 := fun h₀ => by
  have h (x : k) : act p.toLinearMap (characterObj g hg) x = p g * x := rfl
  obtain ⟨x, hx⟩ := hp.2 (1 : k)
  exact zero_ne_one ((zero_mul x).symm.trans ((congrArg (· * x) h₀.symm).trans
    ((h x).symm.trans hx)))

/-- **Conjugation by a central point** is the identity. -/
theorem pointConjugation_of_commute {z : H →ₐ[k] k}
    (hz : ∀ θ : H →ₗ[k] k, Commute (toConv z.toLinearMap) (toConv θ)) (h : H) :
    pointConjugation z h = h := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ => ?_)
  rw [map_sub, sub_eq_zero]
  refine (apply_pointConjugation z (toConv χ) _).trans ?_
  rw [mul_assoc, (hz (toConv χ * toConv (pointInv z).toLinearMap).ofConv).eq, toConv_ofConv,
    mul_assoc, toConv_pointInv_mul_toLinearMap, mul_one]

/-- **Points that commute with all functionals** are points of the centre. -/
theorem exists_comp_eq_of_commute {φ : H →ₐc[k] Z} (hφ : IsCentreInclusion φ) {z : H →ₐ[k] k}
    (hz : ∀ θ : WithConv (H →ₗ[k] k), Commute (toConv z.toLinearMap) θ) :
    ∃ w : Z →ₐ[k] k, ∀ h, w (φ h) = z h := by
  have hc : IsCentralPoint (toConv z) := (isCentralPoint_iff_commutesWithCoaction _).2 fun M =>
    (commutesWithCoaction_iff _ M).2 fun ψ => by
      have e : ψ ∘ₗ z.toLinearMap = ψ 1 • z.toLinearMap := LinearMap.ext fun a => by
        change ψ (z a) = ψ 1 * z a
        rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      have e' : act (ψ 1 • z.toLinearMap) M = ψ 1 • act z.toLinearMap M := by
        rw [act, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul, act]
      rw [ofConv_toConv, e, e']
      exact Submodule.smul_mem _ _ ((centralAct _ hz).app M).2
  have hk : RingHom.ker (φ : H →ₐ[k] Z).toRingHom ≤ RingHom.ker z.toRingHom :=
    fun a ha => (hφ.2.2 k z).2 hc a ha
  exact ⟨(φ : H →ₐ[k] Z).liftOfSurjective hφ.1 z hk,
    DFunLike.congr_fun (AlgHom.liftOfSurjective_comp _ hφ.1 _ hk)⟩

end Points

variable {k A H A' H' : Type u} {Γ : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A]
  [Bialgebra k A] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Γ] {i : A →ₐc[k] H} [CommRing A']
  [Bialgebra k A'] [CommRing H'] [HopfAlgebra k H']

/-- **Central points of the quotient act by scalars that depend on the degree.** -/
theorem exists_forall_act_eq_smul_of_quotient {i' : A' →ₐc[k] H'} {j : A' →ₐc[k] A}
    {j' : H' →ₐc[k] H} {g' : A'} {ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ}
    {φ : H →ₐc[k] AddMonoidAlgebra k Γ} (hφ : IsCentreInclusion φ) {l : Γ}
    (hi' : Function.Injective i') (hji : ∀ a, j' (i' a) = i (j a))
    (h₀ : ∀ h : H, (φ : H →ₐ[k] AddMonoidAlgebra k Γ).toLinearMap.lTensor H
      (Coalgebra.comul (R := k) h) = h ⊗ₜ[k] (1 : AddMonoidAlgebra k Γ) → ∃ h', j' h' = h)
    (hlift : ∀ q : H' →ₐ[k] k, ∃ p : H →ₐ[k] k, ∀ h, p (j' h) = q h)
    (hg' : IsGroupLikeElem k g') (hloc' : ∀ h : H', ∃ (n : ℕ) (a : A'), i' a = h * i' g' ^ n)
    (hζ : ∀ (M : FDComod k A') (x : ℤ), weightSpace ζ M x =
      weightSpace (φ.comp i) ((corestrict j.toCoalgHom).obj M) (x • l))
    (p : A' →ₐ[k] k) (hp : ∀ N : FDComod k A', Function.Bijective (act p.toLinearMap N))
    (hp' : ∀ θ : A' →ₗ[k] k, Commute (toConv p.toLinearMap) (toConv θ)) :
    ∃ f : ℤ → k, ∀ (N : FDComod k A') (n : ℤ), ∀ v ∈ weightSpace ζ N n,
      act p.toLinearMap N v = f n • v := by
  obtain ⟨q, hq⟩ :=
    exists_algHom_extension hg' hloc' hi' (apply_ne_zero_of_bijective_act hg' (hp _))
  obtain ⟨z, hz⟩ := hlift q
  have e : z.comp (j' : H' →ₐ[k] H) = q := AlgHom.ext hz
  have hz' := commute_of_forall_degreeZero hφ z fun h hh => by
    obtain ⟨h, rfl⟩ := h₀ h hh
    refine (StatementNotions.apply_pointConjugation j' z h).symm.trans (congrArg j' ?_)
    rw [e]
    exact pointConjugation_of_commute (commute_extension hg' hloc' hq hp') h
  obtain ⟨w, hw⟩ := exists_comp_eq_of_commute hφ hz'
  have hp₁ : p.toLinearMap = w.toLinearMap ∘ₗ (φ.comp i).toCoalgHom.toLinearMap ∘ₗ
      j.toCoalgHom.toLinearMap := LinearMap.ext fun a =>
    (hq a).symm.trans ((hz _).symm.trans ((congrArg z (hji a)).trans (hw _).symm))
  refine ⟨fun n => w (AddMonoidAlgebra.single (n • l) 1), fun N n v hv => ?_⟩
  have hv' : (φ.comp i).toCoalgHom.toLinearMap.lTensor N (j.toCoalgHom.toLinearMap.lTensor N
      (N.coact v)) = v ⊗ₜ[k] AddMonoidAlgebra.single (n • l) 1 := mem_weightSpace.1 (hζ N n ▸ hv)
  rw [act_apply, hp₁, LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.lTensor_comp,
    LinearMap.comp_apply, hv', LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rfl

end MainEquivalence

end
