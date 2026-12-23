/-
The twisted chains with coefficients in the cosets of a subgroup, along a homomorphism of groups.
-/
import Canon.Lemmas.Links3.TwistedHomology.Coset
import Canon.Lemmas.Links3.TwistedHomology.Iso

/-!
# Coefficients in the cosets of a subgroup, along a homomorphism

Let `f : π → π'` be a homomorphism of groups, `S` a subgroup of `π` and `φ` a homomorphism from `π'`
to the integers.  The map `g S ↦ f(g) f(S)` of cosets gives a map of coefficients
`R[π/S][t^{±1}] → R[π'/f(S)][t^{±1}]` (`Published3.TwistedHomology.cosetCoefficientsMap`).  If `f`
is injective and `θ : L → M` is a bijective map of simplicial sets with actions of `π` and `π'`,
then the map of twisted chains induced by `f`, `θ` and this map is an isomorphism
(`isIso_twistedChainsMap_cosetCoefficientsMap`). -/

open CategoryTheory Opposite Simplicial
open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace Published3.TwistedHomology

variable {π π' : Type} [Group π] [Group π'] (f : π →* π') (S : Subgroup π)
  (φ : π' →* Multiplicative ℤ) (R : Type) [CommRing R]

/-- The map of cosets `g S ↦ f(g) f(S)`. -/
def cosetMap : π ⧸ S → π' ⧸ S.map f :=
  Quotient.map' f fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact ⟨a⁻¹ * b, h, by simp⟩

/-- The linear map `R[π/S][t^{±1}] → R[π'/f(S)][t^{±1}]`, `p ⊗ g S ↦ p ⊗ f(g) f(S)`. -/
def cosetCoefficientsLinearMap :
    R[T;T⁻¹] ⊗[R] MonoidAlgebra R (π ⧸ S) →ₗ[R[T;T⁻¹]]
      R[T;T⁻¹] ⊗[R] MonoidAlgebra R (π' ⧸ S.map f) :=
  (MonoidAlgebra.mapDomainLinearMap R R (cosetMap f S)).baseChange R[T;T⁻¹]

/-- The value of the linear map of coefficients. -/
theorem cosetCoefficientsLinearMap_tmul (p : R[T;T⁻¹]) (g : π) :
    cosetCoefficientsLinearMap f S R (p ⊗ₜ[R] MonoidAlgebra.single (g : π ⧸ S) 1) =
      p ⊗ₜ[R] MonoidAlgebra.single (f g : π' ⧸ S.map f) 1 := by
  rw [cosetCoefficientsLinearMap, LinearMap.baseChange_tmul,
    MonoidAlgebra.mapDomainLinearMap_single]
  rfl

/-- The action on `R[π/S][t^{±1}]` on the multiples of a coset. -/
theorem cosetCoefficients_ρ_tmul (φ : π →* Multiplicative ℤ) (h g : π) (p : R[T;T⁻¹]) :
    (cosetCoefficients S φ R).ρ h (p ⊗ₜ[R] MonoidAlgebra.single (g : π ⧸ S) 1) =
      ((LaurentPolynomial.T (φ h).toAdd : R[T;T⁻¹]) * p) ⊗ₜ[R]
        MonoidAlgebra.single ((h * g : π) : π ⧸ S) 1 := by
  refine (coefficientRep_tmul φ R (Representation.ofMulAction R π (π ⧸ S)) h p _).trans ?_
  rw [Representation.ofMulAction_single]
  rfl

/-- The map of coefficients `R[π/S][t^{±1}] → R[π'/f(S)][t^{±1}]`, `p ⊗ g S ↦ p ⊗ f(g) f(S)`. -/
def cosetCoefficientsMap :
    cosetCoefficients S (φ.comp f) R ⟶ Rep.res f (cosetCoefficients (S.map f) φ R) :=
  Rep.ofHom ⟨cosetCoefficientsLinearMap f S R, fun h => by
    refine (cosetBasis S R).ext fun c => ?_
    induction c using QuotientGroup.induction_on with
    | H g =>
    rw [cosetBasis_apply]
    change cosetCoefficientsLinearMap f S R ((cosetCoefficients S (φ.comp f) R).ρ h
        (1 ⊗ₜ[R] MonoidAlgebra.single (g : π ⧸ S) 1)) =
      (cosetCoefficients (S.map f) φ R).ρ (f h) (cosetCoefficientsLinearMap f S R
        (1 ⊗ₜ[R] MonoidAlgebra.single (g : π ⧸ S) 1))
    rw [cosetCoefficients_ρ_tmul, cosetCoefficientsLinearMap_tmul, cosetCoefficientsLinearMap_tmul,
      cosetCoefficients_ρ_tmul, map_mul]
    rfl⟩

variable {L : SimplicialObject (Action Type π)} {M : SimplicialObject (Action Type π')}
  (θ : L ⟶ M ⋙ Action.res Type f)

/-- The identity of the Laurent polynomials, with the actions of a subgroup of `π` and of its image.
-/
def subgroupCoefficientsMap :
    subgroupCoefficients S (φ.comp f) R ⟶
      Rep.res (f.subgroupMap S) (subgroupCoefficients (S.map f) φ R) :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

/-- The map of twisted chains with coefficients in the cosets of a subgroup that is induced by a
homomorphism `f` and a bijective map of simplicial sets is an isomorphism. -/
theorem isIso_twistedChainsMap_cosetCoefficientsMap (hθ : ∀ n, Function.Bijective (θ.app n).hom) :
    IsIso (twistedChainsMap f θ (cosetCoefficientsMap f S φ R)) := by
  have h1 := isIso_twistedChainsMap_cosetInclusion S (φ.comp f) R L
  have h2 := isIso_twistedChainsMap_cosetInclusion (S.map f) φ R M
  have h3 : IsIso (twistedChainsMap (f.subgroupMap S) (subgroupSimplicialMap f S θ)
      (subgroupCoefficientsMap f S φ R)) :=
    isIso_twistedChainsMap (f.subgroupMap_surjective S) (fun n => hθ n) Function.bijective_id
  have h4 : twistedChainsMap S.subtype (𝟙 (L ⋙ Action.res Type S.subtype))
        (cosetInclusion S (φ.comp f) R) ≫ twistedChainsMap f θ (cosetCoefficientsMap f S φ R) =
      twistedChainsMap (f.subgroupMap S) (subgroupSimplicialMap f S θ)
        (subgroupCoefficientsMap f S φ R) ≫
        twistedChainsMap (S.map f).subtype (𝟙 (M ⋙ Action.res Type (S.map f).subtype))
          (cosetInclusion (S.map f) φ R) := by
    refine HomologicalComplex.hom_ext _ _ fun n => twistedChains_hom_ext fun x v => ?_
    obtain ⟨p, rfl⟩ := exists_eq_smul_one_tmul_one R v
    refine (congrArg _ (twistedChainsMap_f_twistedChain _ _ _ n x _)).trans ?_
    refine (twistedChainsMap_f_twistedChain _ _ _ n _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (twistedChainsMap_f_twistedChain _ _ _ n x _)).symm
    refine Eq.trans ?_ (twistedChainsMap_f_twistedChain _ _ _ n _ _).symm
    refine congrArg (twistedChain (cosetCoefficients (S.map f) φ R) M n ((θ.app (op ⦋n⦌)).hom x)) ?_
    change cosetCoefficientsLinearMap f S R
        (p • ((1 : R[T;T⁻¹]) ⊗ₜ[R] MonoidAlgebra.single ((1 : π) : π ⧸ S) (1 : R))) =
      p • ((1 : R[T;T⁻¹]) ⊗ₜ[R] MonoidAlgebra.single ((1 : π') : π' ⧸ S.map f) (1 : R))
    rw [map_smul, cosetCoefficientsLinearMap_tmul, map_one]
  have h5 : IsIso (twistedChainsMap S.subtype (𝟙 (L ⋙ Action.res Type S.subtype))
        (cosetInclusion S (φ.comp f) R) ≫ twistedChainsMap f θ (cosetCoefficientsMap f S φ R)) := by
    rw [h4]
    infer_instance
  exact IsIso.of_isIso_comp_left (twistedChainsMap S.subtype (𝟙 (L ⋙ Action.res Type S.subtype))
        (cosetInclusion S (φ.comp f) R)) _

end Published3.TwistedHomology

end
