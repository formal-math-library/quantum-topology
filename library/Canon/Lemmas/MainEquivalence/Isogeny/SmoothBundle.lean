import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MainEquivalence.Parabolic.SmoothBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.AdjointAction
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.MainEquivalence.IsogenyHom

/-!
# Bundles induced along an isogeny are smooth over the stack of bundles

Let `G' → G` be a map of reductive groups in characteristic zero that is an isomorphism of Lie
algebras. The adjoint forms of a `G'`-torsor are those of the induced `G`-torsor. So if a family of
`G'`-torsors on a curve is smooth over the stack of `G'`-torsors, then the induced family of
`G`-torsors is smooth over the stack of `G`-torsors. This holds for isogenies.

## Main results

* `LanglandsSpectral.FamilyAlong.hasThickeningLifts_of_bijective`
* `SatakeTheory.MainEquivalence.hasInfinitesimalLifting_isogeny`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
  LanglandsTheory.BunPicard LanglandsStatement RightComodule
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open scoped TensorProduct

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  (hπ : Function.Bijective (PointDerivation.map π))
include hπ

/-- Adjoint forms of an induced torsor come from the torsor if the map of groups is an isomorphism
of Lie algebras. -/
theorem HomAlong.exists_isReductionForm_of_bijective {B : Type u} [CommRing B] [Algebra k B]
    {T : AffineTorsor k H B} {U : AffineTorsor k H' B} {r : HomAlong π (AlgHom.id k B) T U}
    {I : Ideal T.A} {J : Ideal U.A} (hJ : ∀ a ∈ I, r.toAlgHom a ∈ J)
    (δ : adjointForms T.coaction I) : ∃ ε : adjointForms U.coaction J, r.IsReductionForm δ ε := by
  let b := Module.finBasis k (PointDerivation k H')
  let e := LinearEquiv.ofBijective
    (PointDerivation.map π : PointDerivation k H' →ₗ[k] PointDerivation k H) hπ
  have hc := SatakeTheory.CoarseFunctor.Lambda.adjointCoact_basis (b.map e)
  set c := FDComod.coeff (adjointComodule k H) (b.map e)
  have hc' (j) : adjointCoact k H' (b j) = ∑ i, b i ⊗ₜ π (c i j) := by
    have he : Function.Injective ((PointDerivation.map π).toLinearMap.rTensor H') :=
      (e.rTensor H').injective
    refine he ((rTensor_map_adjointCoact π (b j)).trans ?_)
    rw [show PointDerivation.map π (b j) = b.map e j from rfl, hc, map_sum, map_sum]
    rfl
  obtain ⟨v, rfl⟩ := (adjointFormsEquivRows (b.map e) hc _ _).surjective δ
  refine ⟨adjointFormsEquivRows b (c := fun i j => π (c i j)) hc' _ _
    ⟨fun i => r.toAlgHom (v.1 i), fun i => hJ _ (v.2.1 i), fun j => ?_⟩, fun f => ?_⟩
  · rw [r.coact_apply, v.2.2 j, map_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ ⊗ₜ ·) (antipode_bialgHom_apply π _).symm
  · show r.toAlgHom (formOfRow (b.map e) v.1 f) = formOfRow b _ (π f)
    simp only [formOfRow_apply, map_sum, map_smul]
    rfl

variable [IsAlgClosed k] [CharZero k] {C : TwoChartCurve k}

/-- **Induced families are smooth over the stack of bundles** if the map of groups is an
isomorphism of Lie algebras and the given families are. -/
theorem FamilyAlong.hasThickeningLifts_of_bijective {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {ν : H' →ₗ[k] k} (hν : IsNormalizedIntegral ν) {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C R} {U : TwoChartTorsor H' C R} (r : FamilyAlong π T U)
    (hU : U.HasThickeningLifts) : T.HasThickeningLifts := by
  have : Algebra.Smooth k H := smooth_of_charZero
  have : Algebra.Smooth k H' := smooth_of_charZero
  intro B B₀ _ _ _ _ p hp sq E E₀ q φ₀ f
  obtain ⟨U₀, ⟨g₀⟩⟩ := U.exists_hom φ₀
  obtain ⟨r₀, hr₀⟩ := r.exists_familyAlong_hom f g₀
  obtain ⟨U₁, ⟨u⟩⟩ : ∃ U₁ : TwoChartTorsor H' C B, Nonempty (TwoChartTorsor.Hom p U₁ U₀) := by
    obtain ⟨G, _, _, _, π', μ', hπ', hμ', ⟨O⟩⟩ :=
      exists_ambient_orbitChart (BialgHom.id k H') Function.surjective_id hν
    have : Algebra.Smooth k G := smooth_of_charZero
    obtain ⟨N, e, σ, he, hσ, -, htop⟩ := exists_isSelfPairing_det_eq_one k G
    exact O.exists_thickening_family hπ' hσ he hμ' htop U₀ hp sq
  obtain ⟨N, e, σ, he, hσ, -, htop⟩ := exists_isSelfPairing_det_eq_one k H
  obtain ⟨T₁, ⟨r₁⟩⟩ := exists_familyAlong π hσ he hμ htop U₁
  obtain ⟨t, ht⟩ := r₁.exists_hom r₀ hσ he hμ htop u
  have hr : r₁.FormsReduce t u := fun δ => by
    obtain ⟨ε, hε⟩ := r₁.hom.exists_isReductionForm_of_bijective hπ (J := u.homOverlap.ker)
      (fun a ha => ((DFunLike.congr_fun ht.comp a).symm.trans
        (congrArg r₀.hom.toAlgHom ha)).trans (map_zero _)) δ
    have h : δ - t.formsCech (0, 0) = δ :=
      (congrArg (δ - ·) (map_zero t.formsCech)).trans (sub_zero δ)
    exact ⟨0, 0, ε, h.symm ▸ hε⟩
  obtain ⟨V, v, s, hv⟩ := exists_familyAlong_lift hμ hp sq q ht hr
  obtain ⟨φ, G, hφ, hG⟩ := hU p hp sq V U₀ v φ₀ g₀
  obtain ⟨F, hF⟩ := r.exists_hom s hσ he hμ htop G
  exact ⟨φ, F, hφ, FamilyAlong.maps_eq_of_commutes_left hσ he hμ htop hφ (hF.trans hv) hr₀ hG⟩

end LanglandsSpectral

namespace SatakeTheory.MainEquivalence

open LanglandsSpectral
open _root_.MainEquivalence (IsIsogeny nonempty_familyAlong_inducedFunctor)

attribute [local instance] StatementNotions.isAffineHom_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Bundles induced along an isogeny are smooth over the stack of bundles** if the given bundles
are. -/
theorem hasInfinitesimalLifting_isogeny (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) {a : (bunStack X (hopfGroup k H₁)).obj}
    (ha : (bunStack X (hopfGroup k H₁)).HasInfinitesimalLifting a) :
    (bunStack X (hopfGroup k H₂)).HasInfinitesimalLifting
      ((bunStackMap X (isogenyHom φ)).obj a) := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H₁›
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H₂›
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨μ, hμ⟩ := h₂.exists_isNormalizedIntegral
  obtain ⟨ν, hν⟩ := h₁.exists_isNormalizedIntegral
  let A : Restriction C a := restriction C a
  let B : Restriction C ((bunStackMap X (isogenyHom φ)).obj a) := restriction C _
  obtain ⟨r⟩ : Nonempty (FamilyAlong φ B.family A.family) :=
    nonempty_familyAlong_inducedFunctor A B
  exact B.hasInfinitesimalLifting_iff.2 (r.hasThickeningLifts_of_bijective
    (h.bijective_map h₁ h₂) hμ hν (A.hasInfinitesimalLifting_iff.1 ha))

end SatakeTheory.MainEquivalence

end
