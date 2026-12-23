import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum
import Canon.Lemmas.MainEquivalence.Top.Proofs.SatakeExistence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsLeftAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.Exists
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Proofs.Assembly

/-!
# Langlands functors with their data exist

For each square root of the canonical bundle there is a Langlands functor with all data on which it
depends and its left adjoint.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_langlandsDatum_of_isSatakeMap`: with a given Satake functor.
* `SatakeTheory.MainEquivalence.exists_langlandsDatum`: with any one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry HopfAlgebra LanglandsStatement
  ClassicalLanglands SatakeTheory.CoarseFunctor DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- **A Langlands functor with its data** exists for each square root of the canonical bundle and
each Satake functor `S`: what is true of `S` is true of the Satake functor of the datum. -/
theorem exists_langlandsDatum_of_isSatakeMap (hG : IsReductive k H) (hGd : IsReductive k Hd)
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {C : ∀ BG : Prestack k, (classifyingPoints k Hd ⟶ BG.obj) →
      (representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})) → Prop}
    (hC : C BG η S) : ∃ D : LanglandsDatum X P Pd, D.θ = θ ∧ C D.BG D.η D.S := by
  have : Algebra.Smooth k Hd := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  have hL := isDetLine_detCohomologyLine H X
  obtain ⟨F, hF⟩ := exists_isRhoTorsor P.toBorelTorus hθ
  obtain ⟨χ, hχ⟩ := exists_isExtensionCharacter hG P θ hθω F hF
  obtain ⟨ψ, hψ⟩ := exists_isExponentialCrystal (k := k)
  obtain ⟨d, hd⟩ := exists_isSmoothOfDimension_bunFixedTorus hG P.toBorelTorus X F
  obtain ⟨n, N, a₀, ha₀, hpairs⟩ := BunUnipotentPoint.exists_atlasPoint_curve hG P.toBorelTorus X F
  obtain ⟨g, hg, hmap⟩ := exists_generators_of_atlas (Z := bunUnipotentStack P.toBorelTorus X F)
    (eqToIso ha₀) (fun a => let ⟨b, m₁, m₀, x, hx, hb⟩ := hpairs a
      ⟨b, m₁, m₀, x, hx, fun f₁ f₀ => (hb f₁ f₀).exists⟩)
    (StackLine.pullback (bunUnipotentToBunGroup P.toBorelTorus X F) _)
  obtain ⟨V, hV, ⟨i⟩⟩ := exists_constant_root_of_generators _ g hg hmap
  obtain ⟨⟨coeff, hcoeff⟩, h⟩ := coefficient_clauses hG
    (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i) χ hψ (2 * d)
  obtain ⟨-, -, hcoeff'⟩ := h coeff hcoeff
  obtain ⟨c, hc, hc'⟩ := exists_hasLanglandsLaws hG hGd hη hL hS hcoeff'
  have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff' hc' hc
  have hvac : IsVacuumCoefficient P θ coeff :=
    ⟨F, χ, ψ, d, V, hV, i, hF, hχ, hψ, hd, hcoeff⟩
  exact ⟨⟨θ, BG, η, _, S, coeff, c, _, hθ, hθω, hη, hL, hS, hvac, hc, hc',
    .ofIsRightAdjoint _⟩, rfl, hC⟩

/-- **A Langlands functor with its data** exists for each square root of the canonical bundle. -/
theorem exists_langlandsDatum (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom)) :
    ∃ D : LanglandsDatum X P Pd, D.θ = θ := by
  have : Algebra.Smooth k Hd := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  obtain ⟨BG, η, -, hη, -⟩ := exists_classifyingStack_point k Hd (isEquivalence_toAnimated k)
  obtain ⟨S, hS⟩ := exists_isSatakeMap hG hGd
    ⟨⟨θ, StatementNotions.isInvertible_of_rank_one hθ⟩, hθω.some⟩ hdual hη
  obtain ⟨D, hD, -⟩ := exists_langlandsDatum_of_isSatakeMap hG hGd hθ hθω hη hS
    (C := fun _ _ _ => True) trivial
  exact ⟨D, hD⟩

end SatakeTheory.MainEquivalence

end
