import Canon.Lemmas.MainEquivalence.DeepBundles.ContractedMaps
import Canon.Lemmas.MainEquivalence.DeepBundles.ContractedPairs
import Canon.Lemmas.MainEquivalence.DeepBundles.InductionSteps
import Canon.Lemmas.MainEquivalence.DeepBundles.PositiveFamilies
import Canon.Lemmas.MainEquivalence.Parabolic.LeviInclusion

/-!
# Isomorphisms of deep induced bundles

Isomorphisms of the bundles induced from two Levi bundles of one type are joined by paths to those
of the Levi bundles.

## Main results

* `HopfAlgebra.CellDatum.exists_contractedPair`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open PositiveGradedBialgebra SatakeTheory.Parabolic MainEquivalence

variable {k H X ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [AddCommGroup Y] [Finite ι] [Module.Finite ℤ X] [Module.Free ℤ X] {D : CellDatum k H ι X Y}
  [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {J : Set b.support} {l : X →+ ℤ}
  (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)
  {F : Type u} [Field F] [Algebra k F] [IsCurveField k F] {Z : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {θ : b.support → ℤ} {M M' : BunPoint Z (leviGroup (innerAction D.torus) l)}
  (hM : CellDatum.HasLeviType V J δ (genus k F) θ (restriction C M).family)
  (hM' : CellDatum.HasLeviType V J δ (genus k F) θ (restriction C M').family)

include R hJ hJ' hψ hδ hM hM'

/-- **A path from an isomorphism of the induced bundles** to one of the Levi bundles. -/
theorem HopfAlgebra.CellDatum.exists_contractedPair
    {y : BunPoint Z ((Spec (.of H)).asOver (Spec (.of k)))} [Algebra.FiniteType k y.algebra]
    [IsReduced y.algebra] (v : (inducedFunctor Z (leviInclusion (innerAction D.torus) l)).obj M ⟶ y)
    (v' : (inducedFunctor Z (leviInclusion (innerAction D.torus) l)).obj M' ⟶ y) :
    ∃ (P Q : BunPoint Z (leviGroup (innerAction D.torus) l))
      (j : P.algebra ≃ₐ[k] Polynomial y.algebra) (i : Q.algebra ≃ₐ[k] y.algebra)
      (f : (inducedFunctor Z (leviInclusion (innerAction D.torus) l)).obj M ⟶
        (inducedFunctor Z (leviInclusion (innerAction D.torus) l)).obj P)
      (f' : M' ⟶ P) (a₁ : (inducedFunctor Z (leviInclusion (innerAction D.torus) l)).obj P ⟶ y)
      (a₀ : P ⟶ Q) (g : M ⟶ Q),
      f ≫ a₁ = v ∧ (inducedFunctor Z (leviInclusion _ l)).map f' ≫ a₁ = v' ∧
      f ≫ (inducedFunctor Z (leviInclusion _ l)).map a₀ =
        (inducedFunctor Z (leviInclusion _ l)).map g ∧
      (∀ x, j (f.map.hom x) = Polynomial.C (v.map.hom x)) ∧
      (∀ x, j (f'.map.hom x) = Polynomial.C (v'.map.hom x)) ∧
      (∀ x, a₁.map.hom x = (j x).eval 1) ∧ ∀ x, i (a₀.map.hom x) = (j x).eval 0 := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have (I : Ideal H) : Algebra.FinitePresentation k (H ⧸ I) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  refine exists_contractedPair_of_forall (C := C) v v' fun {W W'} h h' r r' ↦ ?_
  obtain ⟨E, e, q, hq₀, hq₁⟩ := exists_familyAlong_comp
    (π₁ := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction D.torus) (-l)))
    (π₂ := inclusionHom (k := k) (attractorIdeal_neg_le_fixedIdeal (innerAction D.torus) l))
    (fun _ ↦ rfl) r
  obtain ⟨q', hq₂, hq₃⟩ := CellDatum.HasLeviType.exists_familyAlong R V hJ hJ' hψ hδ
    (hM.of_hom hJ hJ' h) (hM'.of_hom hJ hJ' h') e q r'
  obtain ⟨b, V, c, a₀, a₁, κ, -, h₁, ⟨h₂, h₃⟩, h₄, h₅⟩ := exists_contractedFamily (l := -l)
    (by simp [fixedIdeal]) (attractorIdeal_neg_le_fixedIdeal (innerAction D.torus) l) q q'
  obtain ⟨μ, hμ₀, hμ₁⟩ := κ.exists_comp_eq e
  refine ⟨b, V, c, a₀, a₁, μ, h₁, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hμ₀, ← AlgHom.comp_assoc, h₂, AlgHom.comp_assoc, hq₀]
  · rw [hμ₁, ← AlgHom.comp_assoc, h₃, AlgHom.comp_assoc, hq₁]
  · rw [hμ₀, ← AlgHom.comp_assoc, h₄, hq₂]
  · rw [hμ₁, ← AlgHom.comp_assoc, h₅, hq₃]

end
