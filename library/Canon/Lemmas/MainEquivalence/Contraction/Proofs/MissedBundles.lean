import Canon.Lemmas.MainEquivalence.Contraction.ChartsOfType
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.MissedTypes
import Canon.Lemmas.MainEquivalence.CurveBundle.BundleParts
import Canon.Lemmas.MainEquivalence.DeepBundles.ParabolicChart
import Canon.MainEquivalence.DeepFamily

/-!
# Constant terms at bundles that the carrier misses

Let `P` be the attractor of a one-parameter group of a torus in a reductive group `G`, with Levi
subgroup `M`. Let a half-twisted crystal on the stack of `G`-bundles be carried by a map whose
bundles have nothing in common with those that come from an open part of the stack of `M`-bundles.
Then its constant term is zero at families of deep bundles in this part.

## Main results

* `MainEquivalence.CoefficientDatum.isZero_coefficient_of_isCarriedBy`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry HopfAlgebra DerivedGeometry ClassicalLanglands LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsTheory.BunPicard SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open PositiveGradedBialgebra SatakeTheory.Parabolic
open Limits (IsZero)

attribute [local instance] ClassicalPrestack.ContractingChart.commRing
  ClassicalPrestack.ContractingChart.algebra

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [IsAffineHom (hopfGroup k H).hom] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Constant terms of carried crystals** are zero at deep bundles that the carrier misses. -/
theorem CoefficientDatum.isZero_coefficient_of_isCarriedBy (hH : IsReductive k H)
    (hM : IsReductive k (H ⧸ fixedIdeal (innerAction φ) l)) (C : TwoChartCover X.hom)
    {D : CoefficientDatum (parabolicToLevi (innerAction φ) l) (parabolicInclusion (innerAction φ) l)
      L} [Algebra.Smooth k D.type.algebra] (hD : ∀ E, D.function E = 0)
    {U : ObjectProperty (BunPoint X (leviGroup (innerAction φ) l))}
    (hU : (bunStack X _).IsOpenPart U) (hUD : U D.type)
    (hdeep : ∀ V : BunPoint X (leviGroup (innerAction φ) l), (D.type ⟶ V) →
      Function.Bijective (algebraMap k V.algebra) →
        IsDeepFamily (innerAction φ) l (restriction C V).family)
    {W : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    (hF : ∀ (w : W.obj) (V : BunPoint X (leviGroup (innerAction φ) l)), U V →
      ∀ y : BunPoint X (hopfGroup k H), (leviBundle V ⟶ y) →
        ((squareRootGerbeProj L).toFunctor.obj (F.obj w) ⟶ y) → Subsingleton y.algebra)
    {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hN : IsCarriedBy F ((ofHalfTwisted L).obj N))
    {b : BundlesOfType X (parabolicToLevi (innerAction φ) l) D.type}
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (parabolicToLevi (innerAction φ) l) D.type) b)
    (hs : b.hom.map.hom.toRingHom.Smooth)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))] :
    IsZero ((D.coefficient b).obj N) := by
  have := Algebra.FinitePresentation.of_finiteType.1
    (inferInstance : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction φ) l))
  refine isZero_coefficient_of_forall_chart
    (fun t _ ht ↦ exists_smooth_coproduct_of_lifting hH L ht) (fun t _ ht ↦ ?_) hD F
    (fun V v hV ↦ ?_) hN hb hs
  · obtain ⟨d, m, n, h, hd⟩ := BunPoint.exists_coproduct D.type t
    have hd' : Algebra.FiniteType k ((bunStack X (leviGroup (innerAction φ) l)).p.obj d) := by
      change Algebra.FiniteType k d.algebra
      rw [← RingHom.finiteType_algebraMap, ← AlgHom.comp_algebraMap
        (Algebra.TensorProduct.productMap m.map.hom n.map.hom)]
      exact hd.comp (RingHom.finiteType_algebraMap.2
        (.trans (R := k) (S := D.type.algebra) (A := TensorProduct k D.type.algebra t.algebra)
          inferInstance inferInstance))
    have : Algebra.FiniteType k ((bunStack X (leviGroup (innerAction φ) l)).p.obj D.type) :=
      inferInstanceAs (Algebra.FiniteType k D.type.algebra)
    exact ⟨d, m, n, smooth_of_coproduct ht h, h⟩
  · obtain ⟨A, _, hA, ⟨a⟩⟩ := exists_smooth_chart hM V hV
    obtain ⟨n, b, y, hb⟩ := exists_homogeneous_basis (innerAction φ)
    have hc := (adjointComodule k H).coact_basis b
    have hd : IsDeepBundle (innerAction φ) l (restriction C V).family :=
      (isDeepFamily_iff ((RingEquiv.ofBijective _ hV).symm.toMulEquiv.isField
        (Field.toIsField k))).1 (hdeep V v hV)
    obtain ⟨s, hs, h⟩ := exists_contractingChart hH a hV (restriction C V) hb hc
      (fun s hs ↦ (hd hb hc s hs).1) fun s hs ↦ (hd hb hc s hs).2
    obtain ⟨B, hB, E, d, g, q, m, x, ω, hUB, hB', hBV, hE, hdom, hq, hd, hω, hz⟩ :=
      exists_contractingChart_of_forall (leviToParabolic_parabolicToLevi _ l) L hA a hV hU
        (hU.of_hom v hUD) hs h
    exact ⟨B, hB, E, d, g, q, m, x, ω, hB', hBV, hE, hdom, hq, hd, hω,
      fun w y f n ↦ hz (fun t u ↦ hF w B hUB _ u (f ≫ t)) n⟩

end MainEquivalence

end
