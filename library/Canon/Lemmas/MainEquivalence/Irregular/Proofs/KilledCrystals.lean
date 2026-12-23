import Canon.Lemmas.MainEquivalence.Irregular.Proofs.LoopCoefficients
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.MovedCharts
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.VanishingIntegrals

/-!
# Crystals without Whittaker coefficients

A half-twisted crystal has no Whittaker coefficients at a point if its inner integrals have none, at
the bundles that loops make of versal bundles.

## Main results

* `SatakeTheory.MainEquivalence.killedAt_of_isZero`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement ClassicalLanglands HopfAlgebra SatakeTheory.CoarseFunctor TensorProduct
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {ι Λ : Type u} [Fintype ι] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b b' : D.P.Base}
  {B : BorelTorus k H Λ}
  {F₀ : RootDecomposition B.torus D.P} (hF : D.root = F₀.rootCurve) (hD : D.torus = B.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {μ : Λ →+ ℤ} (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ)
  {N : StableHomotopy (isStableCategory_halfTwisted L)}

include hG hF hD hev hlpos hb' hμ in
/-- **Whittaker coefficients vanish if the inner integrals have none**, at the bundles that loops
make of versal bundles. -/
theorem killedAt_of_isZero
    (hL : ∀ E : OffPoint (hopfGroup k H) (pointCover ht),
      RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1) →
        ∃ Θ, IsBundleFamily (L := L) E Θ)
    (h : ∀ (E : OffPoint (hopfGroup k H) (pointCover ht)) (_ : Algebra.Smooth k E.algebra),
      (∀ F : Glueing E, HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) F.toBun) →
        ∀ Θ, IsBundleFamily (L := L) E Θ → ∃ m₀, ∀ m ≥ m₀,
          ∀ (_ : Algebra.Smooth k (jetBase H E.algebra m))
            (A : RightComodule k H (jetBase H E.algebra m)) (hA : IsJetAction A),
            IsZero ((unipotentIntegral D b hA.isAlgebraCoaction).obj
              ((jetIntegral m (.ofCrystals Θ) D b μ).obj ((ofHalfTwisted L).obj N)))) :
    killedAt L ht D b (fun i => D.P.root' i μ) N := by
  intro P _ c _
  obtain ⟨E, _, S, f, φ, u, n, hE, hf, hf', hn, ⟨c₀⟩⟩ :=
    exists_chart_offPoint L P hG (constantLoop k H P.algebra (D.tpow (.ofAdd μ)))
  have hS : Algebra.Smooth k S := RingHom.smooth_algebraMap.1 (f.hom.comp_algebraMap ▸
    (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k P.algebra›).comp hf)
  obtain ⟨Θ, hΘ⟩ := hL E c₀
  obtain ⟨m₀, hm₀⟩ := h E ‹_› hE Θ hΘ
  have : Algebra.Smooth k (JetAlgebra k H (m₀ + 1)) := JetAlgebra.smooth k H _
  have : Algebra.Smooth k (jetBase H E.algebra (m₀ + 1)) :=
    .comp k E.algebra (E.algebra ⊗[k] JetAlgebra k H (m₀ + 1))
  obtain ⟨A, hA⟩ := exists_isJetAction H E.algebra (m₀ + 1)
  have hz (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (q : S ⟶ S') :
      IsZero (((LoopValues.ofCrystals Θ).whittakerIntegral D b (fun i => D.P.root' i μ) 0
        (φ ≫ q).hom (pointsMap k H (mapCoeffAlgHom q.hom) (ArcGroup.toLoopGroup k H S u *
          pointsMap k H (mapCoeffAlgHom f.hom) (constantLoop k H P.algebra
            (D.tpow (.ofAdd μ)))))).obj ((ofHalfTwisted L).obj N)) := by
    have e : pointsMap k H (mapCoeffAlgHom q.hom) (ArcGroup.toLoopGroup k H S u *
        pointsMap k H (mapCoeffAlgHom f.hom) (constantLoop k H P.algebra (D.tpow (.ofAdd μ)))) =
        ArcGroup.toLoopGroup k H S' ((arcGroupFunctor k H).map q u) *
          constantLoop k H S' (D.tpow (.ofAdd μ)) :=
      (map_mul (pointsMap k H (mapCoeffAlgHom q.hom)) _ _).trans (congrArg₂ (· * ·)
        (loopGroupFunctor_map_toLoopGroup k H q u)
          ((congrArg _ (map_constantLoop k H f _)).trans (map_constantLoop k H q _)))
    rw [e]
    exact isZero_whittakerIntegral hF hD hev hlpos hb' hμ _ _ m₀.succ_pos hA
      (hm₀ (m₀ + 1) m₀.le_succ this A hA) _
  refine isZero_of_forall_derivedPullback fun p => ?_
  obtain ⟨p, rfl⟩ := hf' p
  obtain ⟨S', hS', q, hq, ⟨p, rfl⟩, hz⟩ := exists_isZero_derivedPullback hΘ hn hz c p
  exact ⟨S', hS', f ≫ q, hf.comp hq, ⟨p, rfl⟩, hz⟩

end SatakeTheory.MainEquivalence

end
