import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.IrreducibleSums
import Canon.Lemmas.MainEquivalence.Isogeny.FieldLabels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitCoefficients
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData
import Canon.Lemmas.MainEquivalence.TStructure.ExactSums
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.ArcInvariance
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepOrbits
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepReach

/-!
# Exact coefficients of the values of representations

Let `V` be a representation of the dual group.  The Whittaker coefficients on the orbit of `1` of
the Hecke functor of `V` at a point are sums of coefficients on the orbits of dominant coweights.
So they are exact at deep families of bundles.  Every family of bundles is an inverse image of a
deep one, up to changes that do not matter to coefficients.

See more: Faergeman–Raskin, *Non-vanishing of geometric Whittaker coefficients for reductive
groups*, Section 5.

## Main results

* `SatakeTheory.MainEquivalence.exists_isTExact_hoActionAtPoint`: exact coefficients.
* `SatakeTheory.MainEquivalence.exists_isDeep_orbitRoot`: deep families see all coefficients.
* `SatakeTheory.MainEquivalence.exists_orbitRoot_isTExact`: exact coefficients see all coefficients.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor MonoidalCategory SSet LanglandsTheory
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.PointFibre (ratPoint)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {ι : Type u} [Fintype ι] {Λ : Type u}
  [AddCommGroup Λ] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}

/-- The coefficients on an orbit preserve coproducts. -/
theorem preservesCoproducts_orbitCoefficient {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
    {E : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k E.algebra] {ν : Λ →+ ℤ}
    (c : OrbitRoot L ht D b E ν) [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]
    (J : Type u) : PreservesColimitsOfShape (Discrete J) (orbitCoefficient L ht D b c) := by
  let f := toOrbit D b b.height ν E.algebra
  have := c.isIso
  have h₀ : Algebra.Smooth E.algebra (MvPolynomial (D.OrbitIndex b b.height ν) E.algebra) :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  have hf : (f ≫ c.hom.map).hom.toRingHom.Smooth :=
    (RingHom.smooth_algebraMap.2 h₀).comp (.of_bijective (f := c.hom.map.hom.toRingHom)
      (ConcreteCategory.bijective_of_isIso c.hom.map))
  have := Joint.preservesCoproducts_coefficient c.point (f ≫ c.hom.map).hom
    (c.hom.map.hom (D.orbitCharacter b b.height ν E.algebra)) hf J
  delta orbitCoefficient RegluedRoot.coefficient
  infer_instance

variable [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
  (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t)

/-- **Deep families see all coefficients** on an orbit. -/
theorem exists_isDeep_orbitRoot (𝒜 : HalfFormAtlas X) (A : AdjointForm k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (m : ℕ) {ν : Λ →+ ℤ} {E : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k E.algebra]
    (c : OrbitRoot L ht D b E ν) [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] :
    ∃ (Q : OffPoint (hopfGroup k H) (pointCover ht)) (_ : Algebra.Smooth k Q.algebra)
      (_ : IsDeep L ht m Q) (c₀ : RegluedRoot L Q (𝟙 Q.algebra) (loopSection k H Q.algebra 1))
      (Θ : _) (_ : IsLoopValue hG 𝒜 A hG' ht c₀.discSection hL Θ) (c' : OrbitRoot L ht D b Q ν)
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point)),
      c₀.HasValues Θ (ofHalfTwisted L) c' ∧
      ∀ T, IsZero ((c'.coefficient (D.orbitCharacter b b.height ν Q.algebra)).obj T) →
        IsZero ((c.coefficient (D.orbitCharacter b b.height ν E.algebra)).obj T) := by
  obtain ⟨n, hn⟩ := exists_keepsArcs (D.orbitPoint b b.height ν k)
  obtain ⟨Q, B, i, j, u, hQ, hQ', hi, hi', hu, ⟨e, he⟩, ⟨c₀⟩⟩ :=
    exists_isDeep (L := L) (ht := ht) hG (max m n) E
  obtain ⟨Θ, hΘ⟩ := exists_isLoopValue hG 𝒜 A hG' ht c₀.discSection hL
  obtain ⟨c', hc', hΘ'⟩ := exists_regluedRoot hG 𝒜 A hG' hL c₀ hΘ.some
    (toOrbit D b b.height ν Q.algebra) (D.orbitPoint b b.height ν Q.algebra)
  exact ⟨Q, hQ, hQ'.anti (le_max_left _ _), c₀, Θ, hΘ, c', hc', hΘ', fun T hT =>
    isZero_coefficient_of_arc hi hi' (hn.mono (le_max_right _ _)) hu he c c' hT⟩

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] (hGd : IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S}
  {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (ha : IsColourValue hS.1 hG' a) (R : RootDecomposition P.torus D.P) (hDr : D.root = R.rootCurve)
  (hDl : ∀ x l, D.P.toLinearMap x l = l x) (hDt : D.torus = P.torus)
  (hDp : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hDb : P.HasBasedRootDatum D.P b)

include hG hGd hdual hη ha R hDr hDl hDt hDp hDb

/-- **Coefficients on the orbit of `1` of the values of representations are exact**, over deep
families. -/
theorem exists_isTExact_hoActionAtPoint (𝒜 : HalfFormAtlas X) (A : AdjointForm k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (O : RepresentationSheaf X η) :
    ∃ m : ℕ, ∀ (E : OffPoint (hopfGroup k H) (pointCover ht)) (_ : Algebra.Smooth k E.algebra)
      (_ : IsDeep L ht m E) (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)) Θ
      (_ : IsLoopValue hG 𝒜 A hG' ht c₀.discSection hL Θ) (c : OrbitRoot L ht D b E 0)
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)),
      c₀.HasValues Θ (ofHalfTwisted L) c → IsTExact (halfTwistedTStructure hG L)
        DerivedCategory.TStructure.t (hoActionAtPoint a x O.1 ⋙ orbitCoefficient L ht D b c) := by
  obtain ⟨_, hpos⟩ := hDb.isReduced_and_positiveRoots_eq hG
  obtain ⟨n, O', l, hl, hO⟩ := exists_iso_biproduct_irreducible hG hGd (hS := hS) hη ha x O
  have h (j : Fin n) : ∃ κ, P.IsDominant κ ∧ ∃ c c' : ArcGroup k H k,
      D.tpow (ofAdd (-κ)) = ArcGroup.toLoopGroup k H k c * D.tpow (ofAdd (l j)) *
        ArcGroup.toLoopGroup k H k c' := by
    obtain ⟨κ, hκ, c, c', h⟩ := D.exists_cartan b (D.tpow (ofAdd (-l j)))
    refine ⟨κ, (BorelTorus.isDominant_iff hDl hpos).2 hκ, c', c, ?_⟩
    rw [ofAdd_neg, map_inv] at h ⊢
    rw [inv_eq_iff_eq_inv.1 h]
    group
  choose κ hκ hκl using h
  choose m hm using fun j => exists_isTExact_orbitCoefficient hG 𝒜 A hG' (ht := ht) hL R hDr hDl hDt
    hDp hDb hGd hdual (hκ j)
  refine ⟨Finset.univ.sup m, fun E _ hE c₀ Θ hΘ c _ hc => ?_⟩
  choose c' h' hc' using fun j => exists_regluedRoot hG 𝒜 A hG' hL c₀ hΘ.some
    (toOrbit D b b.height (κ j) E.algebra) (D.orbitPoint b b.height (κ j) E.algebra)
  refine IsTExact.of_iso_biproduct (G := fun j => orbitCoefficient L ht D b (c' j)) (fun j => ?_)
    fun T => ?_
  · exact hm j E (hE.anti (Finset.le_sup (Finset.mem_univ j))) hΘ (hc' j)
  · have : PreservesFiniteCoproducts (orbitCoefficient L ht D b c) :=
      preservesFiniteCoproducts_of_small (preservesCoproducts_orbitCoefficient c)
    obtain ⟨i⟩ := hO T
    obtain ⟨i'⟩ := (biproduct.isBilimit fun j => (hoActionAtPoint a x (O' j).1).obj
      T).nonempty_obj_iso_biproduct (orbitCoefficient L ht D b c) fun j =>
        let ⟨e⟩ := nonempty_orbitCoefficient_iso hG hGd hdual hη hS ha ht D b R hDt hDr hDl hDp hDb
          𝒜 A hL (O' j) (hl j) (hκ j) (hκl j) c₀ hΘ c hc (c' j) (hc' j)
        ⟨e.app T⟩
    exact ⟨(orbitCoefficient L ht D b c).mapIso i ≪≫ i'⟩

/-- **Exact coefficients see all coefficients**: for two representations, each coefficient on the
orbit of `1` is seen by one at which the coefficients of their values are exact. -/
theorem exists_orbitRoot_isTExact (V V' : RepresentationSheaf X η)
    {E : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k E.algebra]
    (c : OrbitRoot L ht D b E 0) [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] :
    ∃ (Q : OffPoint (hopfGroup k H) (pointCover ht)) (_ : Algebra.Smooth k Q.algebra)
      (c' : OrbitRoot L ht D b Q 0) (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point)),
      IsTExact (halfTwistedTStructure hG L) DerivedCategory.TStructure.t
        (hoActionAtPoint a x V.1 ⋙ orbitCoefficient L ht D b c') ∧
      IsTExact (halfTwistedTStructure hG L) DerivedCategory.TStructure.t
        (hoActionAtPoint a x V'.1 ⋙ orbitCoefficient L ht D b c') ∧
      ∀ T, IsZero ((c'.coefficient (D.orbitCharacter b b.height 0 Q.algebra)).obj T) →
        IsZero ((c.coefficient (D.orbitCharacter b b.height 0 E.algebra)).obj T) := by
  obtain ⟨θ⟩ := _root_.MainEquivalence.nonempty_canonicalSquareRoot X
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨A⟩ := nonempty_adjointForm hG
  have hL := (leftFibrations_chains (X := X) hG).1
  obtain ⟨m₁, h₁⟩ := exists_isTExact_hoActionAtPoint hG ht hGd hdual hη (hS := hS) ha R hDr hDl hDt
    hDp hDb 𝒜 A hL V
  obtain ⟨m₂, h₂⟩ := exists_isTExact_hoActionAtPoint hG ht hGd hdual hη (hS := hS) ha R hDr hDl hDt
    hDp hDb 𝒜 A hL V'
  obtain ⟨Q, hQ, hQ', c₀, Θ, hΘ, c', hc', hΘ', h⟩ :=
    exists_isDeep_orbitRoot hG (hG' := hG') ht 𝒜 A hL (max m₁ m₂) c
  exact ⟨Q, hQ, c', hc', h₁ Q hQ (hQ'.anti (le_max_left _ _)) c₀ Θ hΘ c' hc' hΘ',
    h₂ Q hQ (hQ'.anti (le_max_right _ _)) c₀ Θ hΘ c' hc' hΘ', h⟩

end SatakeTheory.MainEquivalence

end
