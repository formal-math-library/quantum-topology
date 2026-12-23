import Canon.Lemmas.MainEquivalence.Covectors.Proofs.RegularPoints
import Canon.Lemmas.MainEquivalence.Higgs.Proofs.ConstantDerivations
import Canon.Lemmas.MainEquivalence.Regular.RegularCovectors
import Canon.Lemmas.MainEquivalence.Torsors.PositiveRoots
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.RemovedZeros
import Canon.Lemmas.MainEquivalence.Torsors.SplitPairs

/-!
# Vacuum covectors of eigenobjects

An eigenobject with a covector that is regular at one point of the curve has all vacuum covectors.
Two properties of eigenobjects are hypotheses here: the split pairs with deep divisors, and the
covectors of changed bundles.

## Main results

* `SatakeTheory.MainEquivalence.IsCovectorOf.nonempty_splitPairs`: regular covectors give split pairs.
* `SatakeTheory.MainEquivalence.isCovectorOf_of_isVacuumCovector`: the vacuum covectors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet DerivedGeometry DerivedGeometry.ClassicalPrestack
  ClassicalLanglands LanglandsStatement LanglandsTheory HopfAlgebra CurveField KaehlerDifferential
  Opposite
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory
open Multiplicative (ofAdd)
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))} (hG : IsReductive k H)
  {ι : Type u} [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b b' : D.P.Base}
  (hsurj : Function.Surjective D.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}

include hG hsurj hev hb' in
/-- **A covector that is regular at one point** gives a split pair, for a crystal with nilpotent
covectors. -/
theorem IsCovectorOf.nonempty_splitPairs {F : RootDecomposition D.torus D.P}
    (hF : D.root = F.rootCurve) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hnil : ∀ (E : BunPoint X (hopfGroup k H)) (_ : IsField E.algebra)
      (ξ : Covector (X := bunStack X (hopfGroup k H)) E), IsCovectorOf α ξ →
      ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
        (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
        IsNilpotentAt ht ξ)
    {E : BunPoint X (hopfGroup k H)} (hE : IsField E.algebra)
    {ξ : Covector (X := bunStack X (hopfGroup k H)) E} (hξ : IsCovectorOf α ξ)
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
    {ht : IsUniformizerAt x t} (h : IsRegularAt D b' ht ξ) : (splitPairs D b α).Nonempty := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨T, ξ, hξ, h⟩ := hξ.exists_isRegularAt hG
    (fun E hE ξ hξ => hξ.toFun_id_eq_zero hG hnil hE) hE h
  obtain ⟨p, hp⟩ := exists_isCovectorAt_loopUnipotent hG hF hev hlpos hb'
    (hnil _ (Field.toIsField k) ξ hξ) h
  exact ⟨p, hξ.exists_isSplitCovector hG hsurj hb' hp⟩

include hG hsurj hev hb' in
/-- **All vacuum covectors** belong to a crystal with a split pair. The hypotheses `h₁` on very
negative bundles and `h₂` on changed bundles hold for eigenobjects. -/
theorem isCovectorOf_of_isVacuumCovector [Module.Free ℤ Λ] (hne : (splitPairs D b α).Nonempty)
    (h₁ : ∀ p ∈ splitPairs D b α,
      (∀ q ∈ splitPairs D b α, p.degree (-b.twoRho) ≤ q.degree (-b.twoRho)) →
      ∃ x, ∃ c : ℕ, ∀ l : Λ →+ ℤ, (∀ i : b.support, c ≤ l (-D.P.root i)) →
        ∀ q : RootPair X D b, q.divisor = p.divisor + .single x l → q ∈ splitPairs D b α)
    (h₂ : ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
      {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
      (r : DiscFrame ht ⟨.of k k, T⟩)
      {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
      {l : Λ →+ ℤ}, b.IsDominantCoweight l → D.tpow (ofAdd l) ∈ modifyingLoops α r ξ →
      (∀ g ∈ modifyingLoops α r ξ, g ∈ D.schubertUnion b l →
        (D.tpow (ofAdd l))⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range) → IsCovectorOf α ξ)
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    (hξ : IsVacuumCovector D b ξ) : IsCovectorOf α ξ := by
  obtain ⟨v, hv, hv'⟩ := hξ
  obtain ⟨n, hn⟩ := b.exists_sum_isPos_eq
  obtain ⟨T, ξ, hp, hξ⟩ : v ∈ splitPairs D b α := by
    refine SplitPair.mem_of_zeros_eq_zero (ρ := -b.twoRho) (n := n) (μ := -D.level b) ?_
      (fun i => ?_) hne (fun p hp q => mem_splitPairs_of_isEquivalent hp) h₁
      (fun p hp q y l hl hf hd hq => mem_splitPairs_or_exists hG hsurj hev hb' h₂ hp hl hf hd hq) hv
    · simp_rw [smul_neg, Finset.sum_neg_distrib, ← hn]
      exact congrArg _ (finsum_cond_eq_sum_of_cond_iff _ (by simp)).symm
    · rw [map_neg, AddMonoidHom.neg_apply, neg_neg, D.level_root,
        b.height_one_of_mem_support i.2]
      norm_num
  exact hξ.of_isSplitCovector hG hp hv'

end SatakeTheory.MainEquivalence

end
