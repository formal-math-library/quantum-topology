import Canon.Lemmas.MainEquivalence.Atlas.Proofs.VacuumAtlas
import Canon.Lemmas.MainEquivalence.Chart.CharacterValue
import Canon.Lemmas.MainEquivalence.Chart.FrameExists
import Canon.Lemmas.MainEquivalence.Torsors.PositiveRoots
import Canon.Lemmas.MainEquivalence.Torsors.RhoPairs
import Canon.Lemmas.MainEquivalence.Torsors.SplitPairs
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.FrameKoszul

/-!
# The vacuum coefficient of a crystal with the vacuum covector

Let a field act on a half-twisted crystal on the stack of bundles. If the crystal has the vacuum
covectors and all its covectors are nilpotent, its vacuum coefficient is not zero: the vacuum
covectors are those of split pairs without zeros, and these have the least degree.

## Main results

* `SatakeTheory.MainEquivalence.exists_not_isZero_coeff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack Limits
  TensorProduct ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement LanglandsTheory
  HopfAlgebra Opposite BunUnipotent
open CategoryTheory.MonoidalCategory Simplicial
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Presentation
open ClassicalLanglands.BunG.TwoChartTorsor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))} {θ : X.left.Modules}
  {P : HopfAlgebra.Pinning k H Λ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {ι : Type u} [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}

/-- **The vacuum coefficient of a crystal with the vacuum covectors** and nilpotent covectors is not
zero. -/
theorem exists_not_isZero_coeff
    (hθ : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
    (hD : D.torus = P.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hb : P.HasBasedRootDatum D.P b)
    (hN : ∀ (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
      (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))),
      IsVacuumCovector D b ξ → IsCovectorOf α ξ)
    (hnil : ∀ (E : BunPoint X (hopfGroup k H)) (_ : IsField E.algebra)
      (ξ : Covector (X := bunStack X (hopfGroup k H)) E), IsCovectorOf α ξ →
      ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
        (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
          IsNilpotentAt ht ξ) :
    ∃ n : ℤ, ¬ IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (Prestack.isStableCategory_qcoh _) coeff).obj (N⟦n⟧)) := by
  by_contra! h0
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨T, χ, ε, δ, M, _, i, hT, hχ, hε, -, hcoeff⟩ := hcoeff
  obtain ⟨w⟩ := nonempty_torusFrame T
  obtain ⟨c⟩ := w.nonempty_rootCocycles D
  obtain ⟨r, a, x, hx, ha, hfree⟩ := c.exists_atlasPoint hG hD
  obtain ⟨l, hl, hl₀, hlχ⟩ := TorusFrame.exists_lineValue_eq hχ.isRootCharacter hG hD w
  have hl₁ (j) : l j ≠ 0 ↔ j ∈ b.support := by
    rw [hl₀, ← hb.image_support, D.P.root.injective.mem_set_image]
    rfl
  obtain ⟨p, hp, hz⟩ := TorusFrame.exists_isPair_of_isRhoTorsor hG hθ hT hb hl fun j => (hl₁ j).2
  obtain ⟨n, hn⟩ := b.exists_sum_isPos_eq
  let A : w.GluedAtlas D c.index c.value L :=
    ⟨a, x, hx, ha, (unipotentRoot i a).root, (unipotentRoot i a).invertible,
      (unipotentRoot i a).square, (unipotentRoot i a).square_surjective⟩
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot i a)) := A.smooth_rootPoint
  refine c.not_isZero_coefficient hG hD hev hb hnil (fun h => hN _ _ ⟨p, hz, h⟩)
    (fun q _ => CurveField.SplitPair.degree_le_degree (n := n) ?_ hz q) hp hl hl₁ A ?_
  · simp_rw [smul_neg, Finset.sum_neg_distrib, ← hn]
    exact congrArg _ (finsum_cond_eq_sum_of_cond_iff _ (by simp)).symm
  · have h := isZero_coefficient_of_isZero_coeff i hε hcoeff hfree h0
    rwa [hlχ a _ _ _ c.root_mem ha] at h

end SatakeTheory.MainEquivalence
