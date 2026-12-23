import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.NoConstantTerm
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.MissedBundles
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.SliceVanishing
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.DeepBundles.DeepDegrees
import Canon.Lemmas.MainEquivalence.Lines.CharacterDegrees
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi
import Canon.Lemmas.MainEquivalence.Reducible.CharacterDegree
import Canon.Lemmas.MainEquivalence.Reducible.DominantDegrees

/-!
# Constant terms of crystals carried by bundles of given degrees

Let a half-twisted crystal be carried by the bundles with a reduction to the Borel subgroup of one
of the degrees `D`. Then it has no constant term at the deep bundles for a Levi subgroup on which a
dominant character of the Levi subgroup has a degree below those of `D`.

## Main results

* `SatakeTheory.MainEquivalence.exists_hasNoConstantTerm_of_isCarriedOver`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsStatement SatakeTheory.Parabolic _root_.MainEquivalence
open DerivedGeometry.ClassicalPrestack (restrictPointsι)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ} {μ : Module.Dual ℤ Λ}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Carried crystals have no constant term** at deep bundles of a degree below those of the
carrier. -/
theorem exists_hasNoConstantTerm_of_isCarriedOver (hμ : P.toBorelTorus.IsDominant μ.toAddMonoidHom)
    {χ : Λ} (hχ : P.toBorelTorus.IsDominantWeight χ)
    (hχμ : ∀ α ∈ P.toBorelTorus.simpleRoots, ∀ c, P.toBorelTorus.IsCoroot α c → μ α = 0 → c χ = 0) :
    ∃ a : ℤ, ∀ {D : Set (Module.Dual ℤ Λ)} {q : Module.Dual ℤ Λ},
      (∀ α ∈ P.toBorelTorus.positiveRoots, 0 < μ α → q α ≤ a) →
      (∀ d ∈ D, q χ < d χ ∧ ∀ α ∈ P.toBorelTorus.positiveRoots, 0 < μ α → d α ≤ 0) →
      ∀ {F : StableHomotopy (isStableCategory_halfTwisted L)},
        IsCarriedOver (ofBorelDegree P.toBorelTorus D) F →
        ∀ (M : BunPoint X (leviGroup (innerAction P.torus) μ.toAddMonoidHom))
          [Algebra.Smooth k M.algebra],
          HasBorelDegree (leviBorelTorus hG P.toBorelTorus _) M q.toAddMonoidHom →
            HasNoConstantTerm P.torus _ F M := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  refine ⟨min (-1) (1 - 2 * curveGenus X), fun {D q} hq hD F hF M _ hM p κ E _ _ hE hs => ?_⟩
  have hM' := isReductive_levi hG P.toBorelTorus μ.toAddMonoidHom
  have hU {y z : BunPoint X (hopfGroup k H)} (f : y ⟶ z) :
      ofBorelDegree P.toBorelTorus D y → ofBorelDegree P.toBorelTorus D z :=
    fun ⟨E₀, d, hd, h, h', ⟨g⟩⟩ => ⟨E₀, d, hd, h, h', ⟨g ≫ f⟩⟩
  refine (CoefficientDatum.untwisted _ p κ).isZero_coefficient_of_isCarriedBy hG hM' C
    (fun _ => rfl) (isOpenPart_forall_hasFibreDegree hM' (leviBorelTorus hG P.toBorelTorus _)
      q.toAddMonoidHom) (fun W c ν hW hc hν => hM.hasFibreDegree hM' hW hc hν)
    (fun V f hV => isDeepFamily_of_hasBorelDegree hG P.toBorelTorus hμ C hV (hM.of_hom hM' f)
      fun α hα h => ?_) _ (fun w V hV y f f' => ?_) (isCarriedBy_restrictPointsι hU hF) hE hs
  · have := hq α hα h
    rw [le_min_iff] at this
    exact ⟨by change q α < 0; omega, by change q α < _; omega⟩
  · obtain ⟨E₀, d, hd, -, hE₀, ⟨g⟩⟩ := w.property
    exact subsingleton_of_isDominantWeight hG hμ hχ hχμ hE₀ (hD d hd).2 hV (hD d hd).1 (g ≫ f') f

end SatakeTheory.MainEquivalence

end
