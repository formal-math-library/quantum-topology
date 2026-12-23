import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.ReductiveValues
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleEdges
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FamilyColourTwist
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FamilyEdges

/-!
# Half-twisted sheaves when scalars are colours

The half-twisted sheaves over operators with a further label of the module are read as half-twisted
sheaves over the operators whose scalars are colours, and universal edges go to universal edges.

## Main results

* `SatakeTheory.ColourPoints.exists_twistedFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- A subfamily over another base lies in the family over that base. -/
abbrev subfamilyInclusion {S T Y : SSet.{u}} (g : S ⟶ T) (q : Y ⟶ T) (A : Y.Subcomplex) :
    pullback g (A.ι ≫ q) ⟶ pullback g q :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ A.ι)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} (c : ColourPoints χ hχ)

include hH in
/-- **Half-twisted sheaves with a further label** as those over operators whose scalars are
colours. -/
theorem ColourPoints.exists_twistedFamily
    (h₁ : ∀ κ : ColourScalarOperation.{u}, κ.IsNoScalar → (sectionsFunctor (moduleFamilyProj k)
      (changeAt c.map c.map_operation κ) (changeAt_base c.map_base κ)).IsEquivalence)
    (h₂ : ∀ κ : ColourScalarOperation.{u},
      KeepsNegationLoops χ hχ (changeAt c.map c.map_operation κ)) :
    ∃ f : pullback (nerveMap furtherLabel) (globalAutomorphicFamily.proj χ hχ) ⟶
        (globalAutomorphicFamily χ hχ : SSet.{u + 1}),
      f ≫ (globalAutomorphicFamily χ hχ).ι = subfamilyInclusion (nerveMap furtherLabel)
        (globalProjection χ hχ) (globalAutomorphicFamily χ hχ) ≫ c.family ∧
      ∀ e, IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ)
          ((pullback.snd (nerveMap furtherLabel) (globalAutomorphicFamily.proj χ hχ)).app _ e) →
        IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) (f.app _ e) := by
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hW := leftFibrations_globalOperations χ hχ hG
  let i := subfamilyInclusion (nerveMap furtherLabel) (globalProjection χ hχ)
    (globalAutomorphicFamily χ hχ)
  have hi : i ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (globalAutomorphicFamily χ hχ).ι :=
    pullback.lift_snd _ _ _
  have hz : ∀ {d} (z : (pullback (nerveMap furtherLabel)
      (globalAutomorphicFamily.proj χ hχ)).obj d),
      (pullback.snd (nerveMap furtherLabel) (correspondenceFamily.proj (globalOperations χ hχ)
        (globalAlgebras χ hχ) (moduleFamilyProj k))).app d (i.app d z) =
          ((pullback.snd (nerveMap furtherLabel) (globalAutomorphicFamily.proj χ hχ)).app d z).1 :=
    fun {d} z => ConcreteCategory.congr_hom (NatTrans.congr_app hi d) z
  have hr : SSet.Subcomplex.range (i ≫ c.family) ≤ globalAutomorphicFamily χ hχ := by
    refine range_le_fullSubcomplex _ fun z => ?_
    have h := (vertex_mem_fullSubcomplex_iff _).1
      ((pullback.snd (nerveMap furtherLabel) (globalAutomorphicFamily.proj χ hχ)).app _ z).2
    rw [← hz] at h
    exact ⟨isHalfTwistedOnCurve_family c h₂ h.1, isHalfTwisted_keepColours_family hH c h.2⟩
  refine ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ _, fun e he => ?_⟩
  have hu := isUniversalGlobalEdge_of_isCoCartesianEdge χ hχ hG hA
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) he
  rw [← hz] at hu
  exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_fullSubcomplex
      (fillsHornsOverEdge_of_isUniversalEdge hW (isUniversalGlobalEdge_family hH c h₁ hu))))

end SatakeTheory

end
