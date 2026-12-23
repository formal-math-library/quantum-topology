import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.MainEquivalence.FixedPart
import Canon.MainEquivalence.GerbePullback
import Canon.MainEquivalence.TorsorTwist

/-!
# Central subgroups and half-twisted crystals on the stack of bundles

Let `F` be a central subgroup of `G`. Its points act on every half-twisted crystal on the stack of
`G`-bundles, naturally, and a torsor of `F` on the curve translates these crystals. Half-twisted
crystals are linear over the field and idempotents split, so a finite subgroup decomposes them.

## Main definitions

* `SatakeTheory.MainEquivalence.pullHalfTwisted`: pullback of half-twisted crystals along a morphism
  with an isomorphism of lines.
* `SatakeTheory.MainEquivalence.centralAction`: the action of the points of a central subgroup.
* `SatakeTheory.MainEquivalence.translation`: translation by its torsors.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
  ClassicalLanglands DerivedGeometry LanglandsStatement SSet
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Prestack

variable {X Y : ClassicalPrestack k} (L : StackLine X)

/-- **Half-twisted crystals are linear** over the field. -/
instance linearHalfTwisted : Linear k (StableHomotopy (isStableCategory_halfTwisted L)) :=
  CoarseFunctor.linearOfFaithful k (ofHalfTwisted L)

instance linear_ofHalfTwisted : (ofHalfTwisted L).Linear k :=
  CoarseFunctor.linear_linearOfFaithful k _

/-- **Idempotents of half-twisted crystals split.** -/
instance isIdempotentComplete_halfTwisted :
    IsIdempotentComplete (StableHomotopy (isStableCategory_halfTwisted L)) := by
  have := (isStableCategory_halfTwisted L).quasicategory
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    InfinityCat.DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  have : HasCoproductsOfShape ℕ (StableHomotopy (isStableCategory_halfTwisted L)) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  exact Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts

/-- The elements of the centre that act trivially on a line act on the half-twisted crystals. -/
def crystalCentre : lineStabiliser L →* CatCenter (StableHomotopy (isStableCategory_halfTwisted L)) :=
  haveI := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  (restrictCentre (ofHalfTwisted L)).comp ((squareRootGerbe L).hoCentre.comp (rootCentre L))

variable {L}

/-- **Pullback of half-twisted crystals** along a morphism with an isomorphism of lines. -/
def pullHalfTwisted (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) {M : StackLine Y}
    (e : StackLine.Iso M (L.pullback F)) :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤
      StableHomotopy (isStableCategory_halfTwisted M) :=
  StableHomotopy.map _ _ (halfTwistedPullback (squareRootGerbeMap F e)
    (squareRootGerbeMap_negHom F e))

/-- It is the pullback of crystals on the gerbes. -/
theorem pullHalfTwisted_comp_ofHalfTwisted (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    {M : StackLine Y} (e : StackLine.Iso M (L.pullback F)) :
    pullHalfTwisted F e ⋙ ofHalfTwisted M =
      ofHalfTwisted L ⋙ CoarseFunctor.hoPull (ClassicalPrestack.deRhamMap (squareRootGerbeMap F e)) :=
  (StableHomotopy.map_comp _ (halfTwisted M).ι).symm.trans (StableHomotopy.map_comp (halfTwisted L).ι
    (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (squareRootGerbeMap F e))))

/-- Pullback of half-twisted crystals preserves small colimits. -/
theorem preservesSmallColimits_halfTwistedPullback {M : StackLine Y}
    {Φ : (squareRootGerbe M).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    (hΦ : ∀ P, Φ.map (negHom P) = negHom (Φ.obj P)) :
    SSet.PreservesSmallColimits.{u} (halfTwistedPullback Φ hΦ) := by
  have h := InfinityCat.PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_halfTwisted_ι L)
    (Prestack.preservesSmallColimits_underlyingPullback_field (ClassicalPrestack.deRhamMap Φ))
  exact InfinityCat.Generation.preservesSmallColimits_of_comp_ι _ _ h

section Triangulated

variable (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) {M : StackLine Y}
  (e : StackLine.Iso M (L.pullback F))

instance commShift_pullHalfTwisted : (pullHalfTwisted F e).CommShift ℤ :=
  (StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwisted M) (preservesSmallColimits_halfTwistedPullback _)).choose

instance isTriangulated_pullHalfTwisted : (pullHalfTwisted F e).IsTriangulated :=
  (StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwisted M)
      (preservesSmallColimits_halfTwistedPullback _)).choose_spec

end Triangulated

/-- The action of the centre is that on the gerbe. -/
theorem map_crystalCentre_app (β : lineStabiliser L)
    (N : StableHomotopy (isStableCategory_halfTwisted L)) :
    haveI := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
    (ofHalfTwisted L).map ((crystalCentre L β).app N) =
      ((squareRootGerbe L).hoCentre (rootCentre L β)).app ((ofHalfTwisted L).obj N) :=
  map_restrictCentre_app _ _ _

end Prestack

section Bundles

variable {X F G : Over (Spec (CommRingCat.of k))} [GrpObj F] [GrpObj G] {j : F ⟶ G} [IsMonHom j]
  (hj : IsCentralPoint j) {L : StackLine (bunStack X G)}
  (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L)

/-- **A central subgroup acts on half-twisted crystals** on the stack of bundles. -/
def centralAction : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) →*
    CatCenter (StableHomotopy (isStableCategory_halfTwisted L)) :=
  (crystalCentre L).comp ((bunCentre hj).codRestrict _ hL)

variable [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- **Translation of half-twisted crystals** by a torsor of a central subgroup. -/
abbrev translation (ξ : SchemeTorsor F X)
    (e : haveI := isMonHom_centralMul hj; StackLine.Iso L (L.pullback (bunTwist (centralMul j) ξ))) :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤
      StableHomotopy (isStableCategory_halfTwisted L) :=
  haveI := isMonHom_centralMul hj
  pullHalfTwisted (bunTwist (centralMul j) ξ) e

end Bundles

end SatakeTheory.MainEquivalence

end
