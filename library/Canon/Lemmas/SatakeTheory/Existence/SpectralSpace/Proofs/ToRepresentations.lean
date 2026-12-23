import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.TightDescent

/-!
# From bundles at classes of labels to bundles on formal neighbourhoods

A tuple with a point of `W` for each class of linked labels gives a map from the formal
neighbourhood of the tuple to `W`: on the incidences near one class it is constant, with value the
point of the class.

## Main definitions and results

* `SatakeTheory.tightValue X W`: the values at tight incidences.
* `SatakeTheory.exists_toRepresentations`: the map to the spaces of representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands InfinityCat.mappingFibration
  SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory

/-- Maps over the base out of the product with a left fibration come from maps to the mapping
object. -/
theorem exists_uncurry_eq {S : SSet.{u}} {T N W : Over S} (hT : SSet.leftFibrations T.hom)
    (g : Over.mk (pullback.snd T.hom N.hom ≫ N.hom) ⟶ W) :
    ∃ f : T ⟶ mappingFibration N W, mappingFibration.uncurry f = g := by
  obtain ⟨r, -, hr, her, -⟩ := exists_deformation T.hom N.hom hT
  let w : (arrowsOut N).obj T ⟶ W := Over.homMk (r ≫ g.left) (by
    rw [Category.assoc, Over.w g]
    exact hr)
  refine ⟨ofAdjunct w, Over.OverMorphism.ext ?_⟩
  rw [← constTriple_adjunctMap, adjunctMap_ofAdjunct]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.left) her).trans (Category.id_comp _))

/-- Restriction of the ends and composition with evaluation. -/
theorem uncurry_precomp {S : SSet.{u}} {T N N' W : Over S} (j : N' ⟶ N)
    (f : T ⟶ mappingFibration N W) :
    (mappingFibration.uncurry (f ≫ precomp j W)).left =
      pairsEnd j T ≫ (mappingFibration.uncurry f).left := by
  rw [← constTriple_adjunctMap, ← constTriple_adjunctMap, adjunctMap_precomp, ← Category.assoc,
    constTriple_endMap, Category.assoc]

/-- Maps over a base lift along a trivial fibration over it. -/
theorem exists_comp_eq_of_rlp {S : SSet.{u}} {T V V' : Over S} (p : V ⟶ V')
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p.left) (g : T ⟶ V') :
    ∃ f : T ⟶ V, f ≫ p = g := by
  have := hp (initial.to T.left) inferInstance
  have sq : CommSq (initial.to V.left) (initial.to T.left) p.left g.left :=
    ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨Over.homMk sq.lift (by rw [← Over.w p, sq.fac_right_assoc, Over.w g]),
    Over.OverMorphism.ext sq.fac_right⟩

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  [IsSeparated X.hom]

/-- The point of `W` at the class of a tight incidence. -/
def tightValue : pullback (spectralSpace X W).hom
    ((tightIncidences X).ι ≫ (operationIncidence X).hom) ⟶ W.points :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ classOfTight X)
      (by rw [Category.assoc, classOfTight_hom]; exact pullback.condition) ≫
    spectralSpace.value X W

/-- The point is over the algebra of the incidence. -/
theorem tightValue_proj : tightValue X W ≫ W.proj =
    (pullback.snd _ _ ≫ (tightIncidences X).ι ≫ (operationIncidence X).hom) ≫
      operationTuples.toAlgebras X := by
  rw [tightValue, Category.assoc, spectralSpace.value_proj, pullback.lift_fst_assoc]
  exact pullback.condition_assoc _

/-- **The map to the spaces of representations**: its value at a tight incidence is the point at the
class of the incidence. -/
theorem exists_toRepresentations [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hP : PreservesFiniteProductsOfPoints W.obj) :
    ∃ f : spectralSpace X W ⟶ representationPoints X W,
      pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
        (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W := by
  obtain ⟨f₀, hf₀⟩ := exists_uncurry_eq (leftFibrations_spectralSpace X W)
    (N := Over.mk ((tightIncidences X).ι ≫ (operationIncidence X).hom))
    (W := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj)
    (Over.homMk (pullback.lift (tightValue X W) _ (tightValue_proj X W)) (pullback.lift_snd _ _ _))
  obtain ⟨f, rfl⟩ := exists_comp_eq_of_rlp _ (rlp_precomp_tight hT W.property hP) f₀
  refine ⟨f, ?_⟩
  rw [← Category.assoc, ← uncurry_precomp, hf₀]
  exact pullback.lift_fst _ _ _

end SatakeTheory
