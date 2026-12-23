import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationAdjunct
import Canon.Lemmas.InfinityCat.MappingBaseChange

/-!
# Maps of mapping objects over a map of bases, on maps out of triples

For a map of bases with unique lifts from the first vertex, a map to a mapping object over the old
base, moved to the new one, has as adjunct the adjunct restricted along the map of triples.

## Main results

* `SatakeTheory.adjunctMap_pushBase`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory

variable {S S' : SSet.{u}} {s : S' ⟶ S} (hs : IsDiscreteLeftFibration s) {N W : Over S}
  {N' W' T : Over S'} (g : (Over.pullback s).obj N ⟶ N') (w : (Over.map s).obj W' ⟶ W)

/-- **The adjunct of a map moved to the new base is the adjunct restricted along the triples.** -/
theorem adjunctMap_pushBase (f : T ⟶ mappingFibration N' W') :
    adjunctMap ((Over.map s).map f ≫ pushBase hs g w) =
      mappingFibration.triplesLift hs g T.hom (T.hom ≫ s) rfl ≫ adjunctMap f ≫ w.left := by
  let a : (arrowsOut N).obj ((Over.map s).obj T) ⟶ W :=
    Over.homMk (mappingFibration.triplesLift hs g T.hom (T.hom ≫ s) rfl ≫ adjunctMap f ≫ w.left) (by
      rw [Category.assoc, Category.assoc]
      erw [Over.w w]
      change _ ≫ _ ≫ W'.hom ≫ s = _
      rw [← Category.assoc (adjunctMap f), adjunctMap_hom]
      exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ s) (triplesLift_snd hs g T.hom (T.hom ≫ s) rfl)).trans
          (liftedArrow_target hs N T.hom (T.hom ≫ s) rfl))))
  suffices h : (Over.map s).map f ≫ pushBase hs g w = ofAdjunct a by
    rw [h]
    exact congrArg CommaMorphism.left (adjunct_ofAdjunct a)
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦
    ConcreteCategory.hom_ext _ _ fun t ↦ ?_))
  let k := SSet.yonedaEquiv.symm t
  have key : ∀ (τ τ' : SSet.stdSimplex.obj n.unop ⟶ S) (e : τ = τ') (h : (k ≫ T.hom) ≫ s = τ)
      (h' : (k ≫ T.hom) ≫ s = τ'), mappingFibration.triplesLift hs g (k ≫ T.hom) τ h =
        ((arrowsOut N).map (Over.homMk (U := Over.mk τ) (V := Over.mk τ') (𝟙 _)
          (by simp [e]))).left ≫ mappingFibration.triplesLift hs g (k ≫ T.hom) τ' h' := by
    rintro τ _ rfl h h'
    exact ((congrArg (· ≫ mappingFibration.triplesLift hs g (k ≫ T.hom) τ h)
      (congrArg CommaMorphism.left ((arrowsOut N).map_id (Over.mk τ)))).trans
        (Category.id_comp _)).symm
  refine (congrArg (pushSimplex hs g w) (congrArg
    (fun k : T ⟶ mappingFibration N' W' ↦ k.left.app n t) (ofAdjunct_adjunct f)).symm).trans ?_
  refine MappingSimplex.eq_of_map_eq (Category.assoc k T.hom s) (Over.OverMorphism.ext ?_)
  change mappingFibration.triplesLift hs g (k ≫ T.hom) _ rfl ≫
      (triplesMap N' k T.hom ≫ adjunctMap f) ≫ w.left =
    _ ≫ triplesMap N k (T.hom ≫ s) ≫
      mappingFibration.triplesLift hs g T.hom (T.hom ≫ s) rfl ≫ adjunctMap f ≫ w.left
  rw [key _ _ (Category.assoc k T.hom s) rfl (Category.assoc k T.hom s),
    ← Category.assoc (triplesMap N k (T.hom ≫ s)), triplesLift_natural]
  simp only [Category.assoc]
  rfl

end SatakeTheory

end
