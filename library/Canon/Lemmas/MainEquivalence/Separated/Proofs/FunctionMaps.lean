import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.PointFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionScalars

/-!
# Functions on affine prestacks, naturally

An affine prestack has a strongly initial point over its algebra.  Its functions are the elements of
this algebra, and functions are pulled back as the maps of algebras do.

## Main definitions and results

* `SatakeTheory.MainEquivalence.functionsAt`: functions as endomorphisms of the unit.
* `SatakeTheory.MainEquivalence.mapUnit_functionsAt`, `SatakeTheory.MainEquivalence.exists_functionsAt`:
  pullbacks.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {T : Prestack k}

/-- **The functions on an affine prestack**, through their values at the initial point. -/
def functionValues (x : DiscretePoint T.proj) (hx : IsStronglyInitial x.pt) :
    End (unitObject T) ≃ₐ[k] x.R :=
  AlgEquiv.ofBijective (AlgHom.ofLinearMap
    { toFun := pointFunctions x
      map_add' := map_add _
      map_smul' := functionAt_smul _ } (map_one (pointFunctions x)) (map_mul (pointFunctions x)))
    (bijective_pointFunctions hx)

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  linearColours

/-- The functions on an affine prestack, as endomorphisms of the unit of its sheaves. -/
def functionsAt (x : DiscretePoint T.proj) (hx : IsStronglyInitial x.pt) :
    x.R ≃ₐ[k] End (𝟙_ (ColoursQCoh hm T)) :=
  (functionValues x hx).symm.trans (AlgEquiv.ofRingEquiv (f := colourFunction hm T) fun c => by
    have h : (toColours hm T).map (c • 𝟙 (unitObject T)) = c • 𝟙 _ := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    refine (congrArg (unitColour hm T).conj h).trans ?_
    rw [Iso.conj_apply, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
    rfl)

/-- The function with a given value. -/
theorem functionsAt_functionValues (x : DiscretePoint T.proj) (hx : IsStronglyInitial x.pt)
    (κ : End (unitObject T)) :
    functionsAt hm x hx (functionValues x hx κ) = colourFunction hm T κ :=
  congrArg (colourFunction hm T) (AlgEquiv.symm_apply_apply (functionValues x hx) κ)

/-- The function with a given value, in terms of values at the initial point. -/
theorem functionsAt_pointFunctions {x : DiscretePoint T.proj} (hx : IsStronglyInitial x.pt)
    (κ : End (unitObject T)) :
    functionsAt hm x hx (pointFunctions x κ) = colourFunction hm T κ :=
  functionsAt_functionValues hm x hx κ

/-- **Functions are pulled back** as the maps of algebras do. -/
theorem mapUnit_functionsAt {T T' : Prestack k} (F : T' ⟶ T) (x : DiscretePoint T.proj)
    (x' : DiscretePoint T'.proj) (hx : IsStronglyInitial x.pt) (hx' : IsStronglyInitial x'.pt)
    (ε : Edge x.pt (x'.map (Hom.points F) (Hom.points_proj F)).pt) (a : x.R) :
    mapUnit (pullbackColourMap hm F) (functionsAt hm x hx a) =
      functionsAt hm x' hx' ((DiscretePoint.hom (x := x)
        (y := x'.map (Hom.points F) (Hom.points_proj F)) ε).hom a) := by
  obtain ⟨κ, rfl⟩ := (bijective_pointFunctions hx).2 a
  exact (congrArg (mapUnit _) (functionsAt_pointFunctions hm hx κ)).trans
    ((colourFunction_pullFunction hm F κ).symm.trans
      ((functionsAt_pointFunctions hm hx' (pullFunction F κ)).symm.trans
        (congrArg (functionsAt hm x' hx') (pointFunctions_pullFunction F ε κ))))

/-- Functions are pulled back along edges over a map of algebras. -/
theorem mapUnit_functionsAt_of_edge {T T' : Prestack k} (F : T' ⟶ T) {x : DiscretePoint T.proj}
    {x' : DiscretePoint T'.proj} (hx : IsStronglyInitial x.pt) (hx' : IsStronglyInitial x'.pt)
    {ε : Edge x.pt (x'.map (Hom.points F) (Hom.points_proj F)).pt} {φ : x.R ⟶ x'.R}
    (hφ : T.proj.app _ ε.edge = (discreteEdge φ).edge) (a : x.R) :
    mapUnit (pullbackColourMap hm F) (functionsAt hm x hx a) =
      functionsAt hm x' hx' (φ.hom a) :=
  (mapUnit_functionsAt hm F x x' hx hx' ε a).trans
    (congrArg (fun f : x.R ⟶ x'.R => functionsAt hm x' hx' (f.hom a)) (DiscretePoint.hom_eq_of_edge
      (x := x) (y := x'.map (Hom.points F) (Hom.points_proj F)) hφ))

/-- **The functions on affine prestacks are the elements of their algebras**, naturally. -/
theorem exists_functionsAt :
    ∃ ψ : ∀ (T : Prestack k) (x : DiscretePoint T.proj) (_ : IsStronglyInitial x.pt),
      x.R ≃ₐ[k] End (𝟙_ (ColoursQCoh hm T)),
      ∀ {T T' : Prestack k} (F : T' ⟶ T) (x : DiscretePoint T.proj) (x' : DiscretePoint T'.proj)
        (hx : IsStronglyInitial x.pt) (hx' : IsStronglyInitial x'.pt)
        (ε : Edge x.pt (x'.map (Hom.points F) (Hom.points_proj F)).pt) (a : x.R),
        mapUnit (pullbackColourMap hm F) (ψ T x hx a) =
          ψ T' x' hx' ((DiscretePoint.hom (x := x)
            (y := x'.map (Hom.points F) (Hom.points_proj F)) ε).hom a) :=
  ⟨fun _ => functionsAt hm, mapUnit_functionsAt hm⟩

end SatakeTheory.MainEquivalence

end
