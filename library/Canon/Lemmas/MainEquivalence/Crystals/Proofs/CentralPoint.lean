import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PushedSupport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.SmoothUnits

/-!
# Crystals on a class of points with a central point

Let a class of points of a prestack in groupoids be closed under maps, and let one point `z` of it
have maps to all the others that are compatible with the maps between them.  Then the class is a
retract of the chart of `z`.  So restriction of crystals from the class to `z` is faithful, and a
crystal on the class is compact if its restriction to `z` is.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toCentralChart`, `SatakeTheory.MainEquivalence.ofCentralChart`: the
  retraction.
* `SatakeTheory.MainEquivalence.factorsFiniteSums_of_centralPoint`: compact crystals.
-/

universe u

open CategoryTheory Limits Opposite SSet DerivedGeometry DerivedGeometry.ClassicalPrestack
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh isCocomplete_qcoh)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {O : ObjectProperty X.obj}
  (hO : ∀ {a b : X.obj}, (a ⟶ b) → O a → O b) {z : X.obj} (hz : O z) (s : ∀ x, O x → (z ⟶ x))
  (hs : ∀ {x y : X.obj} (hx : O x) (hy : O y) (f : x ⟶ y), s x hx ≫ f = s y hy)

/-- The maps from a central point, as a morphism to its chart. -/
def toCentralChart : (restrictPoints X O hO).toBasedCategory ⥤ᵇ
    (elementsPrestack X (coyoneda.obj (op z))).toBasedCategory where
  toFunctor :=
    { obj x := ⟨x.obj, s x.obj x.property⟩
      map {x y} f := ⟨f.hom, hs x.property y.property f.hom⟩
      map_id _ := CategoryOfElements.ext _ _ _ rfl
      map_comp _ _ := CategoryOfElements.ext _ _ _ rfl }
  w := rfl

/-- The chart of a point of a class maps to the class. -/
abbrev ofCentralChart : (elementsPrestack X (coyoneda.obj (op z))).toBasedCategory ⥤ᵇ
    (restrictPoints X O hO).toBasedCategory :=
  restrictPointsLift (elementsProj X (coyoneda.obj (op z))) fun x => hO x.2 hz

include s hs in
/-- Restriction from a class of points to the chart of a central point is faithful. -/
theorem faithful_pullbackCrystals_ofCentralChart :
    (pullbackCrystals (ofCentralChart hO hz)).Faithful := by
  have h₁ : deRhamMap (toCentralChart hO s hs) ≫ deRhamMap (ofCentralChart hO hz) = 𝟙 _ := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    ext d x
    rfl
  have h₂ : pullbackCrystals (ofCentralChart hO hz) ⋙ pullbackCrystals (toCentralChart hO s hs) =
      𝟭 _ := by
    refine (StableHomotopy.map_comp _ _).symm.trans ?_
    rw [← Prestack.underlyingPullback_comp, h₁, Prestack.underlyingPullback_id]
    exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)
  have : (pullbackCrystals (ofCentralChart hO hz) ⋙
    pullbackCrystals (toCentralChart hO s hs)).Faithful := h₂ ▸ inferInstance
  exact Functor.Faithful.of_comp _ (pullbackCrystals (toCentralChart hO s hs))

/-- Restriction to the chart of a point of a class is restriction to the point. -/
theorem nonempty_iso_pullbackCrystals_ofCentralChart :
    Nonempty (restrictCrystals O hO ⋙ pullbackCrystals (ofCentralChart hO hz) ≅
      chartRestriction z ⋙ StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (underlyingPullback (deRhamMap (chartToScheme X z)))) := by
  have h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op z))).deRham)
    (areNaturallyEquivalent_chartToScheme X z)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h
  obtain ⟨i⟩ := h
  have h₁ : deRhamMap (ofCentralChart hO hz) ≫ deRhamMap (restrictPointsι X O hO) =
      deRhamMap (elementsProj X (coyoneda.obj (op z))) := rfl
  exact ⟨eqToIso (by
    rw [← StableHomotopy.map_comp, ← Prestack.underlyingPullback_comp, h₁]) ≪≫ i.symm⟩

include hz s hs in
/-- **A crystal on a class of points with a central point is compact** if its restriction to this
point is. -/
theorem factorsFiniteSums_of_centralPoint {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hF : factorsFiniteSums.{u} _ ((chartRestriction z).obj F)) :
    factorsFiniteSums.{u} _ ((restrictCrystals O hO).obj F) := by
  have := faithful_pullbackCrystals_ofCentralChart hO hz s hs
  obtain ⟨_, _⟩ : ∃ _ : (pullbackCrystals (ofCentralChart hO hz)).CommShift ℤ,
      (pullbackCrystals (ofCentralChart hO hz)).IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have (J : Type u) :
      PreservesColimitsOfShape (Discrete J) (pullbackCrystals (ofCentralChart hO hz)) :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _)
      (Prestack.preservesSmallColimits_underlyingPullback_field _) J
  have (Z : Prestack k) : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Z)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  let P := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
    (underlyingPullback (deRhamMap (chartToScheme X z)))
  have : P.IsEquivalence := isEquivalence_sheafPullback_chartToScheme X z
  have : P.asEquivalence.inverse.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨i⟩ := nonempty_iso_pullbackCrystals_ofCentralChart hO hz
  exact Vanishing.factorsFiniteSums_of_faithful (F := pullbackCrystals (ofCentralChart hO hz))
    ((factorsFiniteSums.{u} _).prop_of_iso (i.app F).symm
      (Triangulated.factorsFiniteSums_obj P.asEquivalence.toAdjunction hF))

end SatakeTheory.MainEquivalence

end
