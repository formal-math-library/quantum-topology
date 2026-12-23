import Canon.Lemmas.CategoryTheory.Functor.ZeroValues
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ChartMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme

/-!
# Crystals on the chart of a point

On the chart of a smooth point of a prestack, crystals are complexes of modules over the
differential operators of the point. Pullback along a map of points is derived inverse image.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- The chart of a point, over its scheme, is natural in the point. -/
theorem deRhamMap_chartMap_chartToScheme {w w' : X.obj} (g : w ⟶ w') :
    deRhamMap (chartMap g) ≫ deRhamMap (chartToScheme X w) =
      deRhamMap (chartToScheme X w') ≫ pointMap g := by
  have h := congrArg (liftedMaps X w' ⋙ ·) (mapElements_comp_sliceToScheme g
    (𝟙 (pointSpec w)) (𝟙 (pointSpec w')) _ ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact Eq.trans (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl))
    ((deRhamMap_congr (F := BasedFunctor.comp (chartMap g) (chartToScheme X w))
      (G := BasedFunctor.comp (chartToScheme X w') (ofFunctorMap
        ((AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).map _))) h).trans
          (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)))

variable [CharZero k]

/-- Pullbacks of crystals compose. -/
theorem hoPull_hoPull {Y Y' Z : Prestack k} (f : Y ⟶ Y') (g : Y' ⟶ Z) :
    hoPull g ⋙ hoPull f = hoPull (f ≫ g) :=
  ((congrArg (StableHomotopy.map _ _) (Prestack.underlyingPullback_comp f g)).trans
    (StableHomotopy.map_comp _ _)).symm

/-- Crystals on the chart of a point. -/
abbrev ChartCrystal (b : X.obj) : Type (u + 1) :=
  StableHomotopy (isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op b))).deRham)

/-- Crystals restricted to the chart of a point. -/
abbrev toChart (b : X.obj) : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ ChartCrystal b :=
  hoPull (deRhamMap (elementsProj X (coyoneda.obj (op b))))

/-- Pullback along a map of charts. -/
abbrev chartPull {b c : X.obj} (g : b ⟶ c) : ChartCrystal b ⥤ ChartCrystal c :=
  hoPull (deRhamMap (chartMap g))

/-- Restrictions to charts are compatible. -/
theorem toChart_chartPull {b c : X.obj} (g : b ⟶ c) : toChart b ⋙ chartPull g = toChart c :=
  (hoPull_hoPull _ _).trans (congrArg hoPull (deRhamMap_chartMap_comp g))

/-- The pullback of the restriction to a chart does not depend on the map of charts. -/
theorem toChart_chartPull_eq {b c : X.obj} (m n : b ⟶ c) :
    toChart b ⋙ chartPull n = toChart b ⋙ chartPull m :=
  (toChart_chartPull n).trans (toChart_chartPull m).symm

/-- Pullbacks along maps of charts compose. -/
theorem chartPull_chartPull {b b' c : X.obj} (f : b' ⟶ b) (g : b ⟶ c) :
    chartPull f ⋙ chartPull g = chartPull (f ≫ g) :=
  (hoPull_hoPull _ _).trans (congrArg hoPull (deRhamMap_chartMap_chartMap f g))

/-- The identity acts as the identity. -/
theorem chartPull_id (b : X.obj) : chartPull (𝟙 b) = 𝟭 (ChartCrystal b) :=
  (congrArg hoPull (deRhamMap_chartMap_id b)).trans
    (congrArg Cat.Hom.toFunctor ((Prestack.qcohHo (k := k)).map_id
      (op (elementsPrestack X (coyoneda.obj (op b))).deRham)))

/-- Crystals on the scheme of a point, on the chart. -/
abbrev ofScheme (w : X.obj) : StableHomotopy (isStableCategory_qcoh
    (LanglandsStatement.schemeDeRham (pointSpec w))) ⥤ ChartCrystal w :=
  hoPull (deRhamMap (chartToScheme X w))

instance (w : X.obj) : (ofScheme w).IsEquivalence :=
  isEquivalence_sheafPullback_chartToScheme X w

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The complex of modules over the operators of a crystal on the chart of a point. -/
def chartOperators (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    ChartCrystal w ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) :=
  (ofScheme w).inv ⋙ toComplex w

instance (w : X.obj) [Algebra.Smooth k (X.p.obj w)] : (chartOperators w).IsEquivalence :=
  inferInstanceAs ((ofScheme w).inv ⋙ toComplex w).IsEquivalence

instance (b : X.obj) [Algebra.Smooth k (X.p.obj b)] :
    (chartOperators b).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_isLeftAdjoint _

/-- The complex of a crystal on the prestack is that of its restriction to the chart. -/
theorem nonempty_chartOperators_iso (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    Nonempty (toChart w ⋙ chartOperators w ≅ chartComplex w) := by
  have h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op w))).deRham)
    (areNaturallyEquivalent_chartToScheme X w)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h
  obtain ⟨i⟩ := h
  exact ⟨Functor.isoWhiskerRight i.symm (chartOperators w) ≪≫ Functor.isoWhiskerLeft
    (chartRestriction w) (Functor.isoWhiskerRight (ofScheme w).asEquivalence.unitIso.symm
      (toComplex w))⟩

/-- Pullback along a map of points is derived inverse image. -/
theorem nonempty_chartPull_iso {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w') :
    Nonempty (chartOperators w ⋙ derivedPullback (X.p.map g).hom ≅
      chartPull g ⋙ chartOperators w') := by
  obtain ⟨e⟩ := nonempty_pointComplex_iso g
  have h : ofScheme w ⋙ chartPull g = pointPullback g ⋙ ofScheme w' :=
    (hoPull_hoPull _ _).trans ((congrArg hoPull (deRhamMap_chartMap_chartToScheme g)).trans
      (hoPull_hoPull _ _).symm)
  obtain ⟨i⟩ := nonempty_inv_square (Functor.leftUnitor (chartPull g)) (eqToIso h.symm)
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i (toComplex w') ≪≫
    Functor.associator _ _ _⟩

end SatakeTheory.CoarseFunctor.Joint
