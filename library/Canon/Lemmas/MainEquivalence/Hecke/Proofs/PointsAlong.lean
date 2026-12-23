import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.InitialPoint
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice

/-!
# The points of a prestack along a map of algebras

A point of a prestack and a map from its algebra to another one give points over all algebras under
the latter.  They do not depend on the point up to maps of points.

## Main definitions

* `SatakeTheory.MainEquivalence.pointsAlong`: the points along a map of algebras.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_pointsAlong_natTrans`: the points along two maps agree when
  the two points have a map.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {Z Z' T : ClassicalPrestack k}

/-- The points of a prestack that a point gives along a map from its algebra. -/
abbrev pointsAlong (a : Z.obj) {R : CommAlgCat.{u} k} (f : Z.p.obj a ⟶ R) :
    (ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ Z.toBasedCategory :=
  (ofFunctorMap (coyoneda.map f.op)).comp (pointsTo a)

/-- **Points along a map** are those of every family to whose first member the point maps. -/
theorem nonempty_pointsAlong_comp_natTrans {G : Z.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {a : Z.obj} {R : CommAlgCat.{u} k} {f : Z.p.obj a ⟶ R}
    (F : (ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ T.toBasedCategory)
    {m : G.obj a ⟶ F.obj ⟨R, 𝟙 R⟩} (hm : T.p.IsHomLift f m) :
    Nonempty ((pointsAlong a f).comp G ⟶ F) := by
  let i : (coyoneda.obj (op R)).Elements := ⟨_, 𝟙 _⟩
  let e : (coyoneda.obj (op (Z.p.obj a))).Elements := ⟨_, f ≫ 𝟙 _⟩
  have ha : Z.p.IsHomLift (f ≫ 𝟙 _) (pointLiftHom a e) :=
    (Z.exists_lift a e.2).choose_spec.choose_spec
  have ha' : T.p.IsHomLift (f ≫ 𝟙 _) (G.map (pointLiftHom a e)) := (G.isHomLift_iff _ _).2 ha
  have := T.isStronglyCocartesian_of_isHomLift (f ≫ 𝟙 _) (G.map (pointLiftHom a e))
  have : T.p.IsHomLift (f ≫ 𝟙 _) m := by rwa [Category.comp_id]
  let α := Functor.IsCocartesian.map T.p (f ≫ 𝟙 _) (G.map (pointLiftHom a e)) m
  have hα : T.p.IsHomLift (𝟙 R) α := Functor.IsCocartesian.map_isHomLift T.p _ _ _
  let α' : ((pointsAlong a f).comp G).obj i ⟶ F.obj i := α
  have : T.p.IsHomLift (𝟙 ((ofFunctor (coyoneda.obj (op R))).p.obj i)) α' := hα
  exact ClassicalPrestack.nonempty_natTrans_of_isInitial
    (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op R))) _ _ α'

/-- **Points along two maps** agree in a prestack when the two points have a map there. -/
theorem nonempty_pointsAlong_natTrans {G : Z.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {G' : Z'.toBasedCategory ⥤ᵇ T.toBasedCategory} {a : Z.obj} {b : Z'.obj}
    {g : Z.p.obj a ⟶ Z'.p.obj b} {m : G.obj a ⟶ G'.obj b} (hm : T.p.IsHomLift g m)
    {R : CommAlgCat.{u} k} {f : Z.p.obj a ⟶ R} {f' : Z'.p.obj b ⟶ R} (h : g ≫ f' = f) :
    Nonempty ((pointsAlong a f).comp G ⟶ (pointsAlong b f').comp G') := by
  let e : (coyoneda.obj (op (Z'.p.obj b))).Elements := ⟨_, f' ≫ 𝟙 _⟩
  have hb : Z'.p.IsHomLift (f' ≫ 𝟙 _) (pointLiftHom b e) :=
    (Z'.exists_lift b e.2).choose_spec.choose_spec
  have hb' : T.p.IsHomLift (f' ≫ 𝟙 _) (G'.map (pointLiftHom b e)) := (G'.isHomLift_iff _ _).2 hb
  refine nonempty_pointsAlong_comp_natTrans _ (m := m ≫ G'.map (pointLiftHom b e)) ?_
  have : T.p.IsHomLift (g ≫ f' ≫ 𝟙 R) (m ≫ G'.map (pointLiftHom b e)) := inferInstance
  rwa [Category.comp_id, h] at this

/-- Points along a map over which the point maps to another are those of the other. -/
theorem nonempty_pointsAlong_pointsTo_natTrans {G : Z.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {G' : Z'.toBasedCategory ⥤ᵇ T.toBasedCategory} {a : Z.obj} {b : Z'.obj}
    {f : Z.p.obj a ⟶ Z'.p.obj b} {m : G.obj a ⟶ G'.obj b} (hm : T.p.IsHomLift f m) :
    Nonempty ((pointsAlong a f).comp G ⟶ (pointsTo b).comp G') := by
  let e : (coyoneda.obj (op (Z'.p.obj b))).Elements := ⟨_, 𝟙 _⟩
  have hb : Z'.p.IsHomLift (𝟙 _) (pointLiftHom b e) :=
    (Z'.exists_lift b e.2).choose_spec.choose_spec
  have hb' : T.p.IsHomLift (𝟙 _) (G'.map (pointLiftHom b e)) := (G'.isHomLift_iff _ _).2 hb
  refine nonempty_pointsAlong_comp_natTrans _ (m := m ≫ G'.map (pointLiftHom b e)) ?_
  have : T.p.IsHomLift (f ≫ 𝟙 (Z'.p.obj b)) (m ≫ G'.map (pointLiftHom b e)) := inferInstance
  rwa [Category.comp_id] at this

end SatakeTheory.MainEquivalence

end
