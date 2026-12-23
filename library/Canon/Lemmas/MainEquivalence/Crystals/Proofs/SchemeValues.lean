import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasPullback
import Canon.Lemmas.SatakeTheory.DerivedFoundations.QuotientPrestacks

/-!
# Values of maps to a scheme at points

A map from a prestack in groupoids to a functor of sets has a value at each point.  If the functor
is that of the points of a scheme, then the value is a map from the affine scheme of the point, and
it is the composite of the map with that of the point.

## Main definition

* `DerivedGeometry.ClassicalPrestack.functorValue`: the value at a point.

## Main results

* `DerivedGeometry.ClassicalPrestack.pointFunctor_comp`: values in a scheme as maps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace DerivedGeometry.ClassicalPrestack

section Functor

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k} {F : CommAlgCat.{u} k ⥤ Type u}
  (Φ : Z.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory)

/-- The value of a map to a functor of sets at a point. -/
def functorValue (a : Z.obj) : F.obj (Z.p.obj a) :=
  F.map (eqToHom (Φ.w_obj a)) (Φ.obj a : F.Elements).2

theorem obj_eq_functorValue (a : Z.obj) :
    (Φ.obj a : F.Elements) = ⟨Z.p.obj a, functorValue Φ a⟩ := by
  have h {x : F.Elements} {B : CommAlgCat.{u} k} (hB : x.1 = B) :
      x = ⟨B, F.map (eqToHom hB) x.2⟩ := by
    subst hB
    exact Sigma.ext rfl (heq_of_eq (by simp))
  exact h (Φ.w_obj a)

/-- The values at two points with a map between them. -/
theorem map_functorValue {a b : Z.obj} (f : a ⟶ b) :
    F.map (Z.p.map f) (functorValue Φ a) = functorValue Φ b := by
  let g : (Φ.obj a : F.Elements) ⟶ Φ.obj b := Φ.map f
  have h : g.1 ≫ eqToHom (Φ.w_obj b) = eqToHom (Φ.w_obj a) ≫ Z.p.map f := by
    have h : g.1 = eqToHom (Φ.w_obj a) ≫ Z.p.map f ≫ eqToHom (Φ.w_obj b).symm :=
      Functor.congr_hom Φ.w f
    exact (congrArg (· ≫ eqToHom (Φ.w_obj b)) h).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (Z.p.map f ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)))))
  refine (F.map_comp_apply _ _ _).symm.trans ?_
  rw [← h]
  exact (F.map_comp_apply _ _ _).trans (congrArg _ g.2)

end Functor

variable {k : Type u} [Field k] {Z : ClassicalPrestack k} {X : Over (Spec (CommRingCat.of k))}
  (Φ : Z.toBasedCategory ⥤ᵇ (schemePointsPrestack X).toBasedCategory)

/-- **The map of a point** with a map to a scheme is the map of its value. -/
theorem pointFunctor_comp (a : Z.obj) : (pointFunctor Z (𝟙 (pointSpec a))).comp Φ =
    ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map (functorValue Φ a)) := by
  have : (schemePointsPrestack X).p.Faithful :=
    inferInstanceAs (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X)).Faithful
  refine SatakeTheory.DerivedFoundations.basedFunctor_ext fun z => ?_
  let t := (sliceSection Z (𝟙 (pointSpec a))).obj z
  have h : (sliceToScheme Z (𝟙 (pointSpec a))).obj t = z :=
    Functor.congr_obj (sliceSection_comp Z _) z
  refine (obj_eq_functorValue Φ t.1).trans ?_
  rw [← map_functorValue Φ t.2.down, ← h]
  let g : pointSpec a ⟶ X := functorValue Φ a
  let i := (algSpec (CommRingCat.of k)).map (Z.p.map (Y := t.1) t.2.down).op
  exact congrArg (Sigma.mk (Z.p.obj t.1)) (congrArg (· ≫ g) (Category.comp_id i).symm)

end DerivedGeometry.ClassicalPrestack

end
