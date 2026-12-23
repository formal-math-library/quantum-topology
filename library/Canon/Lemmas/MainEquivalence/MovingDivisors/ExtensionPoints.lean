import Canon.Lemmas.MainEquivalence.Quotients.PairsOverAffine

/-!
# Points over an extension of the base

A point of a prestack over an affine scheme `S`, with a point of an `S`-algebra `R`, is a point of
the base change to `R`. Maps of points give maps between these.

## Main definitions

* `SatakeTheory.MainEquivalence.extensionPoint`: the point of the base change.
* `SatakeTheory.MainEquivalence.extensionPointMap`: the maps.
-/

noncomputable section

universe u

open CategoryTheory Opposite
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k} {S R : CommAlgCat.{u} k} {f : S ⟶ R}
  {q : Z.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory} {a b : Z.obj} {g : R ⟶ Z.p.obj a}

/-- The point of the base under a point and a point of the extension. -/
theorem extension_obj_eq (h : f ≫ g = fromBase q a) :
    (ofFunctorMap (coyoneda.map f.op)).obj ⟨Z.p.obj a, g⟩ = q.obj a :=
  (congrArg (Sigma.mk _) h).trans (obj_eq_fromBase q a).symm

/-- A point over an extension of the base, with the point of the extension. -/
def extensionPoint (h : f ≫ g = fromBase q a) :
    FiberProductPoint (ofFunctorMap (coyoneda.map f.op)) q where
  fst := ⟨Z.p.obj a, g⟩
  snd := a
  iso := eqToIso (extension_obj_eq h)
  isHomLift := IsHomLift.eqToHom_domain_lift_id (extension_obj_eq h) rfl

/-- Maps of points over an extension of the base. -/
def extensionPointMap (h : f ≫ g = fromBase q a) (m : a ⟶ b) {g' : R ⟶ Z.p.obj b}
    (h' : f ≫ g' = fromBase q b) (hm : g ≫ Z.p.map m = g') :
    extensionPoint h ⟶ extensionPoint h' where
  fst := affineHom (Z.p.map m) hm
  snd := m
  w := by
    have h₁ : (affineBase S).p.IsHomLift (Z.p.map m)
        ((ofFunctorMap (coyoneda.map f.op)).map (affineHom (Z.p.map m) hm)) :=
      isHomLift_map (ofFunctorMap (coyoneda.map f.op))
        (IsHomLift.map (affineBase R).p (affineHom (Z.p.map m) hm))
    have h₂ : (affineBase S).p.IsHomLift (Z.p.map m) (q.map m) :=
      isHomLift_map q (IsHomLift.map Z.p m)
    exact hom_ext_affineBase (f := Z.p.map m)
      ((IsHomLift.eqToHom_comp_lift_iff _ _ _ (extension_obj_eq h')).2 h₁)
      ((IsHomLift.comp_eqToHom_lift_iff _ _ _ (extension_obj_eq h)).2 h₂)

end SatakeTheory.MainEquivalence

end
