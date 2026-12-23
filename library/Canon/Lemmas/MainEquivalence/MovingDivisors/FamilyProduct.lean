import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver

/-!
# Products of families of points over an affine scheme

Two families of points of prestacks over `B` whose images are a given family over an affine scheme
have a product over this scheme, a family of pairs of points.

## Main definitions

* `SatakeTheory.MainEquivalence.mapFirst`: pairs with the image of the first point.
* `SatakeTheory.MainEquivalence.FamilyProduct`: products of families.
-/

noncomputable section

universe u

open CategoryTheory
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- Replace the first of a pair of points by its image. -/
def mapFirst {T Y B T₂ : ClassicalPrestack k} (π : T.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory) (τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    (fiberProduct (π.comp τ) τ₂).toBasedCategory ⥤ᵇ (fiberProduct τ τ₂).toBasedCategory where
  obj y := ⟨π.obj y.fst, y.snd, y.iso, by
    have h : Y.p.obj (π.obj y.fst) = T.p.obj y.fst := π.w_obj y.fst
    exact h ▸ y.isHomLift⟩
  map m := ⟨π.map m.fst, m.snd, m.w⟩
  map_id _ := FiberProductPoint.Hom.ext (π.map_id _) rfl
  map_comp _ _ := FiberProductPoint.Hom.ext (π.map_comp _ _) rfl
  w := CategoryTheory.Functor.ext (fun y => π.w_obj y.fst) fun _ _ m => Functor.congr_hom π.w m.fst

variable {S : CommAlgCat.{u} k} {T₁ T₂ B : ClassicalPrestack k}
  {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- The product over an affine scheme of two families of points whose images are the given one, as a
family of pairs. -/
structure FamilyProduct (g : (fiberProduct τ₁ b).obj) (z : (fiberProduct τ₂ b).obj) where
  /-- The two families over the product. -/
  point : (fiberProduct (fiberProductSnd τ₁ b) (fiberProductSnd τ₂ b)).obj
  /-- The first family. -/
  left : g ⟶ point.fst
  /-- The second family. -/
  right : z ⟶ point.snd
  isPushout : IsPushout (fromBase (fiberProductSnd τ₁ b) g) (fromBase (fiberProductSnd τ₂ b) z)
    ((fiberProduct τ₁ b).p.map left) ((fiberProduct τ₂ b).p.map right ≫ eqToHom point.base_eq)

namespace FamilyProduct

variable {g : (fiberProduct τ₁ b).obj} {z : (fiberProduct τ₂ b).obj} (c : FamilyProduct g z)

/-- The family of pairs. -/
abbrev pair : (fiberProduct τ₁ τ₂).obj :=
  (pairsOver τ₁ τ₂ b).obj c.point

/-- The map of algebras to those of the pairs. -/
abbrev fromLeft : T₁.p.obj g.fst ⟶ (fiberProduct τ₁ τ₂).p.obj c.pair :=
  (fiberProduct τ₁ b).p.map c.left

/-- The map of algebras from the second family. -/
abbrev fromRight : T₂.p.obj z.fst ⟶ (fiberProduct τ₁ τ₂).p.obj c.pair :=
  (fiberProduct τ₂ b).p.map c.right ≫ eqToHom c.point.base_eq

end FamilyProduct

end SatakeTheory.MainEquivalence

end
