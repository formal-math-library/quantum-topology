import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Prestacks with added automorphisms

A functor `N` of groups on the points of a prestack in groupoids gives another prestack with the
same points, where the group `N b` acts on the point `b` and the functor on its morphisms. It is the
quotient of the first one by the trivial action of `N`.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.withAutomorphisms`: the prestack.
* `DerivedGeometry.ClassicalPrestack.toWithAutomorphisms`: the morphism from the first one.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- A point of a prestack, with the automorphisms that a functor of groups adds. -/
structure AddedPoint (N : X.obj ⥤ GrpCat.{u}) where
  /-- The point. -/
  point : X.obj

variable {N : X.obj ⥤ GrpCat.{u}}

/-- A morphism of points, followed by an added automorphism. -/
@[ext]
structure AddedPoint.Hom (a b : AddedPoint N) where
  /-- The morphism of points. -/
  point : a.point ⟶ b.point
  /-- The added automorphism. -/
  elem : N.obj b.point

instance : Category.{u} (AddedPoint N) where
  Hom := AddedPoint.Hom
  id a := ⟨𝟙 _, 1⟩
  comp f g := ⟨f.point ≫ g.point, g.elem * N.map g.point f.elem⟩
  id_comp f := AddedPoint.Hom.ext (Category.id_comp _) (by simp)
  comp_id f := AddedPoint.Hom.ext (Category.comp_id _) (by simp)
  assoc f g h := AddedPoint.Hom.ext (Category.assoc _ _ _) (by simp [mul_assoc])

variable (N)

/-- The point under a point with added automorphisms. -/
def AddedPoint.forget : AddedPoint N ⥤ X.obj where
  obj a := a.point
  map f := f.point

/-- **The prestack with the automorphisms that a functor of groups adds.** -/
def withAutomorphisms : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (AddedPoint.forget N ⋙ X.p)
  exists_lift a S f := by
    obtain ⟨b, φ, hφ⟩ := X.exists_lift a.point (f : X.p.obj a.point ⟶ S)
    exact ⟨⟨b⟩, ⟨φ, 1⟩, IsHomLift.of_fac' (AddedPoint.forget N ⋙ X.p) f _ rfl
      (@IsHomLift.codomain_eq _ _ _ _ X.p _ _ _ _ _ φ hφ)
      (@IsHomLift.fac' _ _ _ _ X.p _ _ _ _ _ φ hφ)⟩
  isStronglyCocartesian {a b} φ := isStronglyCocartesian_of_unique (AddedPoint.forget N ⋙ X.p) φ
    fun {c} g φ' h => by
      obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := X.existsUnique_factor φ.point φ'.point g h.symm
      refine ⟨⟨χ, φ'.elem * (N.map χ φ.elem)⁻¹⟩, ⟨hχ, AddedPoint.Hom.ext hc ?_⟩,
        fun χ' ⟨h₁, h₂⟩ => ?_⟩
      · exact inv_mul_cancel_right _ _
      · obtain rfl := hu χ'.point ⟨h₁, congrArg AddedPoint.Hom.point h₂⟩
        exact AddedPoint.Hom.ext rfl
          (eq_mul_inv_of_mul_eq (congrArg AddedPoint.Hom.elem h₂ :) )

/-- The morphism to the prestack with added automorphisms. -/
def toWithAutomorphisms : X.toBasedCategory ⥤ᵇ (withAutomorphisms N).toBasedCategory where
  obj a := ⟨a⟩
  map f := ⟨f, 1⟩
  map_id _ := rfl
  map_comp f g := AddedPoint.Hom.ext rfl (by
    change 1 = 1 * N.map g 1
    simp)
  w := rfl

end DerivedGeometry.ClassicalPrestack

end
