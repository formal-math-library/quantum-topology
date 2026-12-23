import Canon.DerivedGeometry.QuotientPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack

/-!
# The atlas of a quotient by a functor of groups

Let a functor of groups `G` act on a functor `A`.  The points of `A` map to those of the quotient
prestack, and they are the points of the quotient with an element of the group as a frame: a frame
`g` of `x` gives the point `g⁻¹x`.

## Main definitions and results

* `SatakeTheory.actedAtlas A`: the map from the points of `A` to the quotient.
* `SatakeTheory.smallFrames A`: the frames of the points of the quotient.
* `SatakeTheory.framedAtlas A`: the points of `A` with the trivial frame, an equivalence by
  `SatakeTheory.isEquivalence_framedAtlas`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (A : ActedFunctor G)

/-- The map from the points of a functor with an action to the quotient. -/
def actedAtlas :
    (ofFunctor A.space).toBasedCategory ⥤ᵇ (quotient A).toBasedCategory where
  obj z := (⟨z.1, z.2⟩ : ActedFunctor.QuotientPoint A)
  map {z w} f := (⟨f.1, 1, by rw [map_one]; exact f.2⟩ : ActedFunctor.QuotientPoint.Hom _ _)
  map_id z := rfl
  map_comp {_ _ c} f g := ActedFunctor.QuotientPoint.Hom.ext rfl (by
    change (1 : G.obj c.1) = 1 * G.map g.1 1
    rw [map_one, one_mul])
  w := rfl

/-- The frames of the points of a quotient: elements of the group. -/
def smallFrames : (quotient A).obj ⥤ Type u where
  obj a := G.obj (ActedFunctor.QuotientPoint.base a)
  map {a b} f := ↾fun h => ActedFunctor.QuotientPoint.Hom.elem f *
    G.map (ActedFunctor.QuotientPoint.Hom.base f) h
  map_id a := by
    ext h
    change (1 : G.obj (ActedFunctor.QuotientPoint.base a)) * G.map (𝟙 _) h = h
    rw [Functor.map_id_apply, one_mul]
  map_comp {a b c} f g := by
    ext h
    change (ActedFunctor.QuotientPoint.Hom.elem g * G.map (ActedFunctor.QuotientPoint.Hom.base g)
        (ActedFunctor.QuotientPoint.Hom.elem f)) *
          G.map (ActedFunctor.QuotientPoint.Hom.base f ≫ ActedFunctor.QuotientPoint.Hom.base g) h =
      ActedFunctor.QuotientPoint.Hom.elem g * G.map (ActedFunctor.QuotientPoint.Hom.base g)
        (ActedFunctor.QuotientPoint.Hom.elem f * G.map (ActedFunctor.QuotientPoint.Hom.base f) h)
    rw [Functor.map_comp_apply, map_mul, mul_assoc]

/-- A frame gives an isomorphism with a point of the atlas. -/
def frameIso (a : ActedFunctor.QuotientPoint A) (g : G.obj a.base) :
    (⟨a.base, A.act _ g⁻¹ a.point⟩ : ActedFunctor.QuotientPoint A) ≅ a where
  hom := ⟨𝟙 _, g, by
    rw [Functor.map_id_apply]
    change (A.act a.base g * A.act a.base g⁻¹) a.point = a.point
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl⟩
  inv := ⟨𝟙 _, g⁻¹, by rw [Functor.map_id_apply]⟩
  hom_inv_id := ActedFunctor.QuotientPoint.Hom.ext (Category.comp_id _) (by
    change g⁻¹ * G.map (𝟙 _) g = 1
    rw [Functor.map_id_apply, inv_mul_cancel])
  inv_hom_id := ActedFunctor.QuotientPoint.Hom.ext (Category.comp_id _) (by
    change g * G.map (𝟙 _) g⁻¹ = 1
    rw [Functor.map_id_apply, mul_inv_cancel])

/-- The trivial frames of the points of the atlas. -/
def framedAtlas : (ofFunctor A.space).toBasedCategory ⥤ᵇ
    (elementsPrestack (quotient A) (smallFrames A)).toBasedCategory where
  obj z := ⟨(actedAtlas A).obj z, (1 : G.obj z.1)⟩
  map {z w} f := ⟨(actedAtlas A).map f, (by
    change (1 : G.obj w.1) * G.map f.1 (1 : G.obj z.1) = 1
    rw [map_one, one_mul])⟩
  map_id z := CategoryOfElements.ext _ _ _ ((actedAtlas A).map_id z)
  map_comp f g := CategoryOfElements.ext _ _ _ ((actedAtlas A).map_comp f g)
  w := rfl

/-- A map of points of the atlas is one of the quotient that keeps the trivial frame. -/
theorem exists_map_actedAtlas {z w : (ofFunctor A.space).obj}
    (f : (⟨z.1, z.2⟩ : ActedFunctor.QuotientPoint A) ⟶ ⟨w.1, w.2⟩)
    (h : f.elem * G.map f.base 1 = 1) : ∃ φ : z ⟶ w, (actedAtlas A).map φ = f := by
  obtain ⟨φ, γ, hγ⟩ := f
  rw [map_one, mul_one] at h
  obtain rfl : γ = 1 := h
  rw [map_one] at hγ
  exact ⟨⟨φ, hγ⟩, rfl⟩

/-- Points with a frame are those of the atlas. -/
theorem isEquivalence_framedAtlas : (framedAtlas A).toFunctor.IsEquivalence where
  faithful := ⟨fun h => CategoryOfElements.ext _ _ _
    (congrArg (fun e => ActedFunctor.QuotientPoint.Hom.base (A := A) e.1) h)⟩
  full := ⟨fun f => (exists_map_actedAtlas A f.1 f.2).imp fun _ h => CategoryOfElements.ext _ _ _ h⟩
  essSurj := ⟨fun ⟨a, g⟩ => ⟨⟨_, _⟩, ⟨CategoryOfElements.isoMk _ _ (frameIso A a g)
    ((congrArg (_ * ·) (map_one (G.map (𝟙 _)).hom)).trans (mul_one _))⟩⟩⟩

end SatakeTheory

end
