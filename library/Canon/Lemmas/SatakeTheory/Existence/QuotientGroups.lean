import Canon.DerivedGeometry.QuotientPrestack

/-!
# Maps of quotients over a map of groups

An action of a functor of groups gives one of every functor of groups with a map to it.  A map of
functors that is equivariant over a map of groups gives one of the quotients.

## Main definitions

* `DerivedGeometry.ActedFunctor.comap`: the action through a map.
* `DerivedGeometry.ClassicalPrestack.quotientMapOver`: the map of the quotients.
-/

universe v w u

open CategoryTheory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {G G' : CommAlgCat.{u} k ⥤ GrpCat.{u}} (φ : G' ⟶ G)

namespace ActedFunctor

/-- The action through a map of groups. -/
def comap (A : ActedFunctor G) : ActedFunctor G' where
  space := A.space
  act R := (A.act R).comp (φ.app R).hom
  natural f g x := (A.natural f _ x).trans
    (congrArg (fun h => A.act _ h (A.space.map f x)) (NatTrans.naturality_apply φ f g).symm)

/-- Functors to the points of a quotient are equal when their points and elements are. -/
theorem QuotientPoint.functor_ext {A : ActedFunctor G} {C : Type w} [Category.{v} C]
    {F F' : C ⥤ QuotientPoint A} (hF : ∀ c, F.obj c = F'.obj c)
    (hb : ∀ {c d} (f : c ⟶ d), (F.map f).base ≍ (F'.map f).base)
    (he : ∀ {c d} (f : c ⟶ d), (F.map f).elem ≍ (F'.map f).elem) : F = F' := by
  refine CategoryTheory.Functor.hext hF fun c d f => ?_
  have key : ∀ {a a' b b' : QuotientPoint A} (_ : a = a') (_ : b = b') (g : Hom a b)
      (g' : Hom a' b'), g.base ≍ g'.base → g.elem ≍ g'.elem → g ≍ g' := by
    rintro a _ b _ rfl rfl g g' h h'
    exact heq_of_eq (Hom.ext (eq_of_heq h) (eq_of_heq h'))
  exact key (hF c) (hF d) _ _ (hb f) (he f)

end ActedFunctor

/-- The map of the quotients of a map that is equivariant over a map of groups. -/
def ClassicalPrestack.quotientMapOver {A' : ActedFunctor G'} {A : ActedFunctor G}
    (t : A'.space ⟶ A.space)
    (ht : ∀ R g x, t.app R (A'.act R g x) = A.act R (φ.app R g) (t.app R x)) :
    (ClassicalPrestack.quotient A').toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient A).toBasedCategory where
  toFunctor :=
    { obj := fun a : ActedFunctor.QuotientPoint A' =>
        (⟨a.base, t.app _ a.point⟩ : ActedFunctor.QuotientPoint A)
      map := fun {a b} (f : ActedFunctor.QuotientPoint.Hom a b) =>
        (⟨f.base, φ.app _ f.elem, by
          rw [← NatTrans.naturality_apply t, ← ht, f.act_map]⟩ :
          ActedFunctor.QuotientPoint.Hom (A := A) _ _)
      map_id := fun _ => ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (φ.app _).hom)
      map_comp := fun _ (g : ActedFunctor.QuotientPoint.Hom _ _) =>
        ActedFunctor.QuotientPoint.Hom.ext rfl ((map_mul (φ.app _).hom _ _).trans
          (congrArg _ (NatTrans.naturality_apply φ g.base _))) }
  w := rfl

end DerivedGeometry

end
