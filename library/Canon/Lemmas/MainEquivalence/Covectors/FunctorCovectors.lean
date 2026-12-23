import Canon.Lemmas.MainEquivalence.Covectors.Basic

/-!
# Covectors of functors of points

A map of functors on algebras pulls covectors back: the value on a tangent vector is the value on
its image.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.FunctorCovector`: the covectors at a point of a functor.
* `DerivedGeometry.ClassicalPrestack.Covector.comap`: their pullbacks.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {F F' F'' : CommAlgCat.{u} k ⥤ Type u} (f : F ⟶ F')
  (f' : F' ⟶ F'') {K : CommAlgCat.{u} k} {x : F.obj K} {y : F'.obj K} {z : F''.obj K}

instance [IsDomain K] : IsDomain ((ofFunctor F).p.obj (⟨K, x⟩ : F.Elements)) :=
  inferInstanceAs (IsDomain K)

/-- The image of a map to a point. -/
def mapTo {w : F.Elements} (h : f.app K x = y) (g : w ⟶ (⟨K, x⟩ : F.Elements)) :
    (CategoryOfElements.map f).obj w ⟶ (⟨K, y⟩ : F'.Elements) :=
  CategoryOfElements.homMk _ _ g.val (((CategoryOfElements.map f).map g).2.trans h)

variable (x) in
/-- The covectors at a point of a functor. -/
abbrev FunctorCovector : Type (u + 1) :=
  Covector (X := ofFunctor F) (⟨K, x⟩ : F.Elements)

namespace Covector

/-- The pullback of a covector along a map of functors. -/
def comap (h : f.app K x = y) (ξ : FunctorCovector y) : FunctorCovector x where
  toFun _ g := ξ.toFun (mapTo f h g)
  map_comp _ _ m g D := ξ.map_comp ((CategoryOfElements.map f).map m) (mapTo f h g) D

variable {f f'}

/-- Pullback around a square. -/
theorem comap_square {G : CommAlgCat.{u} k ⥤ Type u} {g : F ⟶ G} {g' : G ⟶ F''}
    (w : f ≫ f' = g ≫ g') {t : G.obj K} (hf : f.app K x = y) (hf' : f'.app K y = z)
    (hg : g.app K x = t) (hg' : g'.app K t = z) (ξ : FunctorCovector z) :
    (ξ.comap f' hf').comap f hf = (ξ.comap g' hg').comap g hg := by
  have h {a b : F ⟶ F''} (w : a = b) (ha : a.app K x = z) (hb : b.app K x = z) :
      ξ.comap a ha = ξ.comap b hb := by
    subst w
    rfl
  exact h w ((congrArg (f'.app K) hf).trans hf') ((congrArg (g'.app K) hg).trans hg')

end Covector

end DerivedGeometry.ClassicalPrestack
