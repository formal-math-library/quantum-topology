import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.GlobalTransport.Horizontal

/-!
# Transport of maps out of tuples of D-modules

A map of tuples of complexes of modules out of the underlying tuple of a tuple of D-modules on a
smooth separated scheme transports to every infinitesimally close map of schemes. Transport
commutes with composition on both sides, horizontal maps on the source.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.transportHom`: the transport of a map of tuples.
* `transportHom_self`, `transportHom_transportHom`, `transportHom_comp`, `comp_transportHom`:
  its functoriality.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme (ComplexMultilinearMap KFlatTuple)

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- The underlying tuple of a tuple of D-modules, among tuples on all schemes over `k`. -/
@[reducible] def underlyingTuple (D : DModuleTuple P) :
    KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))) :=
  ⟨⟨D.base.obj, trivial⟩, D.arity, fun i => (underlyingKFlat D.base.obj).obj (D.complex i)⟩

/-- The underlying map of a map of tuples of D-modules. -/
@[reducible] def underlyingHom {D D' : DModuleTuple P} (F : D ⟶ D') :
    underlyingTuple D ⟶ underlyingTuple D' :=
  ⟨F.1.base, F.1.index, F.1.map⟩

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  {D D' : DModuleTuple P} {C C' : KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))}

/-- The transport of a map out of a tuple of D-modules along an infinitesimally close map. -/
def transportHom (Ψ : underlyingTuple D ⟶ C) (g : C.base.obj ⟶ D.base.obj)
    (hg : InfinitesimallyClose g.left Ψ.base.left) : underlyingTuple D ⟶ C where
  base := g
  index := Ψ.index
  map j := transportComplex
    (K := fun i : {i : Fin D.arity // Ψ.index i = some j} => (D.complex i.1).obj) hg (Ψ.map j)

/-- Transports of equal maps along equal maps of schemes are equal. -/
theorem transportHom_congr {Ψ Ψ' : underlyingTuple D ⟶ C} (eΨ : Ψ = Ψ')
    {g g' : C.base.obj ⟶ D.base.obj} (e : g = g') (hg : InfinitesimallyClose g.left Ψ.base.left) :
    transportHom Ψ g hg = transportHom Ψ' g' (e ▸ eΨ ▸ hg) := by
  subst e eΨ
  rfl

/-- The transport along the map of schemes of a map is the map. -/
theorem transportHom_self (Ψ : underlyingTuple D ⟶ C) {g : C.base.obj ⟶ D.base.obj}
    (e : g = Ψ.base) (hg : InfinitesimallyClose g.left Ψ.base.left) :
    transportHom Ψ g hg = Ψ := by
  subst e
  exact congrArg (KFlatTuple.Hom.mk Ψ.base Ψ.index) (funext fun j => transportComplex_refl
    (K := fun i : {i : Fin D.arity // Ψ.index i = some j} => (D.complex i.1).obj) hg (Ψ.map j))

/-- The transport of a transport is the transport. -/
theorem transportHom_transportHom (Ψ : underlyingTuple D ⟶ C) {g g' : C.base.obj ⟶ D.base.obj}
    (hg : InfinitesimallyClose g.left Ψ.base.left)
    (hg' : InfinitesimallyClose g'.left g.left) :
    transportHom (transportHom Ψ g hg) g' hg' = transportHom Ψ g' (hg'.trans hg) :=
  congrArg (KFlatTuple.Hom.mk g' Ψ.index) (funext fun j => transportComplex_transportComplex
    (K := fun i : {i : Fin D.arity // Ψ.index i = some j} => (D.complex i.1).obj) hg hg' (Ψ.map j))

/-- Transport commutes with composition on the right. -/
theorem transportHom_comp (Ψ : underlyingTuple D ⟶ C) {g : C.base.obj ⟶ D.base.obj}
    (hg : InfinitesimallyClose g.left Ψ.base.left) (Φ : C ⟶ C') :
    transportHom Ψ g hg ≫ Φ =
      transportHom (Ψ ≫ Φ) (Φ.base ≫ g) (hg.comp_left Φ.base.left) :=
  congrArg (KFlatTuple.Hom.mk (A := underlyingTuple D) (B := C') (Φ.base ≫ g)
    fun i : Fin D.arity => (Ψ.index i).bind Φ.index) (funext fun l =>
    comp_transportComplex
      (K := fun i : {i : Fin D.arity // (Ψ.index i).bind Φ.index = some l} => (D.complex i.1).obj)
      hg Φ.base (KFlatTuple.fiberEquiv Ψ.index Φ.index l) (fun _ _ _ h => h)
      (fun j => Ψ.map j.1) (Φ.map l))

/-- Transport commutes with composition with horizontal maps on the left. -/
theorem comp_transportHom [Algebra ℚ k] (F : D ⟶ D') (Ψ : underlyingTuple D' ⟶ C)
    {g : C.base.obj ⟶ D'.base.obj} (hg : InfinitesimallyClose g.left Ψ.base.left) :
    underlyingHom F ≫ transportHom Ψ g hg =
      transportHom (underlyingHom F ≫ Ψ) (g ≫ F.1.base) (hg.comp_right F.1.base.left) :=
  congrArg (KFlatTuple.Hom.mk (A := underlyingTuple D) (B := C) (g ≫ F.1.base)
    fun i : Fin D.arity => (F.1.index i).bind Ψ.index) (funext fun l =>
    comp_transportComplex_horizontal
      (K := fun i : {i : Fin D.arity // (F.1.index i).bind Ψ.index = some l} => (D.complex i.1).obj)
      (M := fun j : {j : Fin D'.arity // Ψ.index j = some l} => (D'.complex j.1).obj)
      hg (KFlatTuple.fiberEquiv F.1.index Ψ.index l) (fun _ _ _ h => h)
      (fun j => F.1.map j.1) (fun j => F.2 j.1) (Ψ.map l))

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals
