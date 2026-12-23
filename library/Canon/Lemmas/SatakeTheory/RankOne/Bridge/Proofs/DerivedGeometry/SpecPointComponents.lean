import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointSlice
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.Filtered.ConeTransfer
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# The components of the points of an affine prestack

A point of `Spec A` over `B` is an arrow `A → B`, so it gives a map `π₀ A → π₀ B`, natural along
edges of points.  The classical points over `S` thus give maps `π₀ A → S`, and two classical
points are joined over a map of algebras exactly when their maps are compatible.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack.Spec

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map on components of the discrete algebras of a map of algebras. -/
abbrev discretePiZero {z z' : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (f : SSet.Edge z z') :=
  nerve.homEquiv ((f.map (animatedAlgebras.ofAlgebraFunctor k)).map (animatedAlgebras.piZero k))

/-- The components of a discrete algebra are the algebra, naturally. -/
theorem exists_discretePiZero_iso (k : Type u) [CommRing k] :
    ∃ ν : ∀ z : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌, nerveEquiv
        ((animatedAlgebras.piZero k).app _ ((animatedAlgebras.ofAlgebraFunctor k).app _ z)) ≅
          nerveEquiv z,
      ∀ {z z' : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge z z'),
        discretePiZero f ≫ (ν z').hom = (ν z).hom ≫ nerve.homEquiv f := by
  obtain ⟨Φ, ⟨η⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have hobj : ∀ w : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌, nerveEquiv
      ((animatedAlgebras.piZero k).app _ ((animatedAlgebras.ofAlgebraFunctor k).app _ w)) =
        Φ.obj (nerveEquiv w) := fun w => by
    change nerveEquiv ((animatedAlgebras.ofAlgebraFunctor k ≫
      animatedAlgebras.piZero k).app _ w) = _
    rw [hΦ]
    rfl
  refine ⟨fun z => eqToIso (hobj z) ≪≫ η.app _, fun {z z'} f => ?_⟩
  have key : discretePiZero f =
      eqToHom (hobj z) ≫ Φ.map (nerve.homEquiv f) ≫ eqToHom (hobj z').symm :=
    Eq.trans (congrArg nerve.homEquiv (SSet.Edge.ext rfl))
      (homEquiv_map_eq_nerveMap hΦ f (hobj z) (hobj z'))
  refine (congrArg (· ≫ _) key).trans ?_
  simp only [Iso.trans_hom, eqToIso.hom, Iso.app_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom (hobj z) ≫ ·) (η.hom.naturality _)

end SatakeTheory.RankOne.DerivedGeometry.Prestack.Spec

end
