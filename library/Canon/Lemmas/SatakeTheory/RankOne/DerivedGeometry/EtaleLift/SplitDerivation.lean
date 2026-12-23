import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Cotangent.StrictDerivation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.SplitPairPoints

/-!
# Derivations of dg algebras as derivations of animated algebras

Let `φ : R ⟶ B` be a map of commutative dg algebras and `q : E ⟶ B` a map with a section `i` whose
kernel squares to zero.  A section `ψ` of `q` that agrees with `i` on `R` gives a derivation of the
animated algebras of `R ⟶ B` into the pair of the extension.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

theorem cyclePointsMap_id (R : CommDGAlgCat.{u} k) : cyclePointsMap (𝟙 R) = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun l => ?_)))
  apply ConcreteCategory.hom_ext
  intro (g : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l)
  refine AlgHom.ext fun p => ?_
  show ((cycleAlgebraMap (𝟙 R)).app l).hom (g p) = g p
  have h : (tensorFormsHom (𝟙 R)).app l = 𝟙 _ := CommDGAlgCat.tensorMap_id
  show (CommDGAlgCat.degreeZeroCycles.map ((tensorFormsHom (𝟙 R)).app l)).hom (g p) = g p
  rw [h, CategoryTheory.Functor.map_id]
  rfl

theorem cyclePointsMap_comp {R S T : CommDGAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    cyclePointsMap (f ≫ g) = cyclePointsMap f ≫ cyclePointsMap g := by
  refine NatTrans.ext (funext fun a => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun l => ?_)))
  apply ConcreteCategory.hom_ext
  intro (x : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l)
  refine AlgHom.ext fun p => ?_
  have h : (tensorFormsHom (f ≫ g)).app l = (tensorFormsHom f).app l ≫ (tensorFormsHom g).app l :=
    by
    show CommDGAlgCat.tensorMap (f ≫ g) (𝟙 _) =
      CommDGAlgCat.tensorMap f (𝟙 _) ≫ CommDGAlgCat.tensorMap g (𝟙 _)
    rw [← CommDGAlgCat.tensorMap_comp, Category.comp_id]
  show (CommDGAlgCat.degreeZeroCycles.map ((tensorFormsHom (f ≫ g)).app l)).hom (x p) =
    (CommDGAlgCat.degreeZeroCycles.map ((tensorFormsHom g).app l)).hom
      ((CommDGAlgCat.degreeZeroCycles.map ((tensorFormsHom f).app l)).hom (x p))
  rw [h, CategoryTheory.Functor.map_comp]
  rfl

end SatakeTheory.RankOne.DerivedGeometry

end
