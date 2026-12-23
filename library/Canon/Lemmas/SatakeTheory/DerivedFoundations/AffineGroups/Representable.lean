import Canon.DerivedGeometry.QuotientPrestack
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The functor of points of the spectrum of a Hopf algebra

The functor of points of `Spec H` is the one Mathlib attaches to the group object `Spec H` of affine
schemes, and every functor to groups that is representable as a functor to sets is of this kind.

## Main definitions and results

* `SatakeTheory.DerivedFoundations.affineGroupFunctorIso`: comparison with Mathlib's functor.
* `SatakeTheory.DerivedFoundations.exists_iso_affineGroupFunctor`: representable group functors.
-/

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj WithConv

noncomputable section

namespace SatakeTheory.DerivedFoundations

open DerivedGeometry

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The points of an affine group scheme over an algebra are the maps to it from the spectrum of
the algebra. -/
def pointsMulEquiv (R : CommAlgCat.{u} k) :
    (affineGroupFunctor k H).obj R ≃* (op R ⟶ op (CommAlgCat.of k H)) where
  toFun g := (CommAlgCat.ofHom g.val.ofConv).op
  invFun f := HopfAlgebra.Points.ofAlgHom k H f.unop.hom
  left_inv g := Units.ext rfl
  right_inv f := rfl
  map_mul' f g := by
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))
    exact AlgHom.convMul_apply f.val g.val a

/-- **The functor of points of `Spec H`** is that of the group object `Spec H` of affine
schemes. -/
def affineGroupFunctorIso :
    affineGroupFunctor k H ≅ opOp (CommAlgCat.{u} k) ⋙ yonedaGrpObj (op (CommAlgCat.of k H)) :=
  NatIso.ofComponents (fun R => (pointsMulEquiv k H R).toGrpIso) fun f => by
    ext g
    rfl

variable {k} in
/-- **Every functor to groups that is representable as a functor to sets is the functor of points
of an affine group scheme.** -/
theorem exists_iso_affineGroupFunctor (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (A : (CommAlgCat.{u} k)ᵒᵖ) (α : (G ⋙ forget GrpCat).CorepresentableBy A.unop) :
    ∃ _ : HopfAlgebra k A.unop, Nonempty (affineGroupFunctor k A.unop ≅ G) := by
  let F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ GrpCat.{u} := unopUnop _ ⋙ G
  let β : (F ⋙ forget _).RepresentableBy A :=
    { homEquiv := fun {X} => (opEquiv X A).trans α.homEquiv
      homEquiv_comp := fun f g => α.homEquiv_comp f.unop g.unop }
  let := GrpObj.ofRepresentableBy A F β
  refine ⟨inferInstance, ⟨?_⟩⟩
  exact affineGroupFunctorIso k A.unop ≪≫
    Functor.isoWhiskerLeft (opOp _) (yonedaGrpObjIsoOfRepresentableBy A F β)

end SatakeTheory.DerivedFoundations
