import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The functor of points of an affine group scheme

An affine group scheme over a commutative ring `k` is given by its coordinate ring, a commutative
Hopf algebra `O` over `k`; its points in a commutative `k`-algebra `R` are the algebra homomorphisms
`O → R`, a group under convolution.
-/

open CategoryTheory WithConv

namespace Canon

universe u

variable (k : Type u) [CommRing k] (O : Type u) [CommRing O] [HopfAlgebra k O]

/-- The points in a commutative algebra `R` of the affine group scheme with coordinate ring `O` form
a group, the inverse being composition with the antipode. Mathlib has this only when `R` is itself a
bialgebra. -/
@[reducible]
noncomputable def affinePointsGroup (R : Type u) [CommRing R] [Algebra k R] :
    Group (WithConv (O →ₐ[k] R)) where
  inv f := toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom k O))
  inv_mul_cancel f := by
    change toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom k O)) * f = 1
    apply WithConv.ofConv_injective
    have h := AlgHom.comp_convMul_distrib f.ofConv
      (toConv (HopfAlgebra.antipodeAlgHom k O)) (toConv (AlgHom.id k O))
    rw [AlgHom.antipode_id_cancel] at h
    simp only [AlgHom.comp_id, toConv_ofConv] at h
    rw [← h]
    exact AlgHom.ext fun c ↦ by simp

/-- The functor of points of the affine group scheme with coordinate ring `O`: a commutative
`k`-algebra goes to the group of algebra homomorphisms out of `O`, under convolution.

-/
noncomputable def affineGroupPoints : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := @GrpCat.of (WithConv (O →ₐ[k] R)) (affinePointsGroup k O R)
  map {R S} f := @GrpCat.ofHom _ _ (affinePointsGroup k O R) (affinePointsGroup k O S)
    { toFun := fun x ↦ toConv (f.hom.comp x.ofConv)
      map_one' := by ext c; simp
      map_mul' := fun x y ↦ congrArg toConv (AlgHom.comp_convMul_distrib f.hom x y) }

/-- The group functor `R ↦ G(R)^ι` of maps from a type `ι` into a group functor `G`. -/
def groupFunctorPi (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (ι : Type u) :
    CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (ι → G.obj R)
  map f := GrpCat.ofHom (MonoidHom.compLeft (G.map f).hom ι)

variable {k}

/-- A map of index types `ι → κ` pulls `G^κ` back to `G^ι`. -/
def groupFunctorPiMap (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {ι κ : Type u} (f : ι → κ) :
    groupFunctorPi k G κ ⟶ groupFunctorPi k G ι where
  app R := GrpCat.ofHom (MonoidHom.pi fun i ↦ Pi.evalMonoidHom (fun _ ↦ G.obj R) (f i))

end Canon
