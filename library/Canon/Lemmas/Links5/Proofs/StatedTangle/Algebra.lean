/-
The two stated skein algebras of a surface are isomorphic.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links5.Proofs.StatedTangle.Stack
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Other.Proofs.Skein.Stated.Algebra

/-!
# The stated skein algebras of framed curves and of bands

The classes of stated tangles given by bands and by framed curves correspond, with their products.
So the two stated skein algebras are isomorphic as soon as their relations correspond.

## Main definitions

* `Links5.tangleModuleEquiv o R`: the free modules on the two kinds of classes are the same.
* `Links5.statedSkeinEquiv`: the stated skein algebras are isomorphic.
-/

noncomputable section

open Set Skein
open scoped Manifold ContDiff

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F)
  (R : Type*) [CommRing R]

/-- The free module on the classes of stated tangles of bands is the one on the classes of stated
tangles of framed curves. -/
def tangleModuleEquiv : (StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R) ≃ₗ[R]
    Canon.Skein.TangleModule F R :=
  (MonoidAlgebra.coeffLinearEquiv R).symm.trans
    (MonoidAlgebra.domCongr R R (tangleClassEquiv o)).toLinearEquiv

theorem tangleModuleEquiv_single {α : Canon.Skein.StatedTangle F}
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (h : Thickens α T) :
    tangleModuleEquiv o R (Finsupp.single (Quot.mk _ T) 1) = Canon.Skein.freeClass R α :=
  (MonoidAlgebra.domCongr_single (R := R) (tangleClassEquiv o) (Quot.mk _ T) (1 : R)).trans
    (congrArg (MonoidAlgebra.single · 1) (tangleClassEquiv_mk o h))

variable {o R} {r : Rˣ}

/-- The two stated skein algebras have the same relations, at the parameter `r`. -/
def HasSameRelations (o : Manifold.Orientation (𝓡∂ 2) F) (r : Rˣ) : Prop :=
  (statedSkeinSubmodule o R r).map (tangleModuleEquiv o R).toLinearMap =
    Submodule.span R (Canon.Skein.kauffmanRelators o.toOther (r ^ 2) ∪
      Canon.Skein.boundaryRelators o.toOther r)

/-- The class of a combination of tangles of bands in the algebra of framed curves. -/
def toCurveSkein (o : Manifold.Orientation (𝓡∂ 2) F) (r : Rˣ) :
    (StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R) →ₗ[R]
      Canon.Skein.StatedSkeinAlgebra o.toOther r :=
  (Ideal.Quotient.mkₐ R (Canon.Skein.relatorIdeal
    (Canon.Skein.isStackClosed_statedRelators o.toOther r))).toLinearMap ∘ₗ
      (tangleModuleEquiv o R).toLinearMap

theorem ker_toCurveSkein (h : HasSameRelations o r) :
    LinearMap.ker (toCurveSkein o r) = statedSkeinSubmodule o R r := by
  ext x
  rw [LinearMap.mem_ker]
  refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
  change tangleModuleEquiv o R x ∈ Submodule.span R _ ↔ _
  rw [← h]
  exact (tangleModuleEquiv o R).injective.mem_set_image

theorem surjective_toCurveSkein : Function.Surjective (toCurveSkein (R := R) o r) :=
  (Ideal.Quotient.mkₐ_surjective R _).comp (tangleModuleEquiv o R).surjective

/-- **The two stated skein algebras are isomorphic** when their relations are the same. -/
def statedSkeinEquiv (h : HasSameRelations o r) :
    Skein.StatedSkein o R r ≃ₐ[R] Canon.Skein.StatedSkeinAlgebra o.toOther r :=
  AlgEquiv.ofLinearEquiv
    ((Submodule.quotEquivOfEq _ _ (ker_toCurveSkein h).symm).trans
      ((toCurveSkein o r).quotKerEquivOfSurjective surjective_toCurveSkein))
    (by
      refine (congrArg (Ideal.Quotient.mk _) ?_).trans (map_one (Ideal.Quotient.mk _))
      exact map_one (MonoidAlgebra.domCongr R R (tangleClassEquiv o)))
    fun x y => by
      induction x using Submodule.Quotient.induction_on with | _ x =>
      induction y using Submodule.Quotient.induction_on with | _ y =>
      refine (congrArg (Ideal.Quotient.mk _) ?_).trans (map_mul (Ideal.Quotient.mk _) _ _)
      exact map_mul (MonoidAlgebra.domCongr R R (tangleClassEquiv o)) _ _

theorem statedSkeinEquiv_mk (h : HasSameRelations o r) {α : Canon.Skein.StatedTangle F}
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (hT : Thickens α T) :
    statedSkeinEquiv h (Skein.StatedSkein.mk o R r T) =
      Canon.Skein.StatedSkeinAlgebra.mk o.toOther r α :=
  congrArg (Ideal.Quotient.mk _) (tangleModuleEquiv_single o R hT)

end Links5
