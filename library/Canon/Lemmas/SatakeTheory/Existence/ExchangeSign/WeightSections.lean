import Canon.ClassicalLanglands.Representation.Weight
import Canon.Lemmas.LanglandsTheory.ChainSections.TranslatedFrame
import Canon.Lemmas.LanglandsTheory.Tori.CocharacterPoint
import Canon.Lemmas.SatakeTheory.Chains.TwistedTrivial

/-!
# Adjoint sections of weight vectors under cocharacters

The value of a cocharacter `l` at a unit `u` acts on the vectors of weight `χ` of a representation
by `u` to the power `l(χ)`.  So translation of trivial bundles by it multiplies the adjoint section
of a weight vector by the inverse power of the unit.

## Main definitions

* `SatakeTheory.discFrame`: the basis of the sections of the trivial torsor on a disc.

## Main results

* `SatakeTheory.pullback_discFrame`: translation multiplies its vectors.
* `SatakeTheory.repr_pullback_discFrame`: coordinates under translation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  WithConv HopfAlgebra
open ClassicalLanglands hiding associatedBundle
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LanglandsStatement LanglandsTheory LanglandsTheory.DiscSections
open LanglandsStatement.DiscSections (globalHom)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]

/-- A point of the torus acts on a weight vector by the value of its weight. -/
theorem coefficientTwist_of_mem_weightSpace {A : Type u} [CommRing A] [Algebra k A]
    {φ : H →ₐc[k] AddMonoidAlgebra k Λ} (θ : AddMonoidAlgebra k Λ →ₐ[k] A) {V : FDComod.{u, u} k H}
    {χ : Λ} {v : V} (hv : v ∈ FDComod.weightSpace φ V χ) :
    coefficientTwist V (toConv (θ.comp (φ : H →ₐ[k] AddMonoidAlgebra k Λ))) (1 ⊗ₜ[k] v) =
      θ (AddMonoidAlgebra.single χ 1) ⊗ₜ[k] v := by
  have h := congrArg (θ.toLinearMap.lTensor V) (FDComod.mem_weightSpace.1 hv)
  rw [coefficientTwist_tmul, one_smul, LinearMap.lTensor_tmul, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp] at *
  exact congrArg (TensorProduct.comm k V A) h

/-- The inverse of a point acts on an eigenvector by the inverse of the eigenvalue. -/
theorem coefficientTwist_pointInverse {A : Type u} [CommRing A] [Algebra k A]
    {V : FDComod.{u, u} k H} {ψ : WithConv (H →ₐ[k] A)} {a b : A} (h : a * b = 1) {v : V}
    (hv : coefficientTwist V ψ (1 ⊗ₜ[k] v) = a ⊗ₜ[k] v) :
    coefficientTwist V (pointInverse ψ) (1 ⊗ₜ[k] v) = b ⊗ₜ[k] v := by
  have e : b ⊗ₜ[k] v = coefficientTwist V (pointInverse ψ) (b • a ⊗ₜ[k] v) := by
    rw [map_smul, ← hv, coefficientTwist_mul, pointInverse_mul, coefficientTwist_one,
      LinearMap.id_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e, TensorProduct.smul_tmul', smul_eq_mul, mul_comm, h]

/-- A point with values in an algebra, on its spectrum. -/
theorem algHomEquivSpec_eq_globalPointsEquiv {B : CommAlgCat.{u} k} (φ : H →ₐ[k] B) :
    algHomEquivSpec φ = globalPointsEquiv (testScheme B) (toConv ((toSpecSections B).comp φ)) := by
  refine Over.OverMorphism.ext (Eq.trans ?_ (globalPointsEquiv_left _).symm)
  refine Eq.trans ?_ (congrArg ((testScheme B).left.toSpecΓ ≫ ·) (Spec.map_comp
    (CommRingCat.ofHom φ.toRingHom) (Scheme.ΓSpecIso (CommRingCat.of B)).inv).symm)
  exact ((congrArg (· ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    (toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of B))).trans (Category.id_comp _)).symm.trans
      (Category.assoc _ _ _)

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} (l : Λ →+ ℤ)

variable {I : Type*} [Fintype I] (b : Module.Basis I k (adjointComodule k H))

/-- The basis of the adjoint sections of the trivial torsor on a disc from one of the Lie
algebra. -/
def discFrame (D : PuncturedDiscData X) : Module.Basis I (functionsFunctor.obj D)
    (LanglandsStatement.DiscSections D (trivialTorsor H D)) :=
  frameBasis (snd _ _) act_snd_trivialTorsor b

variable {b} {χ : I → Λ} (hb : ∀ i, b i ∈ FDComod.weightSpace T.torus (adjointComodule k H) (χ i))
  {D D' : PuncturedDiscData X} {f : D ⟶ D'} (u : (functionsFunctor.obj D' : Type u)ˣ)
  (e : SchemeTorsor.MapOver (functionsTestHom X f) (trivialTorsor H D') (trivialTorsor H D))
  (he : e.hom = (translateMap (functionsTestHom X f) (cocharacterPoint T l u)).hom)
include hb he

/-- **Translation by the value of a cocharacter at a unit** multiplies the sections of weight
vectors by powers of the unit. -/
theorem pullback_discFrame (i : I) :
    LanglandsStatement.DiscSections.pullback f e (discFrame b D i) =
      (u ^ (-l (χ i)) : (functionsFunctor.obj D' : Type u)ˣ).val • discFrame b D' i := by
  let B := functionsFunctor.obj D'
  rw [discFrame, discFrame, frameBasis_apply, frameBasis_apply]
  refine pullback_frameSection_translate _ _ e act_snd_trivialTorsor
    (toConv ((toSpecSections B).comp ((cocharacterValue l u).comp
      (T.torus : H →ₐ[k] AddMonoidAlgebra k Λ)))) ?_ (b i) _ ?_
  · rw [he, ← algHomEquivSpec_eq_globalPointsEquiv, ← cocharacterPoint_eq]
    exact CartesianMonoidalCategory.lift_snd _ _
  · refine coefficientTwist_pointInverse ?_ (coefficientTwist_of_mem_weightSpace
      ((toSpecSections B).comp (cocharacterValue l u)) (hb i))
    rw [AlgHom.comp_apply, cocharacterValue_single]
    refine (map_mul (globalHom D') (u ^ l (χ i) : (B : Type u)ˣ).val
      (u ^ (-l (χ i)) : (B : Type u)ˣ)).symm.trans ((congrArg (globalHom D') ?_).trans (map_one _))
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

/-- **Coordinates in a basis of weight vectors** under such a translation. -/
theorem repr_pullback_discFrame (s : LanglandsStatement.DiscSections D (trivialTorsor H D))
    (i : I) :
    (discFrame b D').repr (LanglandsStatement.DiscSections.pullback f e s) i =
      (functionsFunctor.map f).hom ((discFrame b D).repr s i) *
        (u ^ (-l (χ i)) : (functionsFunctor.obj D' : Type u)ˣ).val := by
  have hs : LanglandsStatement.DiscSections.pullback f e s = ∑ j,
      ((functionsFunctor.map f).hom ((discFrame b D).repr s j) *
        (u ^ (-l (χ j)) : (functionsFunctor.obj D' : Type u)ˣ).val) • discFrame b D' j := by
    conv_lhs => rw [← (discFrame b D).sum_repr s]
    refine (map_sum (LanglandsStatement.DiscSections.pullback f e) _ _).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smulₛₗ, pullback_discFrame l hb u e he, smul_smul]
    rfl
  rw [hs, Module.Basis.repr_sum_self]

end SatakeTheory
