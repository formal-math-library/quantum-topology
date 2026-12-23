import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.GroundValue
import Canon.Lemmas.DerivedGeometry.Postnikov.BaseLocality
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.SpecPostnikovLocal
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineStack.Proofs.PointSelfIntersectionDiscrete
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AffinePerfect
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Proofs.PointPerfect
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.DerivedPointModel.PointSplitting

/-!
# The model in positive degrees

The affine line has an affine prestack with an initial point over `k[t]` and a section at zero,
whose self-intersection is a perfect Postnikov local stack, contractible over discrete algebras.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13; Ben-Zvi,
Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 3.1.

## Main results

* `LanglandsSpectral.exists_deformationModel`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat
open MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory.RankOne.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

/-- The self-intersection of a point of an affine prestack is a perfect Artin stack. -/
theorem isPerfectArtinStack_pointSelfIntersection_spec {k : Type u} [Field k] [CharZero k]
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (Prestack.Spec A).obj) :
    Prestack.IsPerfectArtinStack
      (Prestack.pointSelfIntersection (Prestack.Spec A).property o) := by
  have := quasicategory_dgAlgebra k
  let o' : Prestack.point k ⟶ Prestack.Spec A := ObjectProperty.homMk o
  exact Prestack.fibreProduct.isPerfectArtinStack (isCoCartesianFamily_moduleFamilyProj k) o' o'
    (Prestack.isPerfectArtinStack_pointPrestack k) (Prestack.isPerfectArtinStack_pointPrestack k)
    (Prestack.isPerfectArtinStack_spec _)

/-- **The model of the positive deformations**: the self-intersection of a point of the affine
line, with the initial point that corepresents it. -/
theorem exists_deformationModel (k : Type u) [Field k] [CharZero k] :
    ∃ (V : Over (animatedAlgebras k : SSet.{u + 1})) (hV : SSet.leftFibrations V.hom)
      (x : V.left _⦋0⦌) (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V),
      IsStronglyInitial x ∧
      V.hom.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))) ∧
      Prestack.IsPerfectArtinStack (Prestack.pointSelfIntersection hV o) ∧
      IsPostnikovLocal (Prestack.pointSelfIntersection hV o).obj ∧
      ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
        HigherCat.IsWeakEquivalence
          (toUnit (algebraFibre (Prestack.pointSelfIntersection hV o).obj B)) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  let A := animatedAlgebras.ofAlgebra (k := k) (Polynomial k)
  have hA : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))) = A :=
    DiscreteValues.discreteSimplex_mk₀ _
  -- the section at zero
  let f : CommAlgCat.of k (Polynomial k) ⟶ CommAlgCat.of k k :=
    CommAlgCat.ofHom (Polynomial.aeval (0 : k))
  let d := (SSet.Edge.mk (X := (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))
    (x₀ := ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k)))
    (x₁ := ComposableArrows.mk₀ (CommAlgCat.of k k)) (ComposableArrows.mk₁ f)
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)).map
      (animatedAlgebras.ofAlgebraFunctor k)
  obtain ⟨h, hh, -⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (Prestack.Spec A).property (𝟙 (animatedAlgebras k : SSet.{u + 1}))
    (isStronglyInitial_ofAlgebraFunctor_self hT)
    (Prestack.Spec.edgePoint (A := A)
      (B := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)))
      (SSet.Edge.mk d.edge (d.src_eq.trans hA) d.tgt_eq))
    (SSet.yonedaEquiv_const _)
  let o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (Prestack.Spec A).obj :=
    Over.homMk h hh
  have hid : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.rlp_of_isIso _ (𝟙 _)
  refine ⟨(Prestack.Spec A).obj, (Prestack.Spec A).property, Prestack.Spec.identityPoint A, o,
    InfinityCat.HomInitial.isStronglyInitial_identity A,
    (Prestack.Spec.proj_identityPoint A).trans hA.symm, ?_,
    (isPostnikovLocal_spec hT A).pointSelfIntersection (Prestack.Spec A).property o,
    fun B hB => isWeakEquivalence_toUnit_algebraFibre_pathFibreProduct_self hT
      (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm hid o hB⟩
  exact isPerfectArtinStack_pointSelfIntersection_spec A o

end SatakeTheory.RankOne.LanglandsSpectral

end
