import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.ComponentEquivalence
import Canon.Lemmas.SatakeTheory.Unique.Proofs.FullyFaithfulLifts

/-!
# Diagrams in the component of the trivial torsor are diagrams of trivial torsors

Let a family of objects over the trivial torsors of a group be fully faithful.  A diagram of objects
over ordinary algebras that all lie in the component of the trivial torsor comes from a functor to
the trivial torsors, unique up to isomorphisms over the algebras.

## Main results

* `SatakeTheory.exists_torsorFunctor`: the functor.
* `SatakeTheory.exists_torsorFunctor_hom`: its uniqueness.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry
open LanglandsSpectral.LineBundleMaps (componentSet)

namespace SatakeTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S : Over (animatedAlgebras k : SSet.{u + 1})} {η : classifyingPoints k H ⟶ S}
  {I : Type (u + 1)} [Category.{u} I]

/-- **Diagrams in the component of the trivial torsor come from functors to the trivial
torsors.** -/
theorem exists_torsorFunctor (hS : leftFibrations S.hom)
    (hη : InfinityCat.IsFullyFaithful η.left)
    {D : I ⥤ CommAlgCat.{u} k} {f : nerve I ⟶ S.left}
    (hf : f ≫ S.hom = nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k)
    (hx : ∀ x, f.app (op ⦋0⦌) x ∈ componentSet S (torsorVertex H η)) :
    ∃ c : I ⥤ TrivialTorsors k H,
      c ⋙ (ClassicalPrestack.classifying (affineGroupFunctor k H)).p = D ∧
        AreNaturallyEquivalentOver S.hom (nerveMap c ≫ η.left) f := by
  have := animatedAlgebras.quasicategory k
  let P := ClassicalPrestack.classifying (affineGroupFunctor k H)
  have hG : InfinityCat.IsFullyFaithful (animatedAlgebras.ofAlgebraFunctor k) :=
    isFullyFaithful_ofAlgebraFunctor k
  obtain ⟨c, hc, h⟩ := exists_lift_of_isFullyFaithful (κ := η.left)
    P.leftFibrations_pointsProjection hS hG (Over.w η) hη hf fun x => by
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
      obtain ⟨e⟩ := hx (nerveEquiv.symm a)
      let o : TrivialTorsors k H := Translation.torsor (D.obj a)
      let m : (Translation.torsor (CommAlgCat.of k k) : TrivialTorsors k H) ⟶ o :=
        ⟨CommAlgCat.ofHom (Algebra.ofId k _), 1, rfl⟩
      let e' : Edge (torsorVertex H η) (η.left.app _ (nerveEquiv.symm o)) :=
        ((nerve.edgeMk m).map η.left).ofEq
          (congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)) rfl
      have hw : ∀ z, S.hom.app (op ⦋0⦌) (η.left.app _ z) =
          (animatedAlgebras.ofAlgebraFunctor k).app _ (P.pointsProjection.app _ z) := fun z =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) z
      have hfa : S.hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) (nerveEquiv.symm a)) =
          (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
            ((nerveMap D).app (op ⦋0⦌) (nerveEquiv.symm a)) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) _
      have hp : P.pointsProjection.app (op ⦋0⦌) (nerveEquiv.symm o) =
          (nerveMap D).app (op ⦋0⦌) (nerveEquiv.symm a) := ComposableArrows.ext₀ rfl
      have hbase : S.hom.app (op ⦋0⦌) (η.left.app _ (nerveEquiv.symm o)) =
          S.hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) (nerveEquiv.symm a)) :=
        (hw _).trans ((congrArg _ hp).trans hfa.symm)
      let π : Edge (S.hom.app (op ⦋0⦌) (η.left.app _ (nerveEquiv.symm o)))
          (S.hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) (nerveEquiv.symm a))) := (Edge.id _).ofEq rfl hbase
      have hi : IsStronglyInitial (S.hom.app (op ⦋0⦌) (torsorVertex H η)) :=
        (congrArg IsStronglyInitial ((hw _).trans (congrArg
          ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))).mpr
            (isStronglyInitial_ofAlgebraFunctor_ground k)
      obtain ⟨s⟩ := hi.nonempty_compStruct (e'.map S.hom) π (e.map S.hom)
      obtain ⟨d, hd⟩ := hS.exists_edge_over_compStruct e' e s rfl rfl
      refine ⟨nerveEquiv.symm o, (Edge.id _).ofEq rfl hp, d, hd.trans ?_⟩
      exact ((congrArg (fun z => (Edge.id z).edge) (hw _)).trans (congrArg Edge.edge
        (Edge.map_id (P.pointsProjection.app (op ⦋0⦌) (nerveEquiv.symm o))
          (animatedAlgebras.ofAlgebraFunctor k)).symm))
  let c' : I ⥤ TrivialTorsors k H := functorOfNerveMap c
  have hc' : nerveMap c' = c := nerveMap_functorOfNerveMap c
  exact ⟨c', NerveCone.nerveMap_injective ((congrArg (· ≫ P.pointsProjection) hc').trans hc),
    hc'.symm ▸ h⟩

/-- **The functor is unique** up to isomorphisms over the algebras. -/
theorem exists_torsorFunctor_hom (hS : leftFibrations S.hom)
    (hη : InfinityCat.IsFullyFaithful η.left)
    {c c' : I ⥤ TrivialTorsors k H}
    (hc : c ⋙ (ClassicalPrestack.classifying (affineGroupFunctor k H)).p =
      c' ⋙ (ClassicalPrestack.classifying (affineGroupFunctor k H)).p)
    (h : AreNaturallyEquivalentOver S.hom (nerveMap c ≫ η.left) (nerveMap c' ≫ η.left)) :
    ∃ α : c ⟶ c', ∀ a, (α.app a).base = eqToHom (Functor.congr_obj hc a) := by
  have := animatedAlgebras.quasicategory k
  let P := ClassicalPrestack.classifying (affineGroupFunctor k H)
  have hG : InfinityCat.IsFullyFaithful (animatedAlgebras.ofAlgebraFunctor k) :=
    isFullyFaithful_ofAlgebraFunctor k
  obtain ⟨U, U₀, U₁, hU, -⟩ := (areNaturallyEquivalentOver_of_isFullyFaithful (κ := η.left)
    P.leftFibrations_pointsProjection hS hG (Over.w η) hη (congrArg nerveMap hc :) h
    ).exists_invertibleTransformation
  let α : c ⟶ c' := homotopyTransformation U U₀ U₁
  have hα : Functor.whiskerRight α P.p = eqToHom hc := by
    refine nerveHomotopy_injective ?_
    refine ((nerveHomotopy_comp_nerveMap_eq_whiskerRight α P.p).symm.trans ?_).trans
      (nerveHomotopy_eqToHom hc).symm
    exact (congrArg (· ≫ nerveMap P.p) (eq_nerveHomotopy U U₀ U₁)).symm.trans hU
  refine ⟨α, fun a => ?_⟩
  exact (congrArg (fun t => t.app a) hα).trans (eqToHom_app hc a)

end SatakeTheory

end
