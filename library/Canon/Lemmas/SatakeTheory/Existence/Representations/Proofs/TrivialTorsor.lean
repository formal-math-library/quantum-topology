import Canon.Lemmas.Comodule.TrivialInvariant
import Canon.Lemmas.LanglandsTheory.LocalSystem.PointValue
import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZero
import Canon.Lemmas.SatakeTheory.Unique.Proofs.ClassifyingSheaves
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# Sheaves of representations at the trivial torsor

The trivial subgroup of a group acts trivially on every representation.  So the map from the point
to the classifying stack that it induces is the trivial torsor, and the pullback of the sheaf of a
representation along it only depends on the vector space.

## Main definitions and results

* `SatakeTheory.restrict_counit_degreeZero`: restriction to the trivial subgroup.
* `SatakeTheory.ForgetsAction`: pullback to the point that only depends on the vector space.
* `SatakeTheory.exists_forgetsAction`: the trivial torsor.
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  InfinityCat LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {A : Type u} [CommRing A]

/-- A representation and the trivial one on its vector space have the same restriction to the
trivial subgroup. -/
theorem restrict_counit_degreeZero [Bialgebra k A] (V : FDComod.{u, u} k A) :
    (degreeZero V).restrict (Bialgebra.counitBialgHom k A) =
      (degreeZero (FDComod.trivialRep A V.carrier)).restrict (Bialgebra.counitBialgHom k A) := by
  have h : ComoduleComplex.restrictComod (Bialgebra.counitBialgHom k A) V.toComod =
      ComoduleComplex.restrictComod (Bialgebra.counitBialgHom k A)
        (FDComod.trivialRep A V.carrier).toComod := by
    have e := V.counit.trans (FDComod.trivialRep A V.carrier).counit.symm
    unfold ComoduleComplex.restrictComod
    congr 1
  have h₀ {M N : Comod.{u, u, u} k k} (h : M = N) : (0 : M ⟶ M) ≍ (0 : N ⟶ N) := by rw [h]
  unfold ComoduleComplex.restrict
  congr 1
  exacts [proof_irrel_heq _ _, h₀ h, proof_irrel_heq _ _]

variable [CharZero k] [HopfAlgebra k A] {W : Prestack k} (η : classifyingPoints k A ⟶ W.obj)

/-- The pullback of the sheaf of a representation to a point of the classifying stack only depends
on the vector space. -/
def ForgetsAction (π : Prestack.point k ⟶ W) : Prop :=
  ∀ (V : FDComod.{u, u} k A) (c c' : SheafClasses W), IsRepresentationClass η (degreeZero V) c →
    IsRepresentationClass η (degreeZero (FDComod.trivialRep A V.carrier)) c' →
    pullbackClass π c = pullbackClass π c'

/-- **Pullback to the trivial torsor** only depends on the vector space. -/
theorem exists_forgetsAction : ∃ π : Prestack.point k ⟶ W, IsTrivialTorsorPoint k A η π ∧
    ForgetsAction η π := by
  have := animatedAlgebras.quasicategory k
  let η' : classifyingPoints k k ⟶ (Prestack.point k).obj :=
    Over.homMk (classifyingPoints k k).hom (Category.comp_id _)
  have hη' : IsClassifyingStack k k η' :=
    ⟨(Prestack.point k).property, Prestack.point.isDerivedStack k,
      fun W hW _ => isLocalAlong_classifyingPoints_trivial hW⟩
  obtain ⟨f₀, hf⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (isLocalAlong_classifyingPoints_trivial W.property) W.property
    (classifyingPointsMap (Bialgebra.counitBialgHom k A) ≫ η)
  let f : Prestack.point k ⟶ W := ObjectProperty.homMk f₀
  have : SSet.InnerFibration W.proj := W.property.innerFibration
  have : SSet.Quasicategory W.points := SSet.quasicategory_of_innerFibration W.proj
  refine ⟨f, ?_, fun V c c' h h' => ?_⟩
  · obtain ⟨-, J, J₀, J₁, -, -⟩ := CatTransfer.areNaturallyEquivalentOver_symm
      (SSet.leftFibrations.isCoCartesianFibration W.property) hf
    let c : SSet.Edge (η.left.app _ (trivialTorsor k A))
        (f₀.left.app _ ((classifyingPoints k k).hom.app _ (trivialTorsor k k))) :=
      (MapEdge.component J J₀ J₁ (trivialTorsor k k)).ofEq rfl rfl
    obtain ⟨a⟩ := ((congrArg IsStronglyInitial (congrArg
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))).mpr
        (isStronglyInitial_ofAlgebraFunctor_ground k) :
      IsStronglyInitial ((classifyingPoints k k).hom.app _ (trivialTorsor k k))).nonempty_edge
        (groundAnimated k)
    obtain ⟨c', -⟩ := InfinityCat.exists_compStruct c (a.map f.hom.left)
    exact ⟨c'⟩
  · have hc := h.pullbackClass (f := f) hf
    rw [restrict_counit_degreeZero] at hc
    exact hc.unique hη' (h'.pullbackClass (f := f) hf)

end SatakeTheory

end
