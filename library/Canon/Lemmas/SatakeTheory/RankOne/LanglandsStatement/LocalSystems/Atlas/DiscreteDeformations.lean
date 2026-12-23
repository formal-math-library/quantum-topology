import Canon.Lemmas.InfinityCat.NerveLiftComponents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.FibreSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.FieldsAssembly

/-!
# Deformations of bundles with connection as components of relative fibres

Let `f` send bundles with connection to the stack of local systems, a weak equivalence on the
fibres over ordinary algebras, let `φ : R₁ ⟶ R₀` be a map of algebras and `A₀` a bundle with
connection over `R₀`.  The components of the relative fibre of the stack over `φ` at the point of
`A₀` are the deformations of `A₀` along `φ`, the bundles with connection over `R₁` with a morphism
to `A₀` over `φ`, up to isomorphisms over the identity of `R₁` commuting with these morphisms.

## Main results

* `LanglandsStatement.leftFibrations_propertyAlgebras`: bundles with connection are cofibred in
  groupoids over algebras.
* `LanglandsStatement.isWeakEquivalence_fibrePushforward_of_familyAt`: the fibrewise hypothesis.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat
open InfinityCat.mapOver ClassicalLanglands

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- **Bundles with connection are cofibred in groupoids over algebras.** -/
theorem leftFibrations_propertyAlgebras (hP : ∀ A, P A) :
    SSet.leftFibrations (nerveMap (propertyAlgebras P)) := by
  refine leftFibrations_nerveMap_of_existsUnique _ (fun a S g => ?_) fun {a b} φ c g w h => ?_
  · let g' : a.obj.toBunPoint.algebra ⟶ S := g
    obtain ⟨C, m, hm⟩ := a.obj.exists_lift g'
    exact ⟨⟨C, hP C⟩, ObjectProperty.homMk m, IsHomLift.of_fac' _ _ _ rfl
      (IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) g' m)
      (IsHomLift.fac' (LocalSystemPoint.toAlgebra X _) g' m :)⟩
  · obtain ⟨χ, ⟨hχ, hc⟩, huniq⟩ := LocalSystemPoint.existsUnique_factor φ.hom g.hom w h
    exact ⟨ObjectProperty.homMk χ, ⟨hχ, ObjectProperty.hom_ext _ hc⟩, fun χ' h' =>
      ObjectProperty.hom_ext _ (huniq χ'.hom ⟨h'.1, congrArg (·.hom) h'.2⟩)⟩

variable {BG : Prestack k}
  (f : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj)

/-- **A map classifying the bundles over each algebra is a weak equivalence on fibres.** -/
theorem isWeakEquivalence_fibrePushforward_of_familyAt
    (hfR : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (familyAt (propertyAlgebras P) R
      Functor.Fiber.fiberInclusion Functor.Fiber.fiberInclusion_comp_eq_const f))
    (c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibrePushforward (P := Over.mk (nerveMap (propertyAlgebras P)))
      f.left (Over.w f) (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c = _)) := by
  obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective c
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (nerveFiberToPullback (propertyAlgebras P) R)) ?_
  have h₁ : nerveFiberToPullback (propertyAlgebras P) R ≫ pullback.fst _ _ =
      nerveMap Functor.Fiber.fiberInclusion := pullback.lift_fst _ _ _
  refine (congrArg HigherCat.IsWeakEquivalence
    (show _ = familyAt (propertyAlgebras P) R Functor.Fiber.fiberInclusion
      Functor.Fiber.fiberInclusion_comp_eq_const f from ?_)).mpr (hfR R)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc]
  erw [pullback.lift_fst, ← Category.assoc, h₁, pullback.lift_fst]
  rfl

end SatakeTheory.RankOne.LanglandsStatement
