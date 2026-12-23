import Canon.Lemmas.HigherCat.ConnectedLegsComponents
import Canon.Lemmas.InfinityCat.NerveLiftComponents
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.SplitPieces

/-!
# Lifting deformations along a restriction of diagrams, on diagrams of torsors

Over ordinary algebras the maps out of a finite diagram into a classifying stack are the diagrams
of torsors, compatibly with restriction up to homotopy.  So restriction is onto on the components
of relative fibres over a map of algebras at the point of a diagram as soon as every deformation of
the restricted diagram is, up to an isomorphism, the restriction of one of the diagram.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  InfinityCat.mappingFibration
open LanglandsStatement

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k]

section Fibres

variable {C : Type (u + 1)} [Category.{u} C] {r : C ⥤ CommAlgCat.{u} k}
  {W : Over (animatedAlgebras k : SSet.{u + 1})}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W}

/-- Being a weak equivalence on the categories over each algebra is being one on each fibre. -/
theorem isWeakEquivalence_fibrePushforward_of_fibreFamily
    (h : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (DeRhamLine.LinePoint.fibreFamily R r (Functor.Fiber.fiberInclusion (p := r) (S := R)) f
        (nerveMap_comp_eq_const r R _ Functor.Fiber.fiberInclusion_comp_eq_const)))
    (c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (mapOver.fibrePushforward (P := Over.mk (nerveMap r)) f.left
      (Over.w f) (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c = _)) := by
  obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective c
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (nerveFiberToPullback r R)) ?_
  have h₁ : nerveFiberToPullback r R ≫ pullback.fst _ _ =
      nerveMap Functor.Fiber.fiberInclusion := pullback.lift_fst _ _ _
  refine (congrArg HigherCat.IsWeakEquivalence (show _ = DeRhamLine.LinePoint.fibreFamily R r
    Functor.Fiber.fiberInclusion f
    (nerveMap_comp_eq_const r R _ Functor.Fiber.fiberInclusion_comp_eq_const) from ?_)).mpr (h R)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc]
  erw [pullback.lift_fst, ← Category.assoc, h₁, pullback.lift_fst]

end Fibres

end SatakeTheory.RankOne.LanglandsSpectral

end
