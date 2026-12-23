import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDiscs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepOperations
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.StepRatios

/-!
# The ratio of a determinant line on the Hecke stack

The ratio of a determinant line at the two bundles of a modification is the relative determinant on
the disc.  So its value at the modified bundle is the product of that at the first with the relative
determinant.

## Main definitions

* `SatakeTheory.HeckeTransport.IsRatioIso`: an isomorphism is this one on chains over an operation.
* `SatakeTheory.HeckeTransport.toHeckeColour`: the identity of a colour as a part of its Hecke map.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsTheory.Hecke DerivedGeometry
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open LanglandsStatement.FactorisationOperation (Label labelMap)
open LanglandsStatement.HeckeActionOperad
open scoped TensorProduct

namespace SatakeTheory.HeckeTransport

set_option backward.isDefEq.lazyProjDelta false

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) {n : ℕ}

/-- The isomorphisms with a line at the modified bundle of the product of the line at the first
bundle with the relative determinant. -/
abbrev HeckeLineIso (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ) :=
  StackLine.Iso ((L.pullback (heckeSource X (hopfGroup k H) (ULift.{u} (Fin (n + 1))))).tensor
      ((localHeckeLine hH X (Fin (n + 1))).pullback heckeRestriction))
    (L.pullback (heckeModified X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))))

/-- On chains over an operation by which one colour acts, an isomorphism multiplies with the ratio
on the disc around given labels. -/
def IsRatioIso (φ : HeckeLineIso hH L n) {ρ : ModuleOperation.{u + 1}}
    {l : ULift.{u} (Fin (n + 1)) → Fin ρ.tgt.size} (h : IsStep l) {τ : ColourOperation.{u + 1}}
    (o : CrossMap ρ τ) (j₀ : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj τ)) : Prop :=
  ∀ (a : (curveFibre X (hopfGroup k H) ρ).obj) (B : ColourChain.{u, u + 1} X (hopfGroup k H))
    (_ : B.operation = τ) (f : CrossChain a.1 B) (_ : IsIso f.map) (_ : HEq f.operation o)
    (D : RootSet B.chain.operation)
    (j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)) (_ : HEq j j₀)
    (hj : Set.range (fun i => B.label (j i)) = D.labels)
    (hu : IsUnder f.operation D j (cutAt a (GlobalCut.start ρ)) (cutAt a (finish ρ))
      (nodeAt a (HeckeKernel.offNode l)) fun i => labelAt a (l i))
    (v : cutValue a.1 L (cutAt a (GlobalCut.start ρ)) →ₗ[a.1.algebra]
      cutValue a.1 L (cutAt a (finish ρ)))
    (t : (heckeRestriction.obj ((stepFunctor X H h).obj a)).relativeDet),
    IsStepRatio (cutAt_le_nodeAt a (start_le_offNode l)) (cutAt_le_nodeAt a h.finish_le_offNode)
        (nodeAt_punctured_subset a subset_rfl) hH χ f hj (Subtype.ext hu.before)
        (Subtype.ext hu.after) v t →
      ∀ x : L.module ((heckeSource X (hopfGroup k H) _).obj ((stepFunctor X H h).obj a)),
        φ.app ((stepFunctor X H h).obj a) (x ⊗ₜ t) = v x

/-- The identity of the colour is a part of its Hecke map. -/
def toHeckeColour (n : ℕ) :
    CrossMap (mapOperation.{u + 1} (heckeMap n)) (labelsColour.{u} n 0) where
  pre := 𝟙 _
  post := heckeMap n
  fac := (Category.id_comp _).trans (Category.id_comp _)
  map_root := by
    change positionsMap (heckeMap.{u + 1} n) (Fin.castAdd _ (0 : Fin 1)) = _
    exact (Fin.addCases_left _).trans (if_pos rfl)

end SatakeTheory.HeckeTransport

end
