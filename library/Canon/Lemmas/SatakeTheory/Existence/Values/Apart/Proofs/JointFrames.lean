import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.FirstFrames
import Canon.Lemmas.SatakeTheory.Factorisation.ChainPieces

/-!
# Frames of the parts of a chain

Over an operation without order the disc of a chain is cut into those of the parts with one step.
So the frames of the chain are the families of frames of these parts.

## Main results

* `SatakeTheory.bijective_pushFirstFrame`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint

namespace SatakeTheory

open Factorisation (IsInputPart IsPieces isPieces_chainDiscs)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Chains

variable {A : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hA : IsParallel A.operation)
  {B : heckeInputs A.operation → ChainPoint.{u, u + 1} X (hopfGroup k H)} (π : ∀ a, A ⟶ B a)
  (hπ : ∀ a, IsInputPart (ChainPoint.Hom.operation (π a)) a.1)
  [∀ a, IsIso (ChainPoint.Hom.map (π a))]

include hA hπ in
/-- The discs of the parts are pieces of the disc. -/
theorem isPieces_pushDiscHom : IsPieces fun a => functionsTestHom X
    (pushDiscHom (π a) (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)) := by
  have h := isPieces_chainDiscs hA.not_precedes π hπ ((startNode hA.isHecke).around Set.univ)
  refine (congrArg IsPieces (funext fun a => ?_)).mp h
  exact functionsTestHom_comp _ _ _ (Category.id_comp _)

/-- **The frames of a chain are the families of frames of its parts.** -/
theorem bijective_pushFirstFrame : Function.Bijective fun (s : FirstFrame A hA.isHecke) a =>
    pushFirstFrame (π a) hA (hπ a).isHecke s :=
  bijective_pullSection_of_pieces (isPieces_pushDiscHom hA π hπ) _

end Chains

end SatakeTheory

end
