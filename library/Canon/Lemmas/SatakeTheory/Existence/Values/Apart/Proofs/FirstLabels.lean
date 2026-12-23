import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.KeptLabels
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.FirstChains

/-!
# Labels of chains with a frame

Parts of chains with a frame have the labelled points of the chains.

## Main definitions and results

* `SatakeTheory.LocalHecke.firstLabels`: the labelled points of chains with a frame.
* `SatakeTheory.LocalHecke.keepsLabel_firstTransport`: parts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (labelMap Label)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ) (hσ : IsParallel σ) (f : ρ ⟶ σ)

/-- The labelled points of chains with a frame. -/
@[reducible] def firstLabels : PointLabels X (firstChains hL hρ) (Label ρ) :=
  (labelledPoints hL ρ).elements (firstFrames hL hρ)

/-- Transport of chains keeps labels. -/
theorem keepsLabel_localTransport (i : Label σ) : KeepsLabel (labelledPoints hL ρ)
    (labelledPoints hL σ) (labelMap f i) i (localTransport hL f) := fun b => by
  have hm := isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) f b
  have h := labelPoint_of_isMapOver hL (a := b) (b := (localTransport hL f).obj b) hm i
  obtain ⟨_, _, hab, e⟩ := hm
  have e' : (RootedChainPoint.Hom.chain (transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) f b)).map = eqToHom hab := congrArg Prod.snd e
  exact (heq_of_eq ((congrArg (testHom · ≫ _) e').symm.trans h)).symm.trans
    (testHom_eqToHom_comp_heq hab _)

/-- Parts of chains with a frame keep labels. -/
theorem keepsLabel_firstTransport (i : Label σ) : KeepsLabel (firstLabels hL hρ)
    (firstLabels hL hσ) (labelMap f i) i (firstTransport hL hρ hσ f) :=
  (keepsLabel_localTransport hL f i).elements (firstFramesMap hL hρ hσ f)

end SatakeTheory.LocalHecke

end
