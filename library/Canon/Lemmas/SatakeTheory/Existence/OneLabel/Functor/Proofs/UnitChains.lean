import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.IdleCuts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.TrivialRoots
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitCrystal
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TransportedUnits

/-!
# The sheaf of the unit is the unit on chains

The half-twisted crystal of the unit on the chains with one step vanishes off those whose bundles
agree and is the structure sheaf at the trivial chains.

## Main results

* `SatakeTheory.IsUnitCrystal.isChainUnit`: the crystal.
* `SatakeTheory.IsUnitCrystal.isChainUnit_loopSheaf`: the sheaf over one label.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet InfinityCat
open LanglandsStatement.FactorisationOperation (colour heckeInputs)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke
open DerivedGeometry.Prestack (pullbackClass_sheafClass sheafClass_eq_iff sheafClass_structureSheaf)

namespace SatakeTheory

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {ρ : FactorisationOperation.{u + 1}}

variable (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {σ : MatrixRealisation k H}
  {N : Crystals (loopPrestack k H (Fin 2))} (hN : IsUnitCrystal σ 0 1 N)

include hN

/-- **The half-twisted crystal of the unit** on chains with one step is the unit. -/
theorem IsUnitCrystal.isChainUnit (hρ : HasOneLabel ρ) (hρ' : (heckeInputs ρ).Subsingleton)
    [Nonempty (RootSet ρ)] : IsChainUnit hL hH
      ((rootedCrystals hH 𝒜 F hρ hL (endNodes hρ.isHecke)).obj N).as.as := by
  have := subsingleton_rootSet hρ'
  refine ⟨fun y hy => hN.zeroOver_rootedCrystals hH 𝒜 F hρ hL (endNodes hρ.isHecke) y
    fun b g hb hbS => hy b g hb (agreeing_endNodes_subset hρ' hρ.isHecke hbS), ?_⟩
  have h := hN.nonempty_pullback_iso hH 𝒜 F hρ hL (endNodes hρ.isHecke) (K := trivialFibre hL hH ρ)
    (fun z p _ => ((trivialIdle hL ρ hH).obj z).property p trivial) (trivialIdleRoots hH hL ρ)
  exact (pullbackClass_sheafClass _ _).trans ((sheafClass_eq_iff.2 h).trans
    (sheafClass_structureSheaf _))

/-- **The half-twisted sheaf of the unit** over one label is the unit. -/
theorem IsUnitCrystal.isChainUnit_loopSheaf
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))] {Y : FactorisationOperad.{u + 1}}
    {r : Fin Y.index.card} (hY : ∀ s, s = r) (hr : (Y.colour r).isHecke = true)
    [Subsingleton (Y.colour r).Label] : IsChainUnit hL hH
      ((colourCrystal hL hH Y r).app _ ((loopSheaf hH 𝒜 F hL hY hr).obj N).as.as) := by
  have : Nonempty (RootSet (colourIdentity Y r)) := ⟨inputRun (x := r) ⟨hr, rfl⟩⟩
  obtain ⟨e⟩ := nonempty_loopSheaf_colourCrystal_iso hH 𝒜 F hL hY hr
  exact (hN.isChainUnit 𝒜 F (hasOneLabel_colourIdentity hr) fun a _ b _ =>
    (hY a).trans (hY b).symm).of_iso (e.app N).symm

end SatakeTheory

end
