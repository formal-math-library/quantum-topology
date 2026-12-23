import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveCrystals

/-!
# Additivity of the half-twisted sheaves of crystals on loops

The functors from crystals on loops to half-twisted crystals, and to half-twisted sheaves over one
label, are additive.

## Main results

* `SatakeTheory.additive_rootedCrystals`: half-twisted crystals.
* `SatakeTheory.additive_loopSheaf`: half-twisted sheaves over one label.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet InfinityCat
open CategoryTheory.Functor (additive_of_iso additive_of_comp_faithful)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke (localFibre colourIdentity)

namespace SatakeTheory

attribute [local instance] additiveCrystals additive_crystalPullback

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **Half-twisted crystals of crystals on loops** are additive. -/
theorem additive_rootedCrystals {I : Type} [Nonempty I] (c : I → ChainNode ρ) :
    (rootedCrystals hH 𝒜 F hρ hL c).Additive where
  map_add {M N f g} := by
    have := isEquivalence_hoPullback_spinorRoots hH 𝒜 F hρ hL
    let G := rootedCrystals hH 𝒜 F hρ hL c
    have h : (crystalPullback (spinorRoots hH 𝒜 F hρ hL)).map (G.map (f + g)) =
        (crystalPullback (spinorRoots hH 𝒜 F hρ hL)).map (G.map f + G.map g) :=
      (additive_of_iso (rootedCrystalsIso hH 𝒜 F hρ hL c).symm).map_add.trans
        ((crystalPullback (spinorRoots hH 𝒜 F hρ hL)).map_add (f := G.map f) (g := G.map g)).symm
    let M' : (negatedAtInputs hL ρ).FullSubcategory :=
      ⟨_, negatedAtInputs_rootedCrystals hH 𝒜 F hρ hL c M⟩
    let N' : (negatedAtInputs hL ρ).FullSubcategory :=
      ⟨_, negatedAtInputs_rootedCrystals hH 𝒜 F hρ hL c N⟩
    exact congrArg (fun f : M' ⟶ N' => f.hom)
      (((negatedAtInputs hL ρ).ι ⋙ hoPullback (spinorRoots hH 𝒜 F hρ hL)).map_injective
        (a₁ := (ObjectProperty.homMk _ : M' ⟶ N')) (a₂ := ObjectProperty.homMk _) h)

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hY : ∀ s, s = r)
  (hr : (Y.colour r).isHecke = true) [Subsingleton (Y.colour r).Label]

/-- **Half-twisted sheaves over one label of crystals on loops** are additive. -/
theorem additive_loopSheaf : (loopSheaf hH 𝒜 F hL hY hr).Additive := by
  let hS := isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) Y
  let hQ := Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y r)).deRham
  let C := StableHomotopy.map hS hQ (LocalHecke.colourCrystal hL hH Y r)
  have : C.IsEquivalence :=
    StableHomotopy.isEquivalence_map (LocalHecke.isEquivalence_colourCrystal hL hH hY)
  have : C.Additive := (StableHomotopy.isExactFunctor_map (hC := hS) (hD := hQ)
    (LocalHecke.preservesSmallColimits_colourCrystal hL hH Y r)).additive
  let R : Crystals (loopPrestack k H (Fin 2)) ⥤ StableHomotopy hQ :=
    rootedCrystals hH 𝒜 F (hasOneLabel_colourIdentity hr) hL (endNodes hr)
  have : R.Additive := additive_rootedCrystals hH 𝒜 F _ hL _
  obtain ⟨e⟩ := nonempty_loopSheaf_colourCrystal_iso hH 𝒜 F hL hY hr
  have : (loopSheaf hH 𝒜 F hL hY hr ⋙ C).Additive := additive_of_iso (F := R) e.symm
  exact additive_of_comp_faithful _ C

end SatakeTheory

end
