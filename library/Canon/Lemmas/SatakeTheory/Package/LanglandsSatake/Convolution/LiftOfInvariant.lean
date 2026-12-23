import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftEssentialImage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftFullFaithful
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalLifts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.LocalProjectionImage

/-!
# Invariant modules on the locus of loop graphs are lifts

A holonomic module on the graphs that vanishes off the locus of loop graphs and is invariant
under the jets on the right is, round each bounded point, the lift of a module of level `N`; the
lift being fully faithful over small opens, it is the lift of a module of level `N`.

## Main results

* `LanglandsSatake.exists_graphLift_iso_of_invariant`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  smooth_graphAmbient

/-- Modules isomorphic over an open are so over a smaller one. -/
theorem nonempty_restrictDModules_iso_of_range_le {k : Type u} [Field k]
    {V V' Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) (j' : V' ⟶ Y) [IsOpenImmersion j.left]
    [IsOpenImmersion j'.left] (h : j'.left.opensRange ≤ j.left.opensRange)
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (e : (restrictDModules j).obj A ≅ (restrictDModules j).obj B) :
    Nonempty ((restrictDModules j').obj A ≅ (restrictDModules j').obj B) := by
  obtain ⟨a, ha⟩ := exists_bijective_map_extendFromOpen j e
  let a' := a ≫ (extendFromOpenMap (differentialOperatorSheaf Y) h).app B
  have := isIso_restrictDModules_map_extendFromOpenUnit j' B
  have : IsIso ((restrictDModules j').map a') :=
    isIso_restrictDModules_map_of_bijective j' a' fun O hO =>
      (bijective_extendFromOpenMap_app h (inf_le_right.trans hO)).comp (ha O (hO.trans h))
  exact ⟨asIso ((restrictDModules j').map a') ≪≫ (asIso ((restrictDModules j').map
    ((extendFromOpenUnit j'.left.opensRange (differentialOperatorSheaf Y)).app B))).symm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ}

include hG P in
/-- **Invariant modules on the locus are lifts.** -/
theorem exists_graphLift_iso_of_invariant
    {A : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ M (M + N)))}
    (hA : IsHolonomicDModule A) (hA0 : IsZeroOn A (graphLocus ρ M (M + N)).compl)
    (hinv : IsInvariantAlong (rightJetAction ρ M (M + N)) prod.fst A) :
    ∃ T, IsHolonomicDModule T ∧ IsZeroOn T ⟨(closure (ρ.loopClosedPoint (M + N) ''
        {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩ ∧
      Nonempty ((graphLift ρ M (M + N)).obj T ≅ A) := by
  choose U₁ hgU₁ hbij using fun g : {g : AlgebraicGeometry.LoopGroup k H k // ρ.IsBounded N g} =>
    bijective_graphLift_map_comp_unit hG P ρ (M := M) g.2
  choose U₂ hgU₂ _ hlift using fun g : {g : AlgebraicGeometry.LoopGroup k H k // ρ.IsBounded N g} =>
    exists_liftEssentialImage hG P ρ (M := M) g.2
  refine exists_graphLift_iso_of_local hG P ρ hA0 (fun g => U₁ g ⊓ U₂ g)
    (fun g => ⟨hgU₁ g, hgU₂ g⟩)
    (fun g V _ hV B C hB hBW hC hCW => hbij g V (hV.trans inf_le_left) ⟨hB, hBW⟩ ⟨hC, hCW⟩)
    fun g => ?_
  obtain ⟨T, hT, hTW, ⟨e⟩⟩ := hlift g A hA hA0 hinv
  let q := (graphLattice ρ M (M + N)).left
  let j := (openInclusion (graphVariety ρ M (M + N)) (q ⁻¹ᵁ U₂ g)).hom
  let j' := (openInclusion (graphVariety ρ M (M + N)) (q ⁻¹ᵁ (U₁ g ⊓ U₂ g))).hom
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (q ⁻¹ᵁ U₂ g).ι)
  have : IsOpenImmersion j'.left :=
    inferInstanceAs (IsOpenImmersion (q ⁻¹ᵁ (U₁ g ⊓ U₂ g)).ι)
  have h : j'.left.opensRange ≤ j.left.opensRange :=
    (Scheme.Opens.opensRange_ι _).le.trans
      ((q.preimage_mono inf_le_right).trans (Scheme.Opens.opensRange_ι _).ge)
  exact ⟨T, hT, hTW, nonempty_restrictDModules_iso_of_range_le j j' h e.symm⟩

end SatakePackage.LanglandsSatake

end
