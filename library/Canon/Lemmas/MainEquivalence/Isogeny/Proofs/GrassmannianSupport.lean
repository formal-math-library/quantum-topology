import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FramedChains
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalVanishing
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.FramedGrassmannian
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianCrystals
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.LocalFrames

/-!
# Supports of crystals on chains, from the Grassmannian

The first bundle of a chain of modifications has a section after a smooth cover, so the points of
the Beilinson–Drinfeld Grassmannian cover the chains over the identity of a colour.  An isogeny acts
compatibly on both.  So a crystal on these chains vanishes off those that lift along the isogeny
as soon as its restriction to the Grassmannian does.

## Main results

* `MainEquivalence.coversLocus_grassmannianChains`: the Grassmannian covers the chains.
* `MainEquivalence.colourCrystal_mem_of_grassmannianRestriction`: supports.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra Simplicial SSet InfinityCat LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory SatakeTheory.LocalHecke
open LanglandsTheory.Kashiwara (zeroCrystals)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.OneLabel (HasFrame ZeroOver chainsOver cutAt holdsSmoothLocally_hasFrame lift_cutAt
  mem_zeroCrystals_iff)

noncomputable section

namespace MainEquivalence

section Cover

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : IsReductive k H) (n : ℕ)

include hH in
/-- **The Grassmannian covers the chains** over the identity of a colour. -/
theorem coversLocus_grassmannianChains : CoversLocus (grassmannianChains hL n) Set.univ where
  mem _ _ := trivial
  exists_smooth a _ _ p := by
    have hc : IsConnectedHecke (identity (heckeColour.{u} n)) := ⟨rfl, fun _ _ => trivial⟩
    let c := ChainPoint.startNode hc.isHecke
    obtain ⟨y, m, hy, hm⟩ := holdsSmoothLocally_inverseImage
      (W := chainsOver k H X (identity (heckeColour.{u} n)))
      (P := fun b => HasFrame b.1 (aroundAll (cutAt c b) ∅))
      (fun φ h => h.map φ.1 (lift_cutAt c φ).ge) (holdsSmoothLocally_hasFrame c)
      (forgetRoots (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) chainBase_exists_lift
          chainBase_existsUnique_factor _) a p
    obtain ⟨s⟩ := nonempty_startFrame hc hy
    exact ⟨(toGrassmannian hL hH n).obj ⟨y, s⟩, m, hm⟩

end Cover

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
    (automorphicPoints.toAlgebras k H₂ X))]

/-- **Crystals on chains vanish off the lifts** when their restrictions to the Grassmannian do. -/
theorem colourCrystal_mem_of_grassmannianRestriction (hH₂ : IsReductive k H₂) {n : ℕ}
    {v : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X)) (nerveEquiv.symm
        (FactorisationOperad.single (heckeColour.{u} n))) : SSet.{u + 1}) _⦋0⦌} (hM)
    (hv : grassmannianRestriction (n := n) v.1 hM ∈
      zeroCrystals _ (pointsOff (grassmannianMap hφ n hH₂))) :
    (colourCrystal hL₂ hH₂ (FactorisationOperad.single (heckeColour.{u} n))
        (alone (heckeColour.{u} n))).app _ v ∈
      zeroCrystals _ (pointsOff (localFibreMap hφ hL₁ hL₂ (identity (heckeColour.{u} n)))) := by
  obtain ⟨e⟩ := nonempty_grassmannianRestriction_iso hL₂ hH₂ v hM
  refine (mem_zeroCrystals_iff (M := hoObj _)).2 (.of_preimage
    (coversLocus_grassmannianChains hL₂ hH₂ n) (fun f h b hb => ⟨fun m => (h b hb).false (f ≫ m)⟩)
      fun y hy n => (forall_homologyVanishes_iff_of_hoObj_iso e y n).1
        ((mem_zeroCrystals_iff (M := hoObj _)).1 hv y ?_ n))
  exact mem_pointsOff_of_obj (T := grassmannianChains hL₁ _) (T' := grassmannianChains hL₂ _)
    (fun b => ⟨Iso.refl _⟩) hy

end MainEquivalence

end
