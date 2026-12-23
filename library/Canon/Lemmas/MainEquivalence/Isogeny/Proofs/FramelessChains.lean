import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedOuterChains
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VanishingJoins
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.LocalFrames

/-!
# Chains without a frame off an isogeny

The first bundle of a chain of modifications has a section after a smooth cover.  So a class of
crystals on the chains over an operation vanishes at the points over fields that do not lift along
an isogeny as soon as it does so at those with a frame.  Over an operation of base kind there are no
bundles, and all chains lift.

## Main results

* `MainEquivalence.coversLocus_firstFrames`: chains have frames, smooth locally.
* `MainEquivalence.VanishesOff.vanishesAt_chains`: chains without a frame.
* `MainEquivalence.not_mem_pointsOff_of_isHecke_eq_false`: operations of base kind.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj)
open DerivedGeometry.Prestack hiding deRhamMap
open LanglandsStatement.FactorisationOperation (colour)
open SatakeTheory.OneLabel (HasFrame chainsOver cutAt holdsSmoothLocally_hasFrame lift_cutAt)

noncomputable section

namespace MainEquivalence

section Frames

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ)

/-- **Chains have frames**, smooth locally. -/
theorem coversLocus_firstFrames :
    CoversLocus (elementsProj (localFibre hL ρ) (firstFrames hL hρ)) Set.univ where
  mem _ _ := trivial
  exists_smooth a _ _ p := by
    let c := ChainPoint.startNode hρ.isHecke
    obtain ⟨y, m, hy, hm⟩ := holdsSmoothLocally_inverseImage (W := chainsOver k H X ρ)
      (P := fun b => HasFrame b.1 (aroundAll (cutAt c b) ∅))
      (fun φ h => h.map φ.1 (lift_cutAt c φ).ge) (holdsSmoothLocally_hasFrame c)
      (forgetRoots (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) chainBase_exists_lift
          chainBase_existsUnique_factor _) a p
    obtain ⟨y, rfl⟩ := y
    obtain ⟨s, hs⟩ := hy
    exact ⟨⟨⟨y, rfl⟩, ⟨s, hs⟩⟩, m, hm⟩

omit [IsAlgClosed k] in
/-- Classes vanish at chains with a frame exactly when they do at the chains. -/
theorem vanishesAt_firstClass_iff {hρ : IsParallel ρ}
    {s : SheafClasses (operationPrestack _ _ (leftFibrations_localPoints hL) ρ)}
    {a : (firstChains hL hρ).obj} : VanishesAt (firstClass hL hρ s) a ↔
      VanishesAt (pullbackClass (chainsIso hL ρ).hom s) a.1 := by
  rw [firstClass, ← pullbackClass_pullbackClass]
  exact vanishesAt_pullbackClass_iff (elementsProj _ _)

end Frames

/-- Chains over operations of base kind, which have no bundles, come from any other group. -/
theorem exists_chain_of_isHecke_eq_false {k H₁ H₂ : Type u} [Field k] [CommRing H₁]
    [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
    {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    (A : ChainPoint.{u, u + 1} X (hopfGroup k H₂)) (hA : (colour A.operation).isHecke = false) :
    ∃ (P : ChainPoint.{u, u + 1} X (hopfGroup k H₁)) (χ : A ⟶ (chainFunctor φ X).obj P)
      (e : A.operation = P.operation), ChainPoint.Hom.operation χ = eqToHom e ∧
        A.algebra = P.algebra := by
  have h (n : ChainNode A.operation) : False := absurd (n.isHecke.symm.trans hA) (by decide)
  obtain ⟨t⟩ : Nonempty (∀ n : ChainNode A.operation, SchemeTorsor (hopfGroup k H₁)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc A.points)))) :=
      ⟨fun n => (h n).elim⟩
  let P : ChainPoint.{u, u + 1} X (hopfGroup k H₁) :=
    { operation := A.operation
      algebra := A.algebra
      points := A.points
      disjoint := A.disjoint
      torsor := t
      restrict := fun {n} => (h n).elim
      restrict_refl := fun n => (h n).elim
      restrict_trans := fun {n} => (h n).elim }
  let χ : ChainPoint.Hom A ((chainFunctor φ X).obj P) :=
    { operation := 𝟙 A.operation
      map := 𝟙 A.algebra
      points_eq := (ChainPoint.Hom.id A).points_eq
      torsor := fun n => (h n).elim
      naturality := fun {n} => (h n).elim }
  exact ⟨P, χ, rfl, rfl, rfl⟩

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {hφ : DetTransfer.{u, u + 1} φ}
  {hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X))}
  {hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X))}
  {ρ : FactorisationOperation.{u + 1}}

/-- **Chains over operations of base kind lift** along an isogeny. -/
theorem not_mem_pointsOff_of_isHecke_eq_false [ConnectedSpace (PrimeSpectrum H₂)]
    (hH₂ : IsReductive k H₂) (hρ : (colour ρ).isHecke = false) {b : (localFibre hL₂ ρ).obj}
    (hb : Nontrivial ((localFibre hL₂ ρ).p.obj b)) :
    b ∉ pointsOff (localFibreMap hφ hL₁ hL₂ ρ) := by
  obtain ⟨P, χ, e, hχ, hP⟩ := exists_chain_of_isHecke_eq_false (φ := φ) b.1.chain
    ((congrArg (fun ρ => (colour ρ).isHecke) b.2).trans hρ)
  obtain ⟨A, rfl, n, hn⟩ := exists_rootedChain_over (hφ := hφ) hH₂ χ
  obtain rfl : RootedChainPoint.Hom.chain n = χ :=
    (Category.comp_id _).symm.trans ((congrArg (RootedChainPoint.Hom.chain n ≫ ·)
      ((chainFunctor φ X).map_id A.chain).symm).trans hn)
  let a : (localFibre hL₁ ρ).obj := ⟨A, e.symm.trans b.2⟩
  let m : b ⟶ (localFibreMap hφ hL₁ hL₂ ρ).obj a :=
    ⟨n, IsHomLift.of_fac' _ _ _ b.2 (e.symm.trans b.2) (hχ.trans ((eqToHom_trans b.2
      (b.2.symm.trans e)).symm.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)))⟩
  exact not_mem_pointsOff_of_hom m (congrArg (fun R : CommAlgCat.{u} k => Nontrivial R) hP ▸ hb)

/-- **Classes that vanish off the lifts** do so at the chains without a frame. -/
theorem VanishesOff.vanishesAt_chains [ConnectedSpace (PrimeSpectrum H₁)]
    [ConnectedSpace (PrimeSpectrum H₂)] {hρ : IsParallel ρ}
    {s : SheafClasses (operationPrestack _ _ (leftFibrations_localPoints hL₂) ρ)}
    (hs : VanishesOff hφ hL₁ hL₂ hρ s) {a : (localFibre hL₂ ρ).obj}
    (ha : a ∈ pointsOff (localFibreMap hφ hL₁ hL₂ ρ)) (ha' : IsField ((localFibre hL₂ ρ).p.obj a)) :
    VanishesAt (pullbackClass (chainsIso hL₂ ρ).hom s) a := by
  let T := elementsProj (localFibre hL₂ ρ) (firstFrames hL₂ hρ)
  let := ha'.toField
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum ((localFibre hL₂ ρ).p.obj a)) := inferInstance
  obtain ⟨b, m, -, q, -⟩ := (coversLocus_firstFrames hL₂ hρ).exists_smooth a trivial inferInstance p
  have : Nontrivial ((firstChains hL₂ hρ).p.obj b) := T.w_obj b ▸ q.nontrivial
  obtain ⟨z, f, -, hz, -⟩ := ClassicalPrestack.exists_isField b (AlgHom.id k _)
  exact VanishesAt.of_hom ((vanishesAt_firstClass_iff hL₂).1 (hs z (mem_pointsOff_of_obj
    (T := elementsProj _ (firstFrames hL₁ hρ)) (T' := T) (fun b => ⟨Iso.refl _⟩)
      (pointsOff_of_hom (m ≫ T.map f) ha)) hz)) (m ≫ T.map f)

end MainEquivalence

end
