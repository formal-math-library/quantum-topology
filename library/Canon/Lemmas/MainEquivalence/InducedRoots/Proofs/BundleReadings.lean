import Canon.Lemmas.MainEquivalence.Families.Proofs.ChainReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ModuleComponents
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundlePairs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedTuples
import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.FamilyTensor

/-!
# Readings of two groups at bundles with points

A bundle for a group `M` with points of the curve induces one for `G`.  The readings of the families
of both groups at the chains of `M` are readings at bundles with points: those of `M` at the bundle,
and those of `G` at the induced one.

## Main definitions and results

* `SatakeTheory.MainEquivalence.inducedBundles`: the induced bundles.
* `SatakeTheory.MainEquivalence.bundleReadings`: readings at bundles with points.
* `SatakeTheory.MainEquivalence.sourceReadings_pairsOfBundles`: those of `M`.
* `SatakeTheory.MainEquivalence.inducedReadings_pairsOfBundles`: those of `G`, at the induced chains.
* `SatakeTheory.MainEquivalence.inducedChainsIso`: these are the chains of the induced bundles.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement SSet SatakeTheory.ModuleFibre LanglandsSpectral
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open MainEquivalence.LeviTwist (rootTwistAlong)
open MainEquivalence (inducedRoots)
open SatakeTheory.Tori (bunHopfMap)
open SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {n : ℕ}

/-- **The induced bundles** with the same points. -/
abbrev inducedBundles (n : ℕ) :
    (rootedTuples L' n).toBasedCategory ⥤ᵇ (rootedTuples L n).toBasedCategory :=
  timesMap (rootTwistAlong (bunHopfMap X π) i) (pointsStack X (ULift.{u} (Fin n)))

section Chains

variable {E : Type (u + 1)} [Category.{0} E] (s : E ⥤ ModuleSlots.{u} (Fin n))

/-- The labels of the operations between the tuples. -/
abbrev slotLabels := (ModuleSlots.labels n).along
  (KeptOperation.along (ModuleSlots.position (Fin n)) s)

/-- The chains induced by bundles with points. -/
abbrev inducedChains : KeptOperation ((ModuleSlots.position (Fin n)).along s) ×
    (rootedTuples L' n).obj ⥤ HeckeChain χ hχ :=
  (slotLabels s).tuples L' ⋙ (IdleTuple.chains L' ⋙ inducedRoots i) ⋙ Collage.inclLeft

/-- The chains of the induced bundles. -/
abbrev chainsOfInduced : KeptOperation ((ModuleSlots.position (Fin n)).along s) ×
    (rootedTuples L' n).obj ⥤ HeckeChain χ hχ :=
  (slotLabels s).tuples L' ⋙ (IdleTuple.induced i ⋙ IdleTuple.chains L) ⋙ Collage.inclLeft

/-- They are isomorphic. -/
def inducedChainsIso : inducedChains (hχ := hχ) i s ≅ chainsOfInduced i s :=
  Functor.isoWhiskerLeft ((slotLabels s).tuples L')
    (Functor.isoWhiskerRight (IdleTuple.exists_inducedIso i).choose Collage.inclLeft)

omit [Algebra.FiniteType k H'] in
theorem isHomLift_inducedChainsIso (z) : (HeckeChain.toBase χ hχ).IsHomLift
    (𝟙 ((HeckeChain.toBase χ hχ).obj ((inducedChains (hχ := hχ) i s).obj z)))
      ((inducedChainsIso i s).hom.app z) := by
  have key : ∀ {x y : RootedGlobalChain.{u, u + 1} L} {d} {φ : x ⟶ y}
      (_ : (rootedCurveBase L).IsHomLift (𝟙 d) φ), (HeckeChain.toBase χ hχ).IsHomLift
        (𝟙 ((HeckeChain.toBase χ hχ).obj (Collage.inclLeft.obj x))) (Collage.inclLeft.map φ) := by
    intro x y d φ h
    obtain rfl := IsHomLift.domain_eq (rootedCurveBase L) (𝟙 d) φ
    have h' := isHomLift_map_comp (rootedCurveBase L) (ModuleOperation.toOperation.prod (𝟭 _))
      (𝟙 ((rootedCurveBase L).obj x)) φ
    rw [CategoryTheory.Functor.map_id] at h'
    exact LanglandsTheory.Hecke.isHomLift_map (P := HeckeChain.toBase χ hχ) (R := Collage.inclLeft)
      (rfl : _ = rootedCurveBase L ⋙ ModuleOperation.toOperation.prod (𝟭 _)) h'
  exact key ((IdleTuple.exists_inducedIso i).choose_spec (((slotLabels s).tuples L').obj z))

omit [Algebra.FiniteType k H'] in
theorem inducedChains_comp : inducedChains (hχ := hχ) i s ⋙ HeckeChain.toBase χ hχ =
    (KeptOperation.toWhole ((ModuleSlots.position (Fin n)).along s) ⋙ Operation.along
      (s ⋙ ModuleSlots.forget (Fin n)) HeckeActionOperad.toFinPtd).prod (rootedTuples L' n).p := by
  have h : (inducedRoots i ⋙ Collage.inclLeft) ⋙ HeckeChain.toBase χ hχ =
      rootedCurveBase L' ⋙ ModuleOperation.toOperation.prod (𝟭 _) := rfl
  exact (congrArg ((slotLabels s).tuples L' ⋙ IdleTuple.chains L' ⋙ ·) h).trans
    (congrArg ((slotLabels s).tuples L' ⋙ · ⋙ ModuleOperation.toOperation.prod (𝟭 _))
      (IdleTuple.chains_comp_base (L := L')))

omit [Algebra.FiniteType k H'] [IsSmoothProjectiveCurve X.hom] in
/-- The tuples of the induced bundles. -/
theorem tuples_induced {I : Type (u + 1)} [Category.{0} I] (Λ : IdleLabels.{u} I n) :
    (𝟭 I).prod (inducedBundles i n).toFunctor ⋙ Λ.tuples L = Λ.tuples L' ⋙ IdleTuple.induced i :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (IdleTuple.Hom.ext rfl rfl)

omit [Algebra.FiniteType k H'] in
theorem chainsOfInduced_eq : (𝟭 _).prod (inducedBundles i n).toFunctor ⋙
    (slotLabels s).chains χ hχ = chainsOfInduced i s :=
  congrArg (· ⋙ IdleTuple.chains L ⋙ Collage.inclLeft) (tuples_induced i (slotLabels s))

theorem labels_chains_eq {P : ClassicalPrestack k}
    (F : P.toBasedCategory ⥤ᵇ (rootedTuples L n).toBasedCategory) :
    (KeptOperation.along (ModuleSlots.position (Fin n)) s).prod F.toFunctor ⋙
        (ModuleSlots.labels n).chains χ hχ =
      (𝟭 _).prod F.toFunctor ⋙ (slotLabels s).chains χ hχ := by
  exact rfl

omit [Algebra.FiniteType k H'] in
theorem chainsOfInduced_comp : chainsOfInduced (hχ := hχ) i s ⋙ HeckeChain.toBase χ hχ =
    (KeptOperation.toWhole ((ModuleSlots.position (Fin n)).along s) ⋙ Operation.along
      (s ⋙ ModuleSlots.forget (Fin n)) HeckeActionOperad.toFinPtd).prod (rootedTuples L' n).p := by
  refine (congrArg (· ⋙ HeckeChain.toBase χ hχ) (chainsOfInduced_eq i s)).symm.trans ?_
  exact (congrArg ((𝟭 _).prod (inducedBundles i n).toFunctor ⋙ ·)
    ((slotLabels s).chains_comp χ hχ)).trans (congrArg (Functor.prod (KeptOperation.toWhole
      ((ModuleSlots.position (Fin n)).along s) ⋙ Operation.along
        (s ⋙ ModuleSlots.forget (Fin n)) HeckeActionOperad.toFinPtd)) (inducedBundles i n).w)

end Chains

section Readings

variable {i} [CharZero k] (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))

/-- **The readings of a family at bundles with points.** -/
abbrev bundleReadings (n : ℕ) := ModuleSlots.read n
  (j := (globalAutomorphicFamily χ hχ).ι) (α := globalAutomorphicFamily.proj χ hχ) rfl hA

variable {E : Type (u + 1)} [Category.{0} E] {s : E ⥤ ModuleSlots.{u} (Fin n)} {e₀ e₁ : E}
  {h₀ : IsInitial e₀} {h₁ : IsTerminal e₁}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  {t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s ⋙ ModuleSlots.forget (Fin n)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s)

include ht in
/-- **The readings of `M`** at its bundles with points. -/
theorem sourceReadings_pairsOfBundles :
    moveBase (indexFunctor (globalAutomorphicFamily.proj χ' hχ'))
        (RootTuple.ofEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
          ModuleOperation.positionsMap_modulePosition _) rfl ⋙
        (sourceReadings i hG hM hA').read _ ⋙ mapHo (pullValues (deRhamMap t)) =
      moveBase (indexFunctor (globalAutomorphicFamily.proj χ' hχ')) s rfl ⋙
        bundleReadings hA' n := by
  have k₁ := ofEnds_homotopyReading (isPullback_globalChains χ' hχ') hA' rfl
    ((ModuleSlots.position (Fin n)).along s) ((slotLabels s).chains_comp χ' hχ')
    (F := PairedChain.toFirst _) rfl h₀ h₁
    (fun _ _ => ModuleOperation.positionsMap_modulePosition _) t
    (congrArg (· ⋙ PairedChain.toFirst _) ht)
  have k₂ := moveBase_chainReadings (isPullback_globalChains χ' hχ') hA' rfl
    (ModuleSlots.position (Fin n)) ((ModuleSlots.labels n).chains_comp χ' hχ') s (BasedFunctor.id _)
    ((slotLabels s).chains_comp χ' hχ') rfl
  have e : mapHo (pullValues (deRhamMap (BasedFunctor.id
      (rootedTuples L' n).toBasedCategory))) = 𝟭 _ :=
    (congrArg (fun t => mapHo (pullValues t)) (rfl : deRhamMap (BasedFunctor.id _) = 𝟙 _)).trans
      (mapHo_pullValues_id _)
  rw [e] at k₂
  exact k₁.trans k₂.symm

include ht in
/-- **The readings of `G`** at the induced chains. -/
theorem inducedReadings_pairsOfBundles :
    moveBase (indexFunctor (globalAutomorphicFamily.proj χ hχ))
        (RootTuple.ofEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
          ModuleOperation.positionsMap_modulePosition _) rfl ⋙
        (inducedReadings i hG hM hA).read _ ⋙ mapHo (pullValues (deRhamMap t)) =
      chainReadings (isPullback_globalChains χ hχ) hA (m := (globalAutomorphicFamily χ hχ).ι) rfl
        ((ModuleSlots.position (Fin n)).along s) (inducedChains_comp i s) :=
  ofEnds_homotopyReading (isPullback_globalChains χ hχ) hA rfl
    ((ModuleSlots.position (Fin n)).along s) (inducedChains_comp i s)
    (F := PairedChain.toSecond _) (PairedChain.toSecond_comp _) h₀ h₁
    (fun _ _ => ModuleOperation.positionsMap_modulePosition _) t
    (congrArg (· ⋙ PairedChain.toSecond _) ht)

omit [Algebra.FiniteType k H'] in
variable (i s) in
/-- The readings of `G` at the chains of the induced bundles. -/
theorem chainsOfInduced_read :
    chainReadings (isPullback_globalChains χ hχ) hA (m := (globalAutomorphicFamily χ hχ).ι) rfl
      ((ModuleSlots.position (Fin n)).along s) (chainsOfInduced_comp i s) =
    moveBase (indexFunctor (globalAutomorphicFamily.proj χ hχ)) s rfl ⋙ bundleReadings hA n ⋙
      mapHo (pullValues (deRhamMap (inducedBundles i n))) :=
  (moveBase_chainReadings (isPullback_globalChains χ hχ) hA rfl (ModuleSlots.position (Fin n))
    ((ModuleSlots.labels n).chains_comp χ hχ) s (inducedBundles i n) (chainsOfInduced_comp i s)
    ((labels_chains_eq s (inducedBundles i n)).trans (chainsOfInduced_eq i s))).symm

end Readings

end SatakeTheory.MainEquivalence

end
