import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.InfinityCat.InvolutionDesuspension
import Canon.Lemmas.InfinityCat.Stable.ClosureStable
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourTwist
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StrataReduction
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TupleSheaves
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.NegatedColimits

/-!
# Half-twisted sheaves over a tuple form a stable infinity-category

Crystals that an involution negates are closed under colimits and desuspension.  Half-twisted
sheaves over a tuple of colours are the families of crystals on the chains over its colours where
those at the colours of Hecke kind are negated by the sign of the root, so they are stable.

## Main results

* `SatakeTheory.isNegatedBy_of_suspension`: desuspensions of negated crystals.
* `SatakeTheory.isStableCategory_of_preimages`: full subcategories given by values of functors.
* `SatakeTheory.isStableCategory_fibre_automorphicFamily`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair InfinityFoundations
open LanglandsTheory.Sections (positionBase)

namespace SatakeTheory

/-- **Full subcategories given by the values of functors** that preserve small colimits are stable,
when the sets of values are closed under small colimits and desuspension. -/
theorem isStableCategory_of_preimages {C : SSet.{u}} (hC : IsStableCategory C) {I : Type*}
    {D : I → SSet.{u}} (hD : ∀ i, IsStableCategory (D i)) {F : ∀ i, C ⟶ D i}
    (hF : ∀ i, SSet.PreservesSmallColimits.{w} (F i)) {P : ∀ i, Set ((D i) _⦋0⦌)}
    (hP : ∀ i, IsClosedUnderSmallColimits.{w} (D i) (P i))
    (hdes : ∀ i {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D i},
      diagramVertex s ∈ (suspensionDiagrams (D i)).obj (op ⦋0⦌) →
      s.app _ (unitSquareVertex 1 1) ∈ P i → s.app _ (unitSquareVertex 0 0) ∈ P i) :
    IsStableCategory
      (InfinityCat.fullSubcomplex C {x | ∀ i, (F i).app _ x ∈ P i} : SSet.{u}) := by
  refine isStableCategory_of_desuspension hC (fun K hK p c hp hc i => ?_) fun x hx => ?_
  · obtain ⟨c', hc', -, h⟩ := hF i K hK p c hc
    rw [← hc']
    exact hP i K hK _ c' (fun k => hp k i) h
  · obtain ⟨-, s, hs, hs₁⟩ := exists_suspensionSquare_corner hC x
    refine ⟨s, hs, fun i => ?_, ⟨eqToIso (congrArg SSet.hoObj hs₁)⟩⟩
    have := hC.quasicategory
    have := (hD i).quasicategory
    have h := mem_suspensionDiagrams_map (F := F i)
      ((preservesSmallColimits_iff (F i)).1 (hF i) _ fun _ => inferInstance)
      (fun _ => isZeroVertex_app_of_preservesSmallColimits (hF i) (hD i).exists_zero) hs
    rw [ihom_map_app_diagramVertex] at h
    exact hdes i h (Set.mem_of_eq_of_mem (congrArg ((F i).app _) hs₁) (hx i))

/-- **Desuspensions of negated crystals** are negated. -/
theorem isNegatedBy_of_suspension {k : Type u} [Field k] [CharZero k] {A : ClassicalPrestack k}
    {β : A.baseCenter} (hβ : β * β = 1)
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (Prestack.QCoh A.deRham : SSet.{u + 1})}
    (hs : diagramVertex s ∈ (suspensionDiagrams _).obj (op ⦋0⦌))
    (h : ∀ e ∈ automorphismLoops β.1.app,
      Prestack.IsNegatedBy A.deRham (s.app _ (unitSquareVertex 1 1)) e) :
    ∀ e ∈ automorphismLoops β.1.app,
      Prestack.IsNegatedBy A.deRham (s.app _ (unitSquareVertex 0 0)) e := by
  have hS := Prestack.isStableCategory_qcoh A.deRham
  have := hS.quasicategory
  let _ := hoPreadditive hS
  exact (ClassicalPrestack.hoCentre_app_eq_neg_iff A β hβ _).1
    (MonoidAction.edgeHoClass_actEdge_eq_neg_of_suspension _ A.lift_basePoint_centreAction hS β hs
      ((ClassicalPrestack.hoCentre_app_eq_neg_iff A β hβ _).2 h))

namespace LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The crystals at a colour that are asked in a half-twisted sheaf: at a colour of Hecke kind those
that the sign of the root negates. -/
def IsTwistedColour (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card)
    (N : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ hr : (Y.colour r).isHecke = true,
    ∀ e ∈ automorphismLoops (colourCentre hL hr).1.app, Prestack.IsNegatedBy _ N e

variable {hL} in
/-- A sheaf is half-twisted at a colour exactly when its crystal there is. -/
theorem isHalfTwistedAt_iff_isTwistedColour {Y : FactorisationOperad.{u + 1}}
    {r : Fin Y.index.card} {v : (vertexSections (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) _⦋0⦌}
    {N : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hv : (valueAt _ _ _ _ r).app _ v = (crystalSections hL Y r).app _ N) :
    IsHalfTwistedAt v r ↔ IsTwistedColour hL Y r N := by
  have key := fun hr => isHalfTwistedAt_iff_isNegatedBy hL
    (fun R _ => isEquivalence_fiber_id hL _ R) hr (colourCentre hL hr) (colourCentre_mul_self hL hr)
    (fun _ => rfl) v N hv
  exact ⟨fun h hr => (key hr).1 h,
    fun h e he => (key (isHecke_of_isNegationLoop he)).2 (h (isHecke_of_isNegationLoop he)) e he⟩

include hL in
/-- **Half-twisted sheaves over a tuple** form a stable infinity-category, when chains are fibred in
groupoids over operations and algebras. -/
theorem isStableCategory_fibre (Y : FactorisationOperad.{u + 1}) :
    IsStableCategory (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm Y) : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have : InnerFibration (correspondenceFamily.proj (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k)) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  have hP := isClosedUnderEquivalences_isHalfTwisted (k := k) (H := H) (X := X)
  have hS := isStableCategory_vertexSections (localOperations k H X) (localAlgebras k H X)
    (ComposableArrows.mk₀ Y)
  obtain ⟨G, hG, hGv⟩ := exists_tupleCrystals hL Y
  obtain ⟨h₁, h₂, G', hG₁, hG₂⟩ := id hG
  have hC : IsStableCategory (TupleCrystals hL Y) :=
    isStableCategory_of_isEquivalence ⟨h₂, h₁, G, hG₂.symm, hG₁.symm⟩ hS
  have hD := fun r => Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y r)).deRham
  have hπ : ∀ r, SSet.PreservesSmallColimits.{u} (Pi.π (fun r : Fin Y.index.card =>
      (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1})) r) := fun r => by
    have := hS.quasicategory
    have := quasicategory_sectionsOver hp.1
      (positionBase (localOperations k H X) (localAlgebras k H X) (ComposableArrows.mk₀ Y) r)
    exact FurtherTheory.ModuleAlong.preservesSmallColimits_of_comp
      (isEquivalence_crystalSections hL Y r) ((congrArg _ (hGv r)).mp
        (PresentableObj.preservesSmallColimits_comp hG.preservesSmallColimits
          (preservesSmallColimits_restriction_vertexBase _ _ _ _ _)))
  have hV := isStableCategory_of_preimages hC hD hπ (P := fun r => {N | IsTwistedColour hL Y r N})
    (fun r K hK p c h hc hr => isClosedUnderSmallColimits_negatedSheaves _
      (colourCentre_mul_self hL hr) K hK p c (fun k => h k hr) hc)
    fun r s hs h hr => isNegatedBy_of_suspension (colourCentre_mul_self hL hr) hs (h hr)
  let P := halfTwistedObjects k H X
  let V : Set ((TupleCrystals hL Y) _⦋0⦌) := {v | (toFamily (localOperations k H X)
    (localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)).app _ (G.app _ v) ∈ P}
  have hVs : IsStableCategory (InfinityCat.fullSubcomplex _ V : SSet.{u + 1}) := by
    refine (congrArg (fun W : Set _ => IsStableCategory (InfinityCat.fullSubcomplex _ W :
      SSet.{u + 1})) (Set.ext fun v => ?_)).mp hV
    refine Iff.symm ((isHalfTwisted_toFamily_iff (σ₀ := ComposableArrows.mk₀ Y) _).trans
      (forall_congr' fun r => ?_))
    exact isHalfTwistedAt_iff_isTwistedColour
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hGv r) _) v)
  have hF := isEquivalence_toFullFibre hP (ComposableArrows.mk₀ Y) hp
  have : Quasicategory (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm Y) : SSet.{u + 1}) :=
    hF.2.1
  let a : (InfinityCat.fullSubcomplex _ V : SSet.{u + 1}) ⟶
      sectionsInto P (ComposableArrows.mk₀ Y) := InfinityCat.fullMap G fun _ h => h
  have ha : IsEquivalence (a ≫ toFullFibre P (ComposableArrows.mk₀ Y)) :=
    (hG.fullMap rfl (hP.mem_of_sectionEdge hp.1 (ComposableArrows.mk₀ Y))).comp hF
  exact isStableCategory_of_isEquivalence ha hVs

end LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The fibres of the family of half-twisted sheaves are stable** for a connected reductive
group. -/
theorem isStableCategory_fibre_automorphicFamily (hH : HopfAlgebra.IsReductive k H)
    (s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌) :
    IsStableCategory (fibre (automorphicFamily.proj k H X) s : SSet.{u + 1}) := by
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective s
  exact LocalHecke.isStableCategory_fibre (leftFibrations_chains hH).1 Y

end SatakeTheory
