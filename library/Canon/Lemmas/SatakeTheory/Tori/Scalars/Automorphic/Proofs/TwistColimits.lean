import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.Equivalence
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourTwist
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.KeepColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.NegatedSections
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.TupleColimits

/-!
# Half-twisted sheaves are closed under colimits

Over every operator the half-twisted sheaves on the local Hecke spaces and on the automorphic spaces
are closed under small colimits among all sheaves.  So the fibres of both families have small
colimits and their inclusions preserve them.

## Main results

* `SatakeTheory.isClosedUnderSmallColimits_isHalfTwisted`: the local spaces.
* `SatakeTheory.isClosedUnderSmallColimits_automorphicObjects`: the automorphic spaces.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open LanglandsTheory.Sections (positionPoints)
open LanglandsSpectral hiding localOperations localAlgebras
open SatakeTheory.LocalHecke (localAlgebras)

noncomputable section

namespace SatakeTheory

section Full

variable {A S : SSet.{u}} {q : A ⟶ S} {P : Set (A _⦋0⦌)} {s : S _⦋0⦌}

/-- The fibre of a full subfamily is a full subcategory of the fibre, with its inclusion. -/
theorem exists_isIso_fibreMap_fullSubfamily :
    ∃ θ : (fibre ((InfinityCat.fullSubcomplex A P).ι ≫ q) s : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex (fibre q s : SSet.{u}) {x | x.1 ∈ P} : SSet.{u}),
      IsIso θ ∧ θ ≫ (InfinityCat.fullSubcomplex _ _).ι = fibreMap
        (p := (InfinityCat.fullSubcomplex A P).ι ≫ q) (q := q) (InfinityCat.fullSubcomplex A P).ι
          rfl s := by
  obtain ⟨θ, hi, hθ⟩ := exists_isIso_fibre_fullSubfamily q P s
  exact ⟨θ, hi, (cancel_mono (fibre q s).ι).1 ((Category.assoc _ _ _).trans hθ)⟩

variable [hi : InnerFibration q]

/-- A full subfamily is an inner fibration, so its fibres are infinity-categories. -/
theorem quasicategory_fibre_fullSubfamily :
    Quasicategory (fibre ((InfinityCat.fullSubcomplex A P).ι ≫ q) s : SSet.{u}) :=
  have : InnerFibration ((InfinityCat.fullSubcomplex A P).ι ≫ q) :=
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι P).mem hi.mem⟩
  quasicategory_fibre _ s

/-- A full subfamily has small colimits over a vertex if it is closed under them there. -/
theorem isCocomplete_fibre_fullSubfamily (hq : SSet.IsCocomplete.{w} (fibre q s : SSet.{u}))
    (hP : IsClosedUnderSmallColimits.{w} (fibre q s : SSet.{u}) {x | x.1 ∈ P}) :
    SSet.IsCocomplete.{w} (fibre ((InfinityCat.fullSubcomplex A P).ι ≫ q) s : SSet.{u}) := by
  have := quasicategory_fibre q s
  obtain ⟨θ, _, -⟩ := exists_isIso_fibreMap_fullSubfamily (q := q) (P := P) (s := s)
  refine FurtherTheory.hasSmallColimits_of_isEquivalence (isEquivalence_of_isIso (inv θ))
    fun K hK p => ?_
  obtain ⟨c, hc, -⟩ := hP.exists_isColimitCocone hq K hK p
  exact ⟨c, hc⟩

/-- The inclusion of a full subfamily preserves small colimits over a vertex if it is closed under
them there. -/
theorem preservesSmallColimits_fibreMap_fullSubfamily
    (hq : SSet.IsCocomplete.{w} (fibre q s : SSet.{u}))
    (hP : IsClosedUnderSmallColimits.{w} (fibre q s : SSet.{u}) {x | x.1 ∈ P}) :
    SSet.PreservesSmallColimits.{w} (fibreMap (p := (InfinityCat.fullSubcomplex A P).ι ≫ q)
      (q := q) (InfinityCat.fullSubcomplex A P).ι rfl s) := by
  have := quasicategory_fibre q s
  have := quasicategory_fibre_fullSubfamily (q := q) (P := P) (s := s)
  obtain ⟨θ, _, hθ⟩ := exists_isIso_fibreMap_fullSubfamily (q := q) (P := P) (s := s)
  rw [← hθ]
  exact PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso_map θ).preservesSmallColimits (hP.preservesSmallColimits_ι hq)

/-- A map to the fibre of a full subfamily preserves small colimits if it does among all objects. -/
theorem preservesSmallColimits_of_comp_fullSubfamily {K : SSet.{u}} [Quasicategory K]
    {F : K ⟶ (fibre ((InfinityCat.fullSubcomplex A P).ι ≫ q) s : SSet.{u})}
    (h : SSet.PreservesSmallColimits.{w} (F ≫ fibreMap
      (p := (InfinityCat.fullSubcomplex A P).ι ≫ q) (q := q) (InfinityCat.fullSubcomplex A P).ι
        rfl s)) : SSet.PreservesSmallColimits.{w} F := by
  have := quasicategory_fibre q s
  have := quasicategory_fibre_fullSubfamily (q := q) (P := P) (s := s)
  obtain ⟨θ, _, hθ⟩ := exists_isIso_fibreMap_fullSubfamily (q := q) (P := P) (s := s)
  refine FurtherNotions.preservesSmallColimits_of_comp_isEquivalence (isEquivalence_of_isIso_map θ)
    (Generation.preservesSmallColimits_of_comp_ι _ _ ?_)
  rwa [Category.assoc, hθ]

end Full

/-- Loops of points over an operation have equal ends if they have in the whole. -/
theorem ends_eq_of_operationPoints {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {W : SSet.{u}}
    {ω : W ⟶ nerve (Operation π)} {ρ : Operation π} {e : (operationPoints ω ρ) _⦋1⦌}
    (h : W.δ 0 ((pullback.snd _ _ : operationPoints ω ρ ⟶ W).app _ e) =
      W.δ 1 ((pullback.snd _ _ : operationPoints ω ρ ⟶ W).app _ e)) :
    (operationPoints ω ρ).δ 0 e = (operationPoints ω ρ).δ 1 e :=
  app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
    (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (by rw [δ_naturality_apply, δ_naturality_apply, h])

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Local

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (Y : FactorisationOperad.{u + 1})

include hL

/-- Sheaves over a tuple that are half-twisted at a colour are closed under small colimits. -/
theorem isClosedUnderSmallColimits_isHalfTwistedAt (r : Fin Y.index.card) :
    IsClosedUnderSmallColimits.{u} (vertexSections (localOperations k H X)
      (localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ Y))
        {v | LocalHecke.IsHalfTwistedAt v r} := by
  by_cases hr : (Y.colour r).isHecke = true
  · have h := LocalHecke.isNegatedBy_localMap_iff hL hr (BasedFunctor.id _)
      (fun R _ => LocalHecke.isEquivalence_fiber_id hL _ R) (LocalHecke.colourCentre hL hr)
      (LocalHecke.colourCentre_mul_self hL hr) fun _ => rfl
    have hG := LocalHecke.isEquivalence_crystalSections hL Y r
    exact isClosedUnderSmallColimits_negatedAt _ _ hG
      (fun e he => ends_eq_of_operationPoints (ends_eq_of_isNegationLoop he))
      (LocalHecke.colourCentre_mul_self hL hr) h
  · exact fun _ _ _ _ _ _ e he => (hr (LocalHecke.isHecke_of_isNegationLoop he)).elim

omit Y in
/-- **Half-twisted sheaves on the local Hecke spaces** over a tuple are closed under small
colimits. -/
theorem isClosedUnderSmallColimits_isHalfTwisted (s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌) :
    IsClosedUnderSmallColimits.{u} (fibre (localProjection k H X) s : SSet.{u + 1})
      {x | IsHalfTwisted x.1} := by
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective s
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  have : InnerFibration (localProjection k H X) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  have : Quasicategory (tupleFibre (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) := quasicategory_fibre _ _
  exact isClosedUnderSmallColimits_of_isEquivalence
    (LevelFibre.isEquivalence_toFibre (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y) hp)
    (fun e he => isClosedUnderEquivalences_isHalfTwisted.mem_of_edge e he)
    fun K hK p c hv hc => (LocalHecke.isHalfTwisted_toFamily_iff _).2 fun r =>
      isClosedUnderSmallColimits_isHalfTwistedAt hL Y r K hK p c
        (fun k => (LocalHecke.isHalfTwisted_toFamily_iff _).1 (hv k) r) hc

end Local

section Global

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hG

/-- Sheaves over a tuple that are half-twisted on the curve are closed under small colimits. -/
theorem isClosedUnderSmallColimits_isHalfTwistedOnCurve (Y : HeckeActionOperad.{u + 1}) :
    IsClosedUnderSmallColimits.{u} (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) {v | IsHalfTwistedOnCurve χ hχ
        ((toFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
          (ComposableArrows.mk₀ Y)).app _ v)} := by
  have h := ModuleFibre.isNegatedBy_operationMap_iff hG (fun R _ =>
    ModuleFibre.isEquivalence_fibre_startFunctor (ModuleFibre.isIdle_identityOperation Y) L R)
      (prodNegCentre L (pointsStack X (ULift.{u} (Fin Y.size)))) (prodNegCentre_mul_self L _)
      fun a f hf => ModuleFibre.startFunctor_map_of_isNegation hf
  refine (congrArg (IsClosedUnderSmallColimits.{u} _) (Set.ext fun v =>
    (isHalfTwistedOnCurve_toFamily_iff v rfl).symm)).mp
      (isClosedUnderSmallColimits_negatedAt _ _ (ModuleFibre.isEquivalence_moduleSections hG Y)
        (fun e he => ends_eq_of_operationPoints (IsGlobalNegationLoop.ends_eq χ hχ he))
        (prodNegCentre_mul_self L _) h)

/-- **The objects of the automorphic family** over an operator are closed under small colimits. -/
theorem isClosedUnderSmallColimits_automorphicObjects
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    IsClosedUnderSmallColimits.{u} (fibre (globalProjection χ hχ) s : SSet.{u + 1})
      {x | x.1 ∈ ModuleFibre.automorphicObjects χ hχ} := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  have : InnerFibration (localProjection k H X) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  have : InnerFibration (globalProjection χ hχ) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_globalOperations χ hχ hG) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  have h₁ : IsClosedUnderSmallColimits.{u} (fibre (globalProjection χ hχ) s : SSet.{u + 1})
      {x | IsHalfTwistedOnCurve χ hχ x.1} := by
    obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective s
    have : Quasicategory (tupleFibre (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) := quasicategory_fibre _ _
    exact isClosedUnderSmallColimits_of_isEquivalence
      (LevelFibre.isEquivalence_toFibre (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k) (ComposableArrows.mk₀ Y) hp)
      (fun e he => (isClosedUnderEquivalences_isHalfTwistedOnCurve χ hχ).mem_of_edge e he)
      (isClosedUnderSmallColimits_isHalfTwistedOnCurve hG Y)
  have h₂ := (isClosedUnderSmallColimits_isHalfTwisted hL _).preimage
    (preservesSmallColimits_fibreMapOver_keep HeckeActionOperad.algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) s)
  exact fun K hK p c hv hc =>
    ⟨h₁ K hK p c (fun k => (hv k).1) hc, h₂ K hK p c (fun k => (hv k).2) hc⟩

end Global

end SatakeTheory
