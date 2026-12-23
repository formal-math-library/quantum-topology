import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.LanglandsTheory.Family.LocalFromGlobal
import Canon.Lemmas.LanglandsTheory.Family.Proofs.InitialFromUniversalValues
import Canon.Lemmas.LanglandsTheory.Family.UniversalComparison
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TwistKept
import Canon.Lemmas.LanglandsSpectral.HK.ColouredFibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration

/-!
# Universal values of the Hecke action over the sources of a Satake functor

A coCartesian edge of the automorphic family with the sources of a Satake functor as colours has a
coCartesian edge of the automorphic family beneath it, and such an edge has universal values at
its outputs: it differs from an edge with universal values and the same start by an invertible
edge at its end.

## Main results

* `SatakeTheory.isCoCartesianEdge_fst_colours`
* `SatakeTheory.isUniversalGlobalEdge_of_isCoCartesianEdge`
* `SatakeTheory.isUniversalGlobalEdge_fst_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

section Replaced

variable {O O' : Type u} [Category.{0} O] [Category.{0} O'] {Φ : O ⥤ O'} {A B R : SSet.{u}}
  {qA : A ⟶ nerve O} {qB : B ⟶ nerve O'} {qR : R ⟶ nerve O'} {K : A ⟶ B} {S : R ⟶ B}

/-- **Forgetting the sources of the colours carries coCartesian edges to coCartesian edges**: for a
family with its colours replaced along a map of families, a coCartesian edge has a coCartesian
edge of the given family beneath it. -/
theorem isCoCartesianEdge_fst_colours (hK : K ≫ qB = qA ≫ nerveMap Φ) (hS : S ≫ qB = qR)
    (hqA : IsCoCartesianFibration qA) (hqB : IsCoCartesianFibration qB)
    (hqR : IsCoCartesianFibration qR)
    (hK' : ∀ e, IsCoCartesianEdge qA e → IsLocallyCoCartesianEdge qB (K.app _ e))
    (hS' : ∀ e, IsCoCartesianEdge qR e → IsLocallyCoCartesianEdge qB (S.app _ e))
    [InnerFibration (pullback.lift K qA hK)]
    (hiso : ∀ s, InfinityCat.IsIsofibration
      (fibreMap (pullback.lift K qA hK) (pullback.lift_snd K qA hK) s))
    (e : (pullback K S) _⦋1⦌) (he : IsCoCartesianEdge (pullback.fst K S ≫ qA) e) :
    IsCoCartesianEdge qA ((pullback.fst K S).app _ e) := by
  have hp := isCoCartesianFibration_colourPullback hK hS hqA hqB hqR hK' hS' hiso
  have hR' := hqR.of_isPullback (IsPullback.of_hasPullback qR (nerveMap Φ))
  have hB' := hqB.of_isPullback (IsPullback.of_hasPullback qB (nerveMap Φ))
  have hcomp : toColours hK hS ≫ pullback.snd qR (nerveMap Φ) = pullback.fst K S ≫ qA :=
    pullback.lift_snd _ _ _
  obtain ⟨w, hw₁, hwf, hwA, hwR⟩ := exists_isCoCartesianEdge_fibreProduct
    (isPullback_toColours hK hS) (qZ := pullback.snd qB (nerveMap Φ))
    (qX := pullback.snd qR (nerveMap Φ)) (pullback.lift_snd _ _ _) (pullback.lift_snd K qA hK)
    hR' hqA hB' (isCoCartesianEdge_coloursMap hS hqB hqR hS') (isCoCartesianEdge_lift hK hqB hK')
    hiso ((pullback K S).δ 1 e) ((pullback.fst K S ≫ qA).app _ e) (by
      rw [hcomp]
      exact (δ_naturality_apply _ 1 e).symm)
  have hwc : IsCoCartesianEdge (pullback.fst K S ≫ qA) w := hcomp ▸
    isCoCartesianEdge_fibreProduct (isPullback_toColours hK hS) (pullback.lift_snd K qA hK)
      hB'.1 (isCoCartesianEdge_lift hK hqB hK') hwA hwR
  exact isCoCartesianEdge_app_of_same_source (T := pullback.fst K S) hp hqA.1 he hwc hw₁.symm
    (hcomp ▸ hwf) hwA

end Replaced

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **A coCartesian edge of the automorphic family has universal values** at its outputs, when
transport of chains along the push of every output is universally left adjointable. -/
theorem isUniversalGlobalEdge_of_isCoCartesianEdge
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c)))))
    {e : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e) :
    IsUniversalGlobalEdge χ hχ e.1 := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_globalOperations χ hχ hG
  have hx := (vertex_mem_fullSubcomplex_iff _).1
    ((globalAutomorphicFamily χ hχ : SSet.{u + 1}).δ 1 e).2
  obtain ⟨e', h₁, hef, he'⟩ := exists_edge_isUniversalGlobalEdge χ hχ hG hU
    ((globalHeckeSheaves χ hχ).δ 1 e.1) e.1.1 rfl
  have hfill := fillsHornsOverEdge_of_isInitialEdge (e := e') hp
    (extendsFromSpines_of_leftFibration hW hp hpart)
    (isInitialGlobalEdge_of_isUniversalGlobalEdge χ hχ hG e' he')
  have hmem : e' ∈ (globalAutomorphicFamily χ hχ).obj (op ⦋1⦌) :=
    mem_fullSubcomplex_of_edge (Edge.mk' e') (h₁.symm ▸ hx)
      (Hecke.isHalfTwisted_end_of_isUniversalGlobalEdge χ hχ hG e' he' (h₁.symm ▸ hx))
  exact isUniversalEdge_of_locallyCoCartesian hp.1 hA.1 (e' := ⟨e', hmem⟩)
    ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA e).1 he)
    (fillsHornsOverEdge_fullSubcomplex hfill) hef (Subtype.ext h₁) he'

/-- **The transports of the Hecke action have universal values**: a coCartesian edge of the
automorphic family with the sources of `S` as colours has a coCartesian edge of the automorphic
family beneath it, with universal values at its outputs. -/
theorem isUniversalGlobalEdge_fst_of_isCoCartesianEdge {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c)))))
    {e : (pullback (globalAutomorphicFamily.keepColours χ hχ) S) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
      globalAutomorphicFamily.proj χ hχ) e) :
    IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ)
        ((pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S).app _ e) ∧
      IsUniversalGlobalEdge χ hχ
        ((pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S).app _ e).1 := by
  have := innerFibration_keepColours_of_leftFibrations χ hχ hG hL
  obtain ⟨hSq, hSe, -⟩ := hS
  have hR := isCoCartesianFibration_representationFamily X BG
  have h := isCoCartesianEdge_fst_colours (globalAutomorphicFamily.keepColours_proj χ hχ) hSq hA
    (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA) hR
    (isLocallyCoCartesianEdge_keepColours χ hχ)
    (fun e he => hSe e ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR e).1 he))
    (isIsofibration_fibreMap_keepColours_of_leftFibrations χ hχ hG hL) e he
  exact ⟨h, isUniversalGlobalEdge_of_isCoCartesianEdge χ hχ hG hA hU h⟩

end SatakeTheory

end
