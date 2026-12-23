import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.JoinedMoves
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.OneLabelPoles
import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.SmallMoves
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDiscClasses
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FramelessChains
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RepresentationJoins
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights
import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidStrata
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.ImageFunctors
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Functor
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightTensor

/-!
# Poles of the moves of a chain at which a colour does not vanish

A Satake map gives half-twisted sheaves to exterior products of representations.  At the chains over
algebraically closed fields where such a sheaf does not vanish, the moves near each point have poles
bounded by the weights of the representations at the labels of this point.

## Main results

* `MainEquivalence.HasWeightsLE.tensorObj`: weights of tensor products.
* `MainEquivalence.hasPoleLE_of_not_vanishesAt`: one label.
* `MainEquivalence.hasMovesLE_of_not_vanishesAt`: the statement.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement LanglandsSpectral AlgebraicGeometry ClassicalLanglands HopfAlgebra
  SatakeTheory SatakeTheory.LocalHecke SatakeTheory.MainEquivalence
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory hiding pointDisc
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (Label identity)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.MainEquivalence (pointDisc)
open SatakeTheory.PointFibre (allPunctured)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

/-- The weights of tensor products under a one-parameter group of a torus. -/
theorem HasWeightsLE.tensorObj {k A X : Type u} [Field k] [CommRing A] [Bialgebra k A]
    [AddCommGroup X] {φ : A →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {a b : ℤ} {V W : FDComod k A}
    (hV : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) a V.toComod)
    (hW : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) b W.toComod) :
    HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (a + b)
      (FDComod.tensorObj V W).toComod := by
  rw [hasWeightsLE_comp_iff] at hV hW ⊢
  intro χ hχ
  by_contra h
  obtain ⟨μ, ν, hμ, hν, rfl⟩ := SatakeCategory.exists_add_eq_of_weightSpace_tensorObj φ h
  have h₁ := not_lt.1 (mt (hV μ) hμ)
  have h₂ := not_lt.1 (mt (hW ν) hν)
  rw [map_add] at hχ
  omega

variable {k H Hd K Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd]
  [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [Field K] [IsAlgClosed K]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  (hH : IsReductive k H) (hHd : IsReductive k Hd) (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {χ ψ : Λ} (hψ : ∀ κ : Λ →+ ℤ, P.toBorelTorus.IsDominant κ → κ ψ ≤ κ χ) {W : FDComod.{u, u} k H}
  [Simple W] (hW : P.toBorelTorus.IsHighestWeight W ψ)

include hH hHd hdual hη hS hψ hW

/-- **The moves of a modification at which the value of one label does not vanish** have poles
bounded by the weights of the representation. -/
theorem hasPoleLE_of_not_vanishesAt [Algebra k K] [InnerFibration (automorphicFamily.proj k H X)]
    {V : FDComod.{u, u} k Hd} {m : ℤ}
    (hV : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ χ).toAddMonoidHom).comp Pd.torus) m V.toComod)
    {v} (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {y : TwistedHo k H X} (hy : (twistedIndex k H X).obj y = steps 1)
    (hy' : y = HomotopyCategory.mk (S.app _ v))
    {a : (firstChains hL (isParallel_identity 0)).obj}
    (e : (firstChains hL (isParallel_identity 0)).p.obj a ≅ CommAlgCat.of k K)
    (ha : ¬ VanishesAt (firstClass hL (isParallel_identity 0)
      (crystalClass hL hy (alone (heckeColour.{u} 0)))) a)
    {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ hopfGroup k H}
    (ht : IsMoveNear hL x (0 : Fin 1) a.1 t) (f : W →ₗ[k] k) (w : W) :
    HasPoleLE m (FDComod.coeffMap W f w) t := by
  obtain ⟨μ, hμ, hμ', h⟩ := exists_hasSmallPoles_of_not_vanishesAt hL hH hHd hdual hη hS hv
    (y := ⟨y, hy⟩) hy' e fun h => ha ((vanishesAt_firstClass_iff hL).2
      ((sheafClass_stepCrystals hL ⟨y, hy⟩).symm ▸ h))
  obtain ⟨θ, _, hx, hm⟩ := ht
  have hs {ρ : FactorisationOperation.{u + 1}} (h : ρ = identity (heckeColour.{u} 0)) :
      Subsingleton (Label ρ) := h ▸ inferInstanceAs (Subsingleton (Fin 1))
  have : Subsingleton (Label a.1.1.chain.operation) := hs a.1.2
  refine fun {_ _} => HasPoleLE.mono (fun {_ _} => hasPoleLE_of_hasSmallPoles (ψ := θ) h
    (fun i => ?_) hm hW f w) ((hψ _ hμ').trans (not_lt.1 (mt (hasWeightsLE_comp_iff.1 hV μ) hμ)))
  rw [← hx]
  exact congrArg (fun i => testHom θ ≫ a.1.1.chain.points i) (Subsingleton.elim _ _)

omit hH hHd hdual hη hS hψ hW [ConnectedSpace (PrimeSpectrum H)] in
/-- Chains over algebraically closed fields have frames. -/
theorem nonempty_firstFrames [Algebra k K] {ρ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ)
    {a : (localFibre hL ρ).obj} (e : (localFibre hL ρ).p.obj a ≅ CommAlgCat.of k K) :
    Nonempty ((firstFrames hL hρ).obj a) := by
  have : IsReduced ((localFibre hL ρ).p.obj a) :=
    isReduced_of_injective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1
  have : Nontrivial ((localFibre hL ρ).p.obj a) := e.hom.hom.toRingHom.domain_nontrivial
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum ((localFibre hL ρ).p.obj a)) := inferInstance
  obtain ⟨b, m, hm, q, -⟩ := (coversLocus_firstFrames hL hρ).exists_smooth a trivial inferInstance p
  have := q.nontrivial
  obtain ⟨χ⟩ := nonempty_hom_of_smooth m e hm
  exact ⟨(firstFrames hL hρ).map χ b.2⟩

open Classical in
/-- **The moves of a chain at which a colour does not vanish** have poles bounded by the weights of
the representations. -/
theorem hasMovesLE_of_not_vanishesAt {n : ℕ} {U : Labels.{u} n → FDComod.{u, u} k Hd}
    {c : Labels.{u} n → SheafClasses BG}
    (hc : ∀ i, IsRepresentationClass η (degreeZero (U i)) (c i))
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = ∏ i, pullbackClass (Tori.entryValue X BG i) (c i))
    {ν : Labels.{u} n → ℤ} (hν : ∀ i, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ χ).toAddMonoidHom).comp Pd.torus) (ν i) (U i).toComod)
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    {hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀}
    (hv : (S.app _ ((fromSpreadSheaves X BG n).app _ O).1).1 = ⟨_, v₀, hv₀⟩)
    {a : (labelsDisc hL n).obj} (e : (labelsDisc hL n).p.obj a ≃+* K)
    (ha : ¬ VanishesAt (sheafClass (labelsDiscSheaf hL hv₀)) a) (f : W →ₗ[k] k) (w : W) :
    HasMovesLE hL (fun i => ν ⟨i⟩) (FDComod.coeffMap W f w) a := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves (X := X) hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := hA.1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hQ := hasTuples_automorphicFamily hH hA
  have hR := isCoCartesianFibration_representationFamily X BG
  have := hR.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  obtain ⟨R, -, -, -, hR'⟩ := exists_representationLabels X hη
  let F := imageFunctor hA hQ R hS.1
  -- the sheaf is a join of values
  obtain ⟨J, hJ⟩ := exists_sheafClass_eq (∏ i : Fin (n + 1),
    pullbackClass (ObjectProperty.homMk (powerEval BG (n + 1) i)) (c ⟨i⟩))
  have hJO : sheafClass ((underlyingPullback (spreadValues X BG n)).app _ J) = sheafClass O := by
    rw [← pullbackClass_sheafClass, hJ, map_prod, hO]
    refine Fintype.prod_equiv Equiv.ulift.symm _ _ fun i => ?_
    rw [pullbackClass_pullbackClass]
    exact congrArg (pullbackClass · (c ⟨i⟩))
      (ObjectProperty.hom_ext _ (LanglandsTheory.powerLift_powerEval _ i))
  obtain ⟨j⟩ := sheafClass_eq_iff.1 hJO
  let Φ := (hoFunctor.map (fromSpreadSheaves X BG n)).toFunctor
  have hj := (isFibreModel_fibreHo (p := representationFamily.proj X BG)
    (FactorisationOperad.single (heckeColour.{u} n))).isHomLift (Φ.map j.hom)
  have hJ' : F.IsValueJoin (fun i => U ⟨i⟩) (joinSteps n (Equiv.refl _))
      (HomotopyCategory.mk (S.app _ ((fromSpreadSheaves X BG n).app _ O).1)) :=
    ((isValueJoin_of_exteriorClass hη hR' (fun i => hc ⟨i⟩) hJ).of_iso
      (i := (fibreHo _ _).mapIso (Φ.mapIso j)) hj).map
        (keepsAt_of_preservesValuesAndColimits hR hA hS.1) fun V =>
          ⟨Iso.refl _, IsHomLift.id (F.obj_toFunctor V)⟩
  -- the chain has a frame
  let _ : Algebra k K := (e.toRingHom.comp (algebraMap k ((labelsDisc hL n).p.obj a))).toAlgebra
  let e' : (labelsDisc hL n).p.obj a ≅ CommAlgCat.of k K :=
    CommAlgCat.isoMk (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)
  obtain ⟨s⟩ := nonempty_firstFrames (isParallel_identity n) e'
  have ha' : ¬ VanishesAt (firstClass hL (isParallel_identity n)
      (crystalClass hL hJ'.obj_eq (alone (heckeColour.{u} n)))) ⟨a, s⟩ := fun h =>
    ha ((sheafClass_labelsDiscSheaf hL hv₀ hv hJ'.obj_eq).symm ▸ (vanishesAt_firstClass_iff hL).1 h)
  intro B x i t ht
  have hB : IsField B := by
    obtain ⟨θ, _, -⟩ := ht
    exact (CommAlgCat.algEquivOfIso (asIso θ)).symm.toMulEquiv.isField
      (e.toMulEquiv.isField (Field.toIsField K))
  have key : HasPoleLE (∑ j with (firstLabels hL (isParallel_identity n)).point j ⟨a, s⟩ =
      (firstLabels hL (isParallel_identity n)).point i ⟨a, s⟩, ν ⟨j⟩) (FDComod.coeffMap W f w) t :=
    fun {_ _} => IsMoveNear.of_isValueJoin (a := ⟨a, s⟩) hB hA
    (Q := fun m (V : FDComod.{u, u} k Hd) => HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (Module.Dual.eval ℤ Λ χ).toAddMonoidHom).comp Pd.torus) m V.toComod) HasWeightsLE.tensorObj hH
    (P := fun m => HasPoleLE m (FDComod.coeffMap W f w) t) (fun m V hV a ⟨e⟩ ha ht => by
      obtain ⟨v, hv, hv'⟩ := hR' V
      exact hasPoleLE_of_not_vanishesAt hH hHd hdual hη hS hψ hW hV hv' (F.obj_toFunctor V)
        (congrArg (mapHo S).obj hv) e ha ht f w) (fun i => hν ⟨i⟩) hJ' e' ha' ht
  rw [← finsum_mem_coe_finset, Finset.coe_filter_univ] at key
  exact fun {_ _} => key

end MainEquivalence

end
