import Canon.Lemmas.InfinityCat.RelativeAdjoint.LinearOfMates
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.GenericTranslation
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ArrowValues
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.NonzeroClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.TestOperations
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.PositionBounds
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.TranslationProducts
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.OneLabelFunctor
import Canon.Lemmas.SatakeTheory.Existence.StepTuples
import Canon.Lemmas.SatakeTheory.Values.ResolvedReduction

/-!
# Products of non-zero classes

Let the members of a half-twisted pair be bounded by positions.  Then the convolution of the pair
takes non-zero classes of the least degrees at the translations of two steps by dominant
cocharacters to a non-zero class.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1 and Lemma 5.3.6.

## Main results

* `SatakeTheory.ArrowValue.isNonzero_of_translations`: products of classes of a pair.
* `SatakeTheory.OneLabelFunctor.isNonzero_mul`: products of values of a monoidal functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat
  LanglandsStatement.FactorisationOperation LanglandsTheory LanglandsTheory.UnitAssociative
open LanglandsSpectral hiding localAlgebras
open LanglandsTheory.Translations (stepsOperation translationPoint translationChain translationHom
  isHecke_outputPart)
open LanglandsTheory.Hecke (outputPart toOutputPart RootedFibre forgetObj IsMapOver chainBase
  chainBase_existsUnique_factor)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

open LocalHecke

/-- The inert map to a step is the step alone. -/
theorem stepInert_eq_singleStep {p : ℕ} (i : Fin (p + 1)) :
    stepInert.{u} i = singleStep.{u + 1} i :=
  stepsHom_ext (fun _ => Option.ext fun (_ : Fin 1) =>
    ⟨fun h => output_selectSteps.2 ((stepInert_index_eq_some i).1 h).symm,
      fun h => (stepInert_index_eq_some i).2 (output_selectSteps.1 h).symm⟩)
    fun _ _ => iff_of_false (fun ⟨_, h⟩ => h) not_precedes_selectSteps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ)
  {P : OperationTest (chainOperation k H X) ⥤ RootedChainPoint.{u, u + 1} k H X}
  (m : Comma.fst (chainOperation k H X) (𝟭 _) ⋙ Comma.fst _ _ ⟶ P)
  {G : (nerve (OperationTest (chainOperation k H X)) : SSet.{u + 1}) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ localOperations k H X = smallNerveMap (Comma.snd _ _))
  (hα : G ≫ localAlgebras k H X = nerveMap (Comma.fst (chainOperation k H X) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))
  (hP : G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P)
  (hm : ∀ z, ∃ h : ((RootedChainPoint.toBase k H X).obj (P.obj z)).1 = z.right,
    ((RootedChainPoint.toBase k H X).map (m.app z)).1 = z.hom ≫ eqToHom h.symm)

include hG hα hP hm in
/-- **The move of a section at a test point whose chain goes to a translation chain** is slot
injective. -/
theorem isSlotInjective_move_test (hH : HopfAlgebra.IsReductive k H)
    {s : partPoints (spaceOperations k H X) pairSteps.{u + 1} ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X)
      (moduleFamilyProj k) pairSteps.{u + 1} s) (hbound : HasLeafBound T hs)
    (hu : IsUniversalValue hs
      (pushHom (π := FactorisationOperad.toFinPtd.{u + 1}) (σ := pairSteps.{u + 1}) (0 : Fin 1))
      (𝟙 _))
    (hhalf : IsHalfTwisted ((localHeckeSheaves k H X).δ 1 ⟨pairSteps.{u + 1}, s, hs⟩))
    {L : Type u} [Field L] [Algebra k L] [IsAlgClosed L]
    {x : testScheme (CommAlgCat.of k L) ⟶ X}
    (hx : ∀ x₀ : testScheme (CommAlgCat.of k k) ⟶ X,
      x ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.of k L))) ≫ x₀)
    {v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) : Type u)ˣ}
    (hv : Translations.IsCoordinate v) {l : Fin 2 → (Λ →+ ℤ)} (hl : T.IsDominant (∑ a, l a))
    {C : RootedChainPoint.{u, u + 1} k H X} (f₀ : C.chain ⟶ (translationChain T v l).1)
    [IsIso (ChainPoint.Hom.map f₀)]
    {g : (chainOperation k H X).obj ((ReducedTest.ofObject _).obj C) ⟶ stepsOperation 1}
    (hg : ChainPoint.Hom.operation f₀ = g)
    {c : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
    (hcG : G.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨_, _, g⟩) = c)
    (hc : (spaceOperations k H X).app _ c = ComposableArrows.mk₀
      ((SubOperation.toOperation pairSteps).obj (partAtLevel FactorisationOperad.toFinPtd _
        (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (0 : Fin 1)))) :
    ∀ i e, ∑ a, e a = -((∑ a, l a) T.twoRho) →
      IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
        (0 : Fin 1) c hc).map s)) i e := by
  have hL := (leftFibrations_chains (X := X) hH).1
  obtain ⟨R, xR, ϖ, vR, φ, w, hw, hR, hft, hdim, -, hxR, hgen, hvR, hcoord, hlift⟩ :=
    exists_genericTranslation T hH (Field.toIsField L) hx 1 fun _ : Unit => ∑ a, l a
  obtain ⟨gν, gl, hgν, hgl, hcomp⟩ := hcoord v hv
  let z := (ReducedTest.ofObject (RootedChainPoint.toBase k H X)).obj C
  let t₁ : OperationTest (chainOperation k H X) := ⟨z, _, g⟩
  let t₂ : OperationTest (chainOperation k H X) :=
    ⟨z, outputPart (stepsOperation 1), g ≫ toOutputPart (stepsOperation 1)⟩
  let f : t₁ ⟶ t₂ := ⟨𝟙 z, toOutputPart (stepsOperation 1), (chainOperation k H X).map_id_comp _⟩
  have hf : IsMapOver (RootedChainPoint.toBase k H X) (toOutputPart (stepsOperation 1)) (P.map f) :=
    isMapOver_test hG hα hP f rfl
  obtain ⟨h₁, h₂, _, hPf⟩ := id hf
  obtain ⟨_, hm₁⟩ := hm t₁
  let e₀ := asIso (ChainPoint.Hom.map f₀)
  obtain ⟨f₁, ⟨hf₁, -⟩, -⟩ := chainBase_existsUnique_factor f₀
    (RootedChainPoint.Hom.chain (m.app t₁))
    (Prod.mkHom (eqToHom h₁.symm)
      (e₀.inv ≫ ChainPoint.Hom.map (RootedChainPoint.Hom.chain (m.app t₁))))
    (Prod.ext ((congrArg (· ≫ eqToHom h₁.symm) hg).trans hm₁.symm) (e₀.hom_inv_id_assoc _))
  let f₂ : (translationChain T v l).1 ⟶ (P.obj t₂).chain :=
    f₁ ≫ (RootedChainPoint.Hom.chain (P.map f) :)
  let a₂ : CommAlgCat.of k L ⟶ (P.obj t₂).chain.algebra := ChainPoint.Hom.map f₂
  obtain ⟨χ, ⟨-, hχ⟩, -⟩ := chainBase_existsUnique_factor (translationHom T v l rfl) f₂
    (Prod.mkHom (eqToHom h₂.symm) a₂) (by
      refine Prod.ext (Eq.symm ?_) (Category.id_comp a₂)
      refine (congrArg₂ (· ≫ ·) (congrArg Prod.fst hf₁) (congrArg Prod.fst hPf)).trans ?_
      exact (eqToHom_trans_assoc h₁.symm h₁ _).trans (Category.id_comp _))
  let eA : (P.obj t₂).chain.algebra ≃ₐ[k] L := CommAlgCat.algEquivOfIso
    (eqToIso (algebra_test hG hα hP t₂) ≪≫ (resolvedReduction k).mapIso e₀ ≪≫
      resolvedReductionOfReduced (CommAlgCat.of k L))
  let _ : Field (P.obj t₂).chain.algebra := (eA.toMulEquiv.isField (Field.toIsField L)).toField
  have hsq : ∀ a : (P.obj t₂).chain.algebra, IsUnit a → IsSquare a := fun a _ => by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (eA a)
    exact ⟨eA.symm d, by rw [← map_mul, ← hd, AlgEquiv.symm_apply_apply]⟩
  obtain ⟨φz, hφz⟩ := hlift () (P.obj t₂) hsq (gν _ ≫ χ)
  let gc : (translationChain T vR l).1 ⟶ (translationChain T v l).1 := gl l
  let B : {R : CommDGAlgCat.{u} k // IsSemifree R} := resolvedObj k C.chain.algebra
  have hB : IsFieldAlgebra B := by
    let _ : Field C.chain.algebra :=
      ((CommAlgCat.algEquivOfIso e₀).toMulEquiv.isField (Field.toIsField L)).toField
    exact isFieldAlgebra_resolvedAlgebra (k := k) C.chain.algebra
  subst hcG
  let W : SSet.Edge (G.app (op ⦋0⦌) (ComposableArrows.mk₀ t₁))
    (G.app (op ⦋0⦌) (ComposableArrows.mk₀ t₂)) := (nerve.edgeMk f).map G
  refine isSlotInjective_move_of_translation_of_bound T hs hH hL hbound hu hhalf hdim hgen hvR hl
    rfl (w ()) (hw ()) hB _ _ hc W ?_ (P.map f) ?_ hf φz (gc ≫ f₁) ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hα (op ⦋1⦌)) _).trans ?_
    have hA : (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm C.chain.algebra) =
        algebraVertex B :=
      congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _) (ComposableArrows.ext₀ rfl)
    refine Eq.trans ?_ ((SSet.σ_naturality_apply (resolvedPoints k) 0 _).trans
      (congrArg ((DGAlgebra k).σ 0) hA))
    refine congrArg ((resolvedPoints k).app _) (Eq.trans ?_ (nerve.σ₀_mk₀_eq _).symm)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hP (op ⦋1⦌)) _).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · refine (congrArg (translationHom T vR l rfl ≫ ·) hφz).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ χ) (hcomp l _ rfl)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (gc ≫ ·) hχ).trans (Category.assoc _ _ _).symm)

include hα hP hm in
/-- **Products of non-zero classes at chains that go to a translation chain** are not zero. -/
theorem ArrowValue.isNonzero_of_translations (hH : HopfAlgebra.IsReductive k H)
    {A B : SheafHo (localOperations k H X) (localAlgebras k H X)}
    (hA : IsHalfTwisted (A.as.as : (localHeckeSheaves k H X) _⦋0⦌)) (φ : A ⟶ B)
    [hφ : (indexFunctor (correspondenceFamily.proj (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k))).IsStronglyCocartesian (convolveSteps 1) φ]
    {M : Fin 2 → SheafHo (localOperations k H X) (localAlgebras k H X)} (p : ∀ i, A ⟶ M i)
    (hp : ∀ i, (indexFunctor (correspondenceFamily.proj (localOperations k H X)
      (localAlgebras k H X) (moduleFamilyProj k))).IsStronglyCocartesian (singleStep i) (p i))
    {hM : ∀ i, ((M i).as.as : (localHeckeSheaves k H X) _⦋0⦌).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
    (hbound : ∀ i, HasPositionBound T (M i).as.as (hM i))
    {L : Type u} [Field L] [Algebra k L] [IsAlgClosed L]
    {x : testScheme (CommAlgCat.of k L) ⟶ X}
    (hx : ∀ x₀ : testScheme (CommAlgCat.of k k) ⟶ X,
      x ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.of k L))) ≫ x₀)
    {v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) : Type u)ˣ}
    (hv : Translations.IsCoordinate v)
    {l : Fin 2 → (Λ →+ ℤ)} (hl : T.IsDominant (∑ a, l a))
    {C : RootedChainPoint.{u, u + 1} k H X} (f₀ : C.chain ⟶ (translationChain T v l).1)
    [IsIso (ChainPoint.Hom.map f₀)]
    {g : (chainOperation k H X).obj ((ReducedTest.ofObject _).obj C) ⟶
      operationAt (convolveSteps 1) (0 : Fin 1)} (hg : ChainPoint.Hom.operation f₀ = g)
    {ξ : Fin 2 → ClassTuple k} {η : ClassTuple k} {e : Fin 2 → ℤ}
    (he : ∀ a p, ((ξ a).cls p).1 = e a) (hsum : ∑ a, e a = -((∑ a, l a) T.twoRho))
    (hξ : ∀ a, (ξ a).IsNonzero) (h : ArrowValue hG (convolveSteps 1) φ (0 : Fin 1) g ξ η) :
    η.IsNonzero := by
  have hQ : Quasicategory (localHeckeSheaves k H X) :=
    have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
    quasicategory_of_innerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))
  have : Quasicategory (correspondenceFamily (localOperations k H X) (localAlgebras k H X)
    (moduleFamilyProj k)) := hQ
  have huniv {A' B' : SheafHo (localOperations k H X) (localAlgebras k H X)} {q : ℕ}
      (f : steps.{u + 1} 2 ⟶ steps q) (ψ : A' ⟶ B')
      (hψ : (indexFunctor (correspondenceFamily.proj (localOperations k H X) (localAlgebras k H X)
        (moduleFamilyProj k))).IsStronglyCocartesian f ψ) {t ht}
      (h : IsRepresentedBy ψ ⟨ComposableArrows.mk₁ f, t, ht⟩) :
      IsUniversalLocalEdge k H X ⟨ComposableArrows.mk₁ f, t, ht⟩ := by
    obtain ⟨E, hE, rfl⟩ := h
    exact hE ▸ isUniversalLocalEdge_of_isCoCartesianEdge hH
      (SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian
        (isCoCartesianFibration_localHeckeSheaves hH) E f (he := hψ))
  obtain ⟨s, hs, hrep, hval⟩ := h
  have hu := huniv _ φ hφ hrep
  choose t ht hpt using fun i => exists_isRepresentedBy (f := singleStep i) (p i)
    (hφ := (hp i).toIsHomLift)
  have hsrc {q : ℕ} {f : steps.{u + 1} 2 ⟶ steps q}
      {B' : SheafHo (localOperations k H X) (localAlgebras k H X)} {ψ : A ⟶ B'} {t ht}
      (h : IsRepresentedBy ψ ⟨ComposableArrows.mk₁ f, t, ht⟩) :
      (localHeckeSheaves k H X).δ 1 ⟨ComposableArrows.mk₁ f, t, ht⟩ = A.as.as := by
    obtain ⟨E, hE, -⟩ := h
    exact hE ▸ E.src_eq
  have hleaf : HasLeafBound T hs := hasLeafBound_of_hasPositionBound hH
    (e := fun i => ⟨ComposableArrows.mk₁ (singleStep i), t i, ht i⟩)
    (fun i => congrArg ComposableArrows.mk₁ (stepInert_eq_singleStep i).symm)
    (fun i => (hsrc hrep).trans (hsrc (hpt i)).symm) (fun i => huniv _ (p i) (hp i) (hpt i))
    (M := fun i => (M i).as.as) (fun i => by
      obtain ⟨E, hE, -⟩ := hpt i
      exact hE ▸ E.tgt_eq) hbound
  refine hval.isNonzero hG hs (Fin.zero_le 1) hα (fun a _ => he a) (fun a _ => hξ a) rfl ?_ ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) _).trans ?_
    exact ComposableArrows.ext₀ rfl
  · have hle : (intervalPart (π := FactorisationOperad.toFinPtd) pairSteps.{u + 1} (i := 0)
        (j := 1) (Fin.zero_le 1) (0 : Fin 1)).leaves = Finset.univ :=
      Finset.eq_univ_of_forall fun _ => SubOperation.mem_leaves.2 rfl
    refine fun r e' h => isSlotInjective_move_test T m hG hα hP hm hH hs hleaf (hu (0 : Fin 1))
      (congrArg IsHalfTwisted (hsrc hrep) ▸ hA) hx hv hl f₀ hg rfl _ r e' (h.trans ?_)
    exact (Finset.sum_congr hle fun _ _ => rfl).trans hsum

include hα hP hm in
/-- **Products of non-zero classes of the values of a monoidal functor** over one label, at the
translations of two steps. -/
theorem OneLabelFunctor.isNonzero_mul {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞]
    (F : OneLabelFunctor 𝒞 (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))) (hH : HopfAlgebra.IsReductive k H) {U W : 𝒞}
    (hA : IsHalfTwisted (F.pair U W).as.as)
    (hbound : ∀ V hV, HasPositionBound T (F.toFunctor.obj V).as.as hV)
    {L : Type u} [Field L] [Algebra k L] [IsAlgClosed L]
    {x : testScheme (CommAlgCat.of k L) ⟶ X}
    (hx : ∀ x₀ : testScheme (CommAlgCat.of k k) ⟶ X,
      x ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.of k L))) ≫ x₀)
    {v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) : Type u)ˣ}
    (hv : Translations.IsCoordinate v) {l : Fin 2 → (Λ →+ ℤ)} (hl : T.IsDominant (∑ a, l a))
    {C : RootedChainPoint.{u, u + 1} k H X} (f₀ : C.chain ⟶ (translationChain T v l).1)
    [IsIso (ChainPoint.Hom.map f₀)]
    {g : (chainOperation k H X).obj ((ReducedTest.ofObject _).obj C) ⟶
      operationAt (convolveSteps 1) (0 : Fin 1)} (hg : ChainPoint.Hom.operation f₀ = g)
    {ξ : Fin 2 → ClassTuple k} {η : ClassTuple k}
    (he : ∀ a p, ((ξ a).cls p).1 = -(l a T.twoRho)) (hξ : ∀ a, (ξ a).IsNonzero)
    (h : ArrowValue hG (convolveSteps 1) (F.mul U W) (0 : Fin 1) g ξ η) : η.IsNonzero := by
  let p : ∀ i : Fin 2, (F.pair U W : SheafHo (localOperations k H X) (localAlgebras k H X)) ⟶
      F.toFunctor.obj (![U, W] i) := fun i => match i with
    | 0 => F.fst U W
    | 1 => F.snd U W
  have hp : ∀ i : Fin 2, (indexFunctor (correspondenceFamily.proj (localOperations k H X)
      (localAlgebras k H X) (moduleFamilyProj k))).IsStronglyCocartesian (singleStep i) (p i) :=
    Fin.forall_fin_two.2 ⟨firstSteps_one.{u + 1} ▸ F.isStronglyCocartesian_fst U W,
      lastSteps_one.{u + 1} ▸ F.isStronglyCocartesian_snd U W⟩
  have hM : ∀ V, (F.toFunctor.obj V).as.as.1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)) := fun V => by
    have := F.isHomLift_map (𝟙 V)
    have h := IsHomLift.domain_eq (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k
      H X) (automorphicPoints.toAlgebras k H X))) (𝟙 (steps 1)) (F.toFunctor.map (𝟙 V))
    exact nerveEquiv.injective h
  have hsum : ∑ a, -(l a T.twoRho) = -((∑ a, l a) T.twoRho) := by
    rw [Finset.sum_neg_distrib, AddMonoidHom.finsetSum_apply]
  exact ArrowValue.isNonzero_of_translations T m hG hα hP hm hH hA (F.mul U W)
    (hφ := F.isStronglyCocartesian_mul U W) p hp (fun _ => @hbound _ (hM _)) hx hv hl f₀ hg he hsum
    hξ h

end SatakeTheory
