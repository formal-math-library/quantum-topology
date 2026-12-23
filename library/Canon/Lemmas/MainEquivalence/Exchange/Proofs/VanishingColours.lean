import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.BoundedColours
import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.ChainBounds
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CarriedColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChainSheafClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NaturalArrow
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LiftedTuples
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingArrows
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.VanishingImages

/-!
# Colours and the vanishing of half-twisted crystals

A half-twisted crystal on bundles with a tuple of points vanishes on the bundles whose degrees have
given bounds. Then its values at a colour vanish on the bundles with smaller bounds, and the weights
of the representations of the colour say by how much the bounds decrease.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_zeroOver_of_isAction`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial SSet TensorProduct
open ClassicalLanglands CurveField DerivedGeometry HopfAlgebra InfinityCat LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement ModuleOperation SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel SatakeTheory.LocalHecke SatakeTheory.ModuleFibre
  SatakeTheory.Tori
open DerivedGeometry.Prestack hiding deRhamMap
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open SatakeTheory.OneLabel (ZeroOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {P Q : ClassicalPrestack k}

/-- Products vanish at a point if one of the factors does. -/
theorem vanishesAt_tensorObj {A B : sheafColours P.deRham} {a : P.obj}
    (h : VanishesAt (toSkeleton A) a ∨ VanishesAt (toSkeleton B) a) :
    VanishesAt (toSkeleton (A ⊗ B)) a := by
  have e := Fin.prod_univ_two ![toSkeleton A, toSkeleton B]
  rw [Skeleton.toSkeleton_tensorObj]
  exact e ▸ h.elim (fun h => VanishesAt.prod (i := (0 : Fin 2)) h)
    fun h => VanishesAt.prod (i := (1 : Fin 2)) h

/-- Pullbacks vanish at a point if the sheaf does at its image. -/
theorem vanishesAt_colourPullback (Φ : Q.toBasedCategory ⥤ᵇ P.toBasedCategory)
    {A : sheafColours P.deRham} {a : Q.obj} (h : VanishesAt (toSkeleton A) (Φ.obj a)) :
    VanishesAt (toSkeleton ((colourPullback (deRhamMap Φ)).obj A)) a :=
  toSkeleton_colourPullback (deRhamMap Φ) A ▸ (vanishesAt_pullbackClass_iff Φ).2 h

/-- Crystals that vanish over a set of points vanish at its points over fields. -/
theorem vanishesAt_of_zeroOver {O : Set P.obj} (hO : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    {M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (h : ZeroOver O (hoObj M)) {a : P.obj} (ha : a ∈ O)
    (hf : IsField (P.p.obj a)) :
    VanishesAt (toSkeleton ((toSheafColours P.deRham).obj (hoObj M))) a := by
  refine ⟨a, hf, ⟨𝟙 a⟩, fun N hN y ⟨f⟩ => ?_⟩
  obtain ⟨i⟩ := sheafClass_eq_iff.1 hN
  exact h.of_iso i.symm y (hO f ha)

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : IsReductive k H) {P : Pinning k H Λ} (hHd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  -- the bounds for the degrees
  {ι Y F : Type u} [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y} [D.P.IsReduced]
  {b : D.P.Base} {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i))
  (hD : D.torus = P.torus) (hb : P.toBorelTorus.positiveRoots = D.P.root '' {i | b.IsPos i})
  [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))

include hH hHd hdual hη hS hD hb hψ hδ

/-- **Colours change the bounds for the degrees by their weights**: a half-twisted crystal that
vanishes on the bundles with given bounds has values that vanish at smaller bounds. -/
theorem exists_forall_zeroOver_of_isAction :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, CellDatum.weightMatrix V i j * θ j) →
      ∀ {m s : ℕ} {e : Fin (m + 1) → Fin s} {U : Labels.{u} m → FDComod.{u, u} k Hd}
        {v : Labels.{u} m → SheafClasses BG}
        (_ : ∀ a, IsRepresentationClass η (degreeZero (U a)) (v a))
        {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
        (_ : sheafClass O = ∏ a, pullbackClass (entryValue X BG a) (v a))
        {p : b.support → Labels.{u} m → ℤ}
        (_ : ∀ i a, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
          (Module.Dual.eval ℤ Λ ((V i).weight 0)).toAddMonoidHom).comp Pd.torus) (p i a)
            (U a).toComod)
        {M N : Δ[0] ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))}
        (_ : ModuleFibre.IsAction χ hχ e
          (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.1.choose _)
          (M ≫ crystalsToFibre hG s) (N ≫ crystalsToFibre hG s))
        {θ' : b.support → ℤ}, (∀ i, θ i + ∑ a, p i a ≤ θ' i) →
        let B (θ : b.support → ℤ) := (prodFst (squareRootGerbe L)
          (pointsStack X (ULift.{u} (Fin s)))).obj ⁻¹' {y | ∀ i, (restriction C
            (SquareRootPoint.point y)).family.LineDegreeLE (V i).c δ (genus k F) (θ i)}
        ZeroOver (B θ') ((hoFunctor.map (halfTwistedProd L _).ι).toFunctor.obj
          (hoObj (yonedaEquiv M))) →
        ZeroOver (B θ) ((hoFunctor.map (halfTwistedProd L _).ι).toFunctor.obj
          (hoObj (yonedaEquiv N))) := by
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point.{u + 1}
  obtain ⟨N₀, h₀⟩ := CellDatum.exists_forall_lineDegreeLE_stepChain (C := C) hψ hH hD hb V hδ
  refine ⟨N₀, fun θ hθ m s e U v hv O hO p hp M N hMN θ' hθ' => ?_⟩
  intro B hM
  let ρ := mapOperation (colourAction.{u + 1} m e)
  have hρ : (actingInputs ρ).Subsingleton := fun a _ b _ => Subsingleton.elim (α := Fin 1) a b
  -- the arrow of the action
  obtain ⟨v₀, hv₀, hc₀⟩ := exists_labelsSection ((fibreMap S hS.1.choose _).app _
    ((fromSpreadSheaves X BG m).app _ O))
  have e₁ : SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.1.choose _ =
      SSet.const (X := Δ[0]) ((fibreMap S hS.1.choose _).app _
        ((fromSpreadSheaves X BG m).app _ O)) := by
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
  have hU := isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG
  obtain ⟨ε, hε⟩ := exists_naturalArrow_of_isAction hG hv₀ (leftFibrations_chains (X := X) hH).1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) hU hc₀
    ((congrArg (fun c => ModuleFibre.IsAction χ hχ e c _ _) e₁).mp hMN)
  have hb' := isUniversallyLeftAdjointable_labelsLast hG (hU (labelsChain.{u} e)
    (ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} s)))
  -- its source vanishes at the chains above the bundles of small degrees
  let T (θ : b.support → ℤ) : ObjectProperty (bunStack X (hopfGroup k H)).obj :=
    fun y => ∀ i, (restriction C y).family.LineDegreeLE (V i).c δ (genus k F) (θ i)
  have hT (θ) : (bunStack X (hopfGroup k H)).IsOpenPart (T θ) :=
    ClassicalPrestack.isOpenPart_iInf fun i => isOpenPart_cohomologyLE (V i).isComatrix _ _ C
  let q := (prodFst (squareRootGerbe L) (pointsStack X (ULift.{u} (Fin s)))).comp
    (squareRootGerbeProj L)
  refine zeroOver_of_vanishesAt hb' (exists_descended_rootedCurve hH hρ) ((hT θ).inverseImage q)
    (N := (halfTwistedProd L _).ι.app _ (yonedaEquiv N))
      (hε (hoObj (stdSimplex.objEquiv.symm (𝟙 _)))) fun a ha hTa => ?_
  refine vanishesAt_tensorObj (or_iff_not_imp_right.2 fun hK => ?_)
  refine vanishesAt_colourPullback (labelsFirst L e) (vanishesAt_of_zeroOver (O := B θ')
    (fun f h i => (hT θ').of_hom (q.map f) h i) hM ?_ (((labelsFirst L e).w_obj a).symm ▸ ha))
  let a' := (forgetCurveRoots L ρ).obj a
  let w := (curveTransport X (hopfGroup k H) (toLastPart ρ)).obj a'
  have hw : T θ (stepBundle w) := by
    refine (hT θ).of_hom (transportCut (toLastPart ρ) (GlobalCut.start _) a') ?_
    rw [start_lift_toLastPart]
    exact hTa
  have hr : _root_.IsReduced w.1.algebra := by
    have := IsField.isDomain (R := a'.1.algebra) ha
    exact (congrArg (fun R : CommAlgCat k => _root_.IsReduced R)
      ((curveTransport X (hopfGroup k H) (toLastPart ρ)).w_obj a')).mpr
        (inferInstanceAs (_root_.IsReduced a'.1.algebra))
  refine h₀ θ hθ hρ hr ⟨a', 𝟙 w⟩ ha hw (fun i (j : Fin s) => ∑ a with e a = j, p i ⟨a⟩)
    (fun i => hasPolesLE_of_hasWeightsLE hH hHd hdual hη hS hG hD hb (V i) hv hO (hp i) hc₀
      (fun _ => rfl) ha hK rfl) θ' fun i => ?_
  exact (congrArg (θ i + ·) ((finsum_reachedNode_colourAction fun _ => rfl).trans
    (Equiv.ulift.symm.sum_comp (p i)))).trans_le (hθ' i)

end SatakeTheory.MainEquivalence

end
