import Canon.Lemmas.MainEquivalence.Commutators.ModuleMaps
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeModules
import Canon.Lemmas.MainEquivalence.Commutators.RelabelledActions
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.VanishingColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointModules
import Canon.Lemmas.MainEquivalence.Hecke.ValueActions
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.VanishingProducts

/-!
# Values of colours on modules whose labels change, and the vanishing of crystals

A half-twisted crystal on bundles with a tuple of points is a module with labels, and its pullback
to more labels is the transport of this module.  So the value of a colour on the module, at labels
to which those of the module go, is the value of the colour on the pullback.  It vanishes on the
bundles whose degrees have bounds that are smaller than those of the module by the weights of the
colour.

## Main results

* `SatakeTheory.MainEquivalence.exists_isStronglyCocartesian_labelPullback`: pullbacks to more labels.
* `SatakeTheory.MainEquivalence.exists_forall_vanishing_of_moduleAction`: values of colours vanish.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial SSet TensorProduct CurveField
  DerivedGeometry HopfAlgebra InfinityCat LanglandsTheory LanglandsSpectral LanglandsStatement
  SatakeTheory.CoarseFunctor _root_.MainEquivalence
open ClassicalLanglands hiding fibre
open DerivedGeometry.Prestack (QCoh SheafClasses isStableCategory_qcoh sheafClass pullbackClass)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open SatakeTheory.ModuleFibre (crystalsToFibre labelPullback labelPullback_ι relabelModule)
open SatakeTheory.OneLabel (ZeroOver)
open SatakeTheory.Tori (entryValue)

namespace SatakeTheory.MainEquivalence

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Pullbacks to more labels** vanish where the crystals do. -/
theorem vanishing_labelPullback {s t : ℕ} (l : Fin s → Fin t)
    {U : ObjectProperty (bunStack X (hopfGroup k H)).obj}
    {M : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))}
    (hM : vanishingHalfTwistedProd L U _ M) : vanishingHalfTwistedProd L U _
      ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) (labelPullback L l)).obj M) := by
  have e := congrArg (fun F => F.obj M) ((StableHomotopy.map_comp
    (hC := isStableCategory_halfTwistedProd L _) (hD := isStableCategory_halfTwistedProd L _)
      (hE := isStableCategory_qcoh _) _ _).symm.trans
      ((congrArg (StableHomotopy.map _ (isStableCategory_qcoh _)) (labelPullback_ι L l)).trans
        (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _)))
  have h := (zeroOver_pullback_iff
    (G := ModuleFibre.relabel L fun i : ULift.{u} (Fin s) => ULift.up.{u} (l i.down))
    (O := {y | U (SquareRootPoint.point (L := L) (ClassicalPrestack.FiberProductPoint.fst y))})
    (N := (ofHalfTwistedProd L _).obj M)).2 fun y hy => hM y hy.1
  exact (congrArg (ZeroOver _) e).mpr h

end

section Crystals

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hL hA

/-- **Isomorphisms of modules with labels** come from isomorphisms of crystals. -/
theorem nonempty_iso_of_labelledModules {n : ℕ}
    {M N : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n)))}
    (f : (labelledModules (hχ := hχ) hS hG n).obj M ≅ (labelledModules hS hG n).obj N)
    (hf : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
      (𝟙 (PlainOperator.moduleObject.{u + 1} n)) f.hom) : Nonempty (M ≅ N) := by
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)).1
  have := quasicategory_of_innerFibration (plainProj (satakeFamily.proj hχ S))
  have h₁ : (mapHo (labelledCrystals (hχ := hχ) hS hG n)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_labelledCrystals hS hG n)
  have h₂ := isEquivalence_fibreToFiber (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))
  let F := mapHo (labelledCrystals (hχ := hχ) hS hG n) ⋙ fibreToFiber
    (plainProj (satakeFamily.proj hχ S)) (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))
  have hf' := IsHomLift.lift_id_inv (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (PlainOperator.moduleObject.{u + 1} n) f
  have : F.IsEquivalence := Functor.isEquivalence_trans _ _
  exact ⟨F.preimageIso ⟨⟨f.hom, hf⟩, ⟨f.inv, hf'⟩, Functor.Fiber.hom_ext f.hom_inv_id,
    Functor.Fiber.hom_ext f.inv_hom_id⟩⟩

/-- **Pullbacks of crystals to more labels** are transports of modules. -/
theorem exists_isStronglyCocartesian_labelPullback {s t : ℕ} {l : Fin s → Fin t}
    {f : PlainOperator.moduleObject.{u + 1} s ⟶ PlainOperator.moduleObject t}
    (hf : HeckeActionOperad.Hom.label (PlainOperator.toHecke.map f) = l)
    (M : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))) :
    ∃ a : (labelledModules (hχ := hχ) hS hG s).obj M ⟶ (labelledModules hS hG t).obj
        ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
          (isStableCategory_halfTwistedProd L _) (labelPullback L l)).obj M),
      (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsStronglyCocartesian f a := by
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
  have := hq.1
  have := quasicategory_fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} t))
  obtain ⟨ψ, hψ⟩ := exists_carries hq f (𝟙 _)
  have h := ((hψ.precomp (labelledCrystals hS hG s)).of_target
    (areNaturallyEquivalent_labelPullback hS hG hL hA hf hψ).symm).exists_natTrans_ι hq.1
  have e₁ : mapHo ((labelledCrystals hS hG s ≫ 𝟙 _) ≫ (fibre _ _).ι) =
      labelledModules hS hG s := congrArg (fun i => mapHo (i ≫ _)) (Category.comp_id _)
  have e₂ : mapHo ((labelPullback L l ≫ labelledCrystals hS hG t) ≫ (fibre _ _).ι) =
      StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) (labelPullback L l) ⋙ labelledModules hS hG t :=
    (congrArg mapHo (Category.assoc _ _ _)).trans (mapHo_comp _ _)
  rw [e₁, e₂] at h
  exact ⟨_, h.choose_spec M⟩

end Crystals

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

/-- **Values of colours on modules whose labels change** vanish on the bundles whose bounds are
smaller by the weights of the colour. -/
theorem exists_forall_vanishing_of_moduleAction :
    ∃ N₀ : ℚ, ∀ θ : b.support → ℤ, (∀ i, N₀ ≤ ∑ j, CellDatum.weightMatrix V i j * θ j) →
      ∀ {m s : ℕ} {l : Fin s → Fin (m + 1)} {U : Labels.{u} m → FDComod.{u, u} k Hd}
        {v : Labels.{u} m → SheafClasses BG}
        (_ : ∀ a, IsRepresentationClass η (degreeZero (U a)) (v a))
        {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
        (_ : sheafClass O = ∏ a, pullbackClass (entryValue X BG a) (v a))
        {p : b.support → Labels.{u} m → ℤ}
        (_ : ∀ i a, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
          (Module.Dual.eval ℤ Λ ((V i).weight 0)).toAddMonoidHom).comp Pd.torus) (p i a)
            (U a).toComod)
        {M : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))}
        {N : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin (m + 1))))}
        (_ : ModuleAction (indexFunctor (representationFamily.proj X BG))
          (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)) id
          l ((mapHo (fromSpreadSheaves X BG m ≫ (fibre _ _).ι)).obj (hoObj O))
          ((labelledModules hS.1 hG s).obj M) ((labelledModules hS.1 hG (m + 1)).obj N))
        {θ' : b.support → ℤ}, (∀ i, θ i + ∑ a, p i a ≤ θ' i) →
        let B (θ : b.support → ℤ) : ObjectProperty (bunStack X (hopfGroup k H)).obj :=
          fun y => ∀ i, (restriction C y).family.LineDegreeLE (V i).c δ (genus k F) (θ i)
        vanishingHalfTwistedProd L (B θ') _ M → vanishingHalfTwistedProd L (B θ) _ N := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨N₀, h₀⟩ := exists_forall_zeroOver_of_isAction hH hHd hdual hη hS hG V hD hb hψ hδ
  refine ⟨N₀, fun θ hθ m s l U v hv O hO p hp M N E θ' hθ' => ?_⟩
  intro B hM
  obtain ⟨a, ha⟩ := exists_isSheafAction hS.1 hG hL hA O
  obtain ⟨w⟩ := exists_colourValues_of_isSheafAction hH ha
  have hc := isColouring_satakeFamily hχ hS.1 hG hL hA
  obtain ⟨r, hr⟩ := exists_isStronglyCocartesian_labelPullback hS.1 hG hL hA
    (f := relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ l) (l := l) rfl M
  obtain ⟨E₁, -⟩ := E.exists_relabel hc rfl hr
  have hV := E.isHomLift_colour
  obtain ⟨j, hj, -⟩ := ModuleAction.exists_iso_isMap (E := E₁) (E' := w.action _) hc
    (v := Iso.refl _) (IsHomLift.id (IsHomLift.codomain_eq
      (indexFunctor (representationFamily.proj X BG)) (𝟙 (RanTuples.wholeObj m)) E.colour.hom))
    (n := (labelledModules hS.1 hG (m + 1)).mapIso (Iso.refl _))
    (isHomLift_labelledModules hS.1 hG (𝟙 _))
  obtain ⟨i⟩ := nonempty_iso_of_labelledModules hS.1 hG hL hA j hj
  -- the value on the pullback vanishes
  have hM' := vanishing_labelPullback l hM
  let x := ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
    (isStableCategory_halfTwistedProd L _) (labelPullback L l)).obj M).as.as
  let f : Δ[0] ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) :=
    SSet.yonedaEquiv.symm x
  have hx : SSet.yonedaEquiv f = x := SSet.yonedaEquiv.apply_symm_apply _
  let A := fromSpreadSheaves X BG m ≫ fibreMap S hS.1.choose _
  have ha : ModuleFibre.IsAction χ hχ id (SSet.const O ≫ A) (crystalsToFibre hG (m + 1))
    (a ≫ crystalsToFibre hG (m + 1)) := ha
  have e : f ≫ SSet.const O ≫ A = SSet.const O ≫ A :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A) (SSet.comp_const _ _))
  have h := h₀ θ hθ hv hO hp ((congrArg₂
    (fun c N => ModuleFibre.IsAction χ hχ id c (f ≫ crystalsToFibre hG (m + 1)) N) e
      (Category.assoc f a (crystalsToFibre hG (m + 1))).symm).mp (ha.precomp f)) hθ' (hx.symm ▸ hM')
  rw [SSet.yonedaEquiv_comp, hx] at h
  exact h.of_iso ((ofHalfTwistedProd L _).mapIso i.symm)

end SatakeTheory.MainEquivalence

end
