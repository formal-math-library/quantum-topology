import Canon.Lemmas.LanglandsSpectral.HK.Segal.CompositeNodes
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveAdjoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurvePoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurvePulledMaps
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LeafVanishing

/-!
# Hecke actions of one colour along an isogeny

Let `G₁ ⟶ G₂` be an isogeny, and let one colour of `G₂` act on a crystal on its bundles.  When the
colour vanishes at the chains on discs over fields that do not lift to `G₁`, the product of colour
and crystal vanishes at the chains on the curve that have a lift of their last bundle but do not
lift themselves.  So the value of the action pulls back to the value for `G₁`.

## Main results

* `MainEquivalence.vanishesAt_liftsInclusion`: the product vanishes.
* `MainEquivalence.isUniversalValue_pullback_module`: the value pulls back.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry SSet
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.HeckeKernel SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.LocalHecke (localFibre colourIdentity)

noncomputable section

namespace MainEquivalence

/-- The inputs below an action of one colour. -/
theorem inputsBelow_eq_actingInputs {ρ : ModuleOperation.{u + 1}}
    (hρ : (actingInputs ρ).Subsingleton) {a : Fin ρ.src.points.index.card} (ha : a ∈ actingInputs ρ)
    {b : Fin (toFinPtd.obj ρ.src).card} (hb : b = algebraEmbedding.toFun _ a)
    {o : ρ.toOperationObj ⟶ (⟨ρ.src, ρ.src, 𝟙 ρ.src, b⟩ : HeckeOperation.{u})}
    (ho : o.pre = 𝟙 ρ.src) {ρ' : ModuleOperation.{u + 1}} {κ' : ColourOperation.{u + 1}}
    (q : CrossMap ρ' κ') (h₁ : ρ' = ρ) (h₂ : κ'.whole = ⟨ρ.src, ρ.src, 𝟙 ρ.src, b⟩) (hq : q ≍ o) :
    q.inputsBelow = actingInputs ρ' := by
  subst h₁ hb
  obtain rfl : κ' = ⟨ρ'.src, ρ'.src, 𝟙 ρ'.src, a⟩ := colourOperation_eq_of_whole h₂
  obtain rfl := eq_of_heq hq
  refine Set.Subset.antisymm q.inputsBelow_subset fun x hx => ?_
  obtain rfl := hρ hx ha
  exact ⟨ha.2, x, congrArg (fun g => g.points.index x) ho, rfl⟩

/-- A map followed by one over an identity lies over the same map. -/
theorem fst_map_comp_heq {B K C : Type*} [Category* B] [Category* K] [Category* C]
    {p : C ⥤ B × K} {x y y' z : C} {t : x ⟶ y} {e : y = y'} {g : y' ⟶ z} {ρ σ : B} {o : ρ ⟶ σ}
    {e' : (p.obj y').1 = (p.obj z).1} (ht : (p.map t).1 ≍ o) (hg : (p.map g).1 = eqToHom e') :
    (p.map (t ≫ eqToHom e ≫ g)).1 ≍ o := by
  subst e
  have h : (p.map (t ≫ eqToHom rfl ≫ g)).1 = (p.map t).1 ≫ eqToHom e' := by
    rw [eqToHom_refl, Category.id_comp, p.map_comp, prod_comp_fst, hg]
  exact (heq_of_eq h).trans ((comp_eqToHom_heq _ e').trans ht)

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) (h : IsIsogeny P₁ P₂ φ f)
  (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (hφ : DetTransfer.{u, u + 1} φ)
  {χ : RatioFamily.{u, u + 1} L₂} (hχ : IsDetRatio χ)
  (hG₂ : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))

include h hH₁ hH₂ in
/-- **The disc of a chain that does not lift does not lift.** -/
theorem mem_pointsOff_localFibreMap {ρ : ModuleOperation.{u + 1}}
    (hρ : (actingInputs ρ).Subsingleton) {b : (curveLifts i (toLastPart ρ)).obj}
    (hb : b ∈ pointsOff (toCurveLifts i (toLastPart ρ)))
    {a : Fin ρ.src.points.index.card} (ha : a ∈ actingInputs ρ)
    {a' : Fin (toFinPtd.obj ρ.src).card} (ha' : a' = algebraEmbedding.toFun _ a)
    {o : ρ.toOperationObj ⟶ (⟨ρ.src, ρ.src, 𝟙 ρ.src, a'⟩ : HeckeOperation.{u})}
    (ho : o.pre = 𝟙 ρ.src) {D : (localFibre hL₂ (colourIdentity ρ.src.points a)).obj}
    (hD : (transportObj (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG₂) o
        ((SatakeTheory.ModuleFibre.chainInclusion hG₂ ρ).obj b.fst)).1 =
      ((colourChains χ hχ (exists_isHomLift_of_leftFibrations hG₂)
        (existsUnique_factor_of_leftFibrations hG₂) (exists_isHomLift_of_leftFibrations hL₂)
        (existsUnique_factor_of_leftFibrations hL₂) ⟨ρ.src, ρ.src, 𝟙 ρ.src, a⟩).obj D).1) :
    D ∈ pointsOff (localFibreMap hφ hL₁ hL₂ (colourIdentity ρ.src.points a)) := by
  intro F hF
  refine ⟨fun g => ?_⟩
  let p := HeckeChain.toBase χ hχ
  let x := (SatakeTheory.ModuleFibre.chainInclusion hG₂ ρ).obj b.fst
  let κ : ColourOperation.{u + 1} := ⟨ρ.src, ρ.src, 𝟙 ρ.src, a⟩
  let E := colourChains χ hχ (exists_isHomLift_of_leftFibrations hG₂)
    (existsUnique_factor_of_leftFibrations hG₂) (exists_isHomLift_of_leftFibrations hL₂)
    (existsUnique_factor_of_leftFibrations hL₂) κ
  let m := transportHom p (exists_isHomLift_of_leftFibrations hG₂) o x ≫ eqToHom hD ≫ (E.map g).1
  have hm : (p.map m).1 ≍ o := by
    refine fst_map_comp_heq ?_ (fiber_map_fst p (E.map g))
    exact (heq_of_eq (congrArg Prod.fst (map_transportHom p _ o x))).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  exact not_mem_pointsOff_toCurveLifts_of_cross i h hH₁ hH₂ hφ hρ b (F := ⟨κ, F.1, F.2⟩) hF m
    (inputsBelow_eq_actingInputs hρ ha ha' ho _ b.fst.2 (by subst ha'; rfl) hm) hb

/-- The colours that act are inputs of the module. -/
theorem exists_leaf_eq {Y Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} {a : Fin Y.points.index.card}
    (ha : (f.act a).isSome) :
    ∃ j, (startPart (π := toFinPtd) (σ := ComposableArrows.mk₁ f)
      (modulePosition Z)).leaves.orderEmbOfFin rfl j = algebraEmbedding.toFun Y a :=
  (Set.ext_iff.1 (Finset.range_orderEmbOfFin _ rfl) _).2 (Finset.mem_coe.2
    (InfinityCat.SubOperation.mem_leaves.2 (positionsMap_of_isSome f ha)))

section Values

open Simplicial Opposite Limits InfinityCat SatakeTheory

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
    (automorphicPoints.toAlgebras k H₂ X))]
  (hG₁ : leftFibrations (nerveMap
    (HeckeChain.toBase (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ))))
  {Y Z : HeckeActionOperad.{u + 1}} {g : Y ⟶ Z}
  {s : partPoints (globalOperations χ hχ) (ComposableArrows.mk₁ g) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
    (ComposableArrows.mk₁ g) s)
  {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
    (automorphicPoints.toAlgebras k H₂ X)) (nerveEquiv.symm Y.points) : SSet.{u + 1}) _⦋0⦌}
  (hx : (globalHeckeSheaves.keepColours χ hχ).app _
    ((globalHeckeSheaves χ hχ).δ 1 ⟨ComposableArrows.mk₁ g, s, hs⟩) = x.1)
  (hV : ∀ a, IsZeroAtFields (pointsOff (localFibreMap hφ hL₁ hL₂ (colourIdentity Y.points a)))
    ((SatakeTheory.LocalHecke.colourCrystal hL₂ hH₂ Y.points a).app _ x))
  (hρ : (actingInputs ⟨Y, Z, g⟩).Subsingleton)

include h hH₁ hx hV hρ in
/-- **The product of the values at the inputs vanishes** at the chains that do not lift. -/
theorem vanishesAt_liftsInclusion
    {M : (Prestack.QCoh (heckeLifts (heckeChainFunctor_toBase hφ i hχ) hG₁ hG₂
      (ModuleOperation.toOperation.map (toLastPart ⟨Y, Z, g⟩))).deRham : SSet.{u + 1}) _⦋0⦌}
    {v : (sectionsFunctor (moduleFamilyProj k) _ (heckePath (τ := ComposableArrows.mk₁ g)
        (heckeChainFunctor_toBase hφ i hχ) hG₁ hG₂ (modulePosition Z)).source_base).obj
      (valueObj hs (startPart (π := toFinPtd) (σ := ComposableArrows.mk₁ g)
        (modulePosition Z))) ⟶ ((toSheafColours _).obj (hoObj M)).1}
    (hv : Operators.IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) v)
    (hv' : (sectionsIndex (moduleFamilyProj k) _).IsHomLift
      ((SubOperation.toFinPtd (ComposableArrows.mk₁ g)).map
        (pushHom (π := toFinPtd) (σ := ComposableArrows.mk₁ g)
          (modulePosition Z)) ≫ eqToHom (toFinPtd_endPart (π := toFinPtd)
            (σ := ComposableArrows.mk₁ g) (modulePosition Z))) v)
    {b : (curveLifts i (toLastPart ⟨Y, Z, g⟩)).obj}
    (hb : b ∈ pointsOff (toCurveLifts i (toLastPart ⟨Y, Z, g⟩)))
    (hb' : IsField ((curveLifts i (toLastPart ⟨Y, Z, g⟩)).p.obj b)) :
    VanishesAt (Prestack.sheafClass M)
      ((liftsInclusion i hχ hG₂ (toLastPart ⟨Y, Z, g⟩) hφ hG₁).obj b) := by
  rcases (actingInputs ⟨Y, Z, g⟩).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · exact absurd hb (not_mem_pointsOff_toCurveLifts i he b hb'.nontrivial)
  obtain ⟨j, hj⟩ := exists_leaf_eq (f := g) ha.1
  refine vanishesAt_of_leafCrystal (exists_isHomLift_of_leftFibrations hG₂)
    (existsUnique_factor_of_leftFibrations hG₂) (isPullback_globalChains χ hχ)
    (ModuleFibre.leftFibrations_globalPoints hG₂) hs (π := toFinPtd)
    (σ := ComposableArrows.mk₁ g) (modulePosition Z) j
    ((toImage _ _).comp (ClassicalPrestack.fiberProductFst _ _)) hv hv' ?_
  refine vanishesAt_leafCrystal hχ hG₂ hL₂ hH₂ hs (modulePosition Z) j hj hx fun D hD => ?_
  refine isZeroAtFields_iff_vanishesAt.1 (hV a) D (mem_pointsOff_localFibreMap i h hH₁ hH₂ hφ hχ
    hG₂ hL₁ hL₂ hρ hb ha hj rfl hD) ?_
  have e : (curveLifts i (toLastPart ⟨Y, Z, g⟩)).p.obj b =
      (localFibre hL₂ (colourIdentity Y.points a)).p.obj D :=
    (transportObj_snd (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG₂) _ _).trans
      (congrArg (fun c => ((HeckeChain.toBase χ hχ).obj c).2) hD)
  exact e ▸ hb'

include h hH₁ hx hV hρ in
/-- **Maps out of this product** on chains of Hecke actions with a lift of their last bundle are
those of the pullback. -/
theorem bijective_sheafPullback_toHeckeLifts_of_colours
    {M N : Prestack.qcohHo.obj (op (heckeLifts (heckeChainFunctor_toBase hφ i hχ) hG₁ hG₂
      (ModuleOperation.toOperation.map (toLastPart ⟨Y, Z, g⟩))).deRham)}
    {v : (sectionsFunctor (moduleFamilyProj k) _ (heckePath (τ := ComposableArrows.mk₁ g)
        (heckeChainFunctor_toBase hφ i hχ) hG₁ hG₂ (modulePosition Z)).source_base).obj
      (valueObj hs (startPart (π := toFinPtd) (σ := ComposableArrows.mk₁ g)
        (modulePosition Z))) ⟶ ((toSheafColours _).obj M).1}
    (hv : Operators.IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) v)
    (hv' : (sectionsIndex (moduleFamilyProj k) _).IsHomLift
      ((SubOperation.toFinPtd (ComposableArrows.mk₁ g)).map
        (pushHom (π := toFinPtd) (σ := ComposableArrows.mk₁ g)
          (modulePosition Z)) ≫ eqToHom (toFinPtd_endPart (π := toFinPtd)
            (σ := ComposableArrows.mk₁ g) (modulePosition Z))) v) :
    Function.Bijective ((Prestack.sheafPullback (deRhamMap (toHeckeLifts
      (heckeChainFunctor_toBase hφ i hχ) hG₁ hG₂
        (ModuleOperation.toOperation.map (toLastPart ⟨Y, Z, g⟩))))).map : (M ⟶ N) → _) := by
  refine bijective_sheafPullback_toHeckeLifts i hχ hG₂ _ hφ hG₁ ?_
  have hff := bijective_toCurveLifts_map (ρ := ⟨Y, Z, g⟩) i h hH₁ hH₂
  have hΦ := isUniversallyLeftAdjointable_toCurveLifts (ρ := ⟨Y, Z, g⟩) i h hH₁ hH₂
  have hP := isSeenAtFields_curveLifts_toLastPart i hH₁ hH₂ ⟨Y, Z, g⟩
  refine bijective_hoPullback_map_of_pointsOff hff hΦ hP ?_
  refine mem_zeroCrystals_pointsOff_of_fields hff hΦ hP ?_
  refine isZeroAtFields_iff_vanishesAt.2 fun b hb hb' => ?_
  have hM := vanishesAt_liftsInclusion i h hH₁ hH₂ hφ hχ hG₂ hL₁ hL₂ hG₁ hs hx hV hρ
    (M := M.as.as) hv hv' hb hb'
  have hM' := (vanishesAt_pullbackClass_iff _).2 hM
  exact (congrArg (VanishesAt · b) (Prestack.pullbackClass_sheafClass _ _)).mp hM'

include h hH₁ hx hV hρ hG₁ hG₂ hL₁ in
/-- **Universal values at the module pull back along an isogeny** if the colours vanish at the
chains on discs that do not lift. -/
theorem isUniversalValue_pullback_module
    (he : IsUniversalValue hs (LanglandsTheory.pushHom (π := toFinPtd)
      (σ := ComposableArrows.mk₁ g) (modulePosition Z)) (𝟙 _)) :
    IsUniversalValue ((globalHeckePullback (heckeChainFunctor_toBase hφ i hχ)).app (op ⦋1⦌)
      ⟨ComposableArrows.mk₁ g, s, hs⟩).2.2 (LanglandsTheory.pushHom (π := toFinPtd)
        (σ := ((globalHeckePullback (heckeChainFunctor_toBase hφ i hχ)).app (op ⦋1⦌)
          ⟨ComposableArrows.mk₁ g, s, hs⟩).1) (modulePosition Z)) (𝟙 _) := by
  refine isUniversalValue_globalHeckePullback (heckeChainFunctor_toBase hφ i hχ) hG₁ hG₂
    (hs := hs) (c := modulePosition Z)
    (isUniversallyLeftAdjointable_push_of_reductive hH₂ χ hχ hG₂ (ComposableArrows.mk₁ g)
      (modulePosition Z)) he fun M N v hv hv' => ?_
  refine bijective_map_of_natIso ?_ (bijective_sheafPullback_toHeckeLifts_of_colours i h hH₁ hH₂ hφ
    hχ hG₂ hL₁ hL₂ hG₁ hs hx hV hρ (M := M) (N := N) (v := v) hv hv')
  exact eqToIso rfl

end Values

end MainEquivalence

end
