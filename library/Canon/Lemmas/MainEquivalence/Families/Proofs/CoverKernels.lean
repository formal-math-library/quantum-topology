import Canon.Lemmas.MainEquivalence.Families.Proofs.BesideModules
import Canon.Lemmas.MainEquivalence.Families.Proofs.ComponentPositions
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverModules
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverTuples
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverUniversal
import Canon.Lemmas.MainEquivalence.Families.Proofs.LabelPositions
import Canon.Lemmas.MainEquivalence.Families.Proofs.PulledTuples

/-!
# The kernel of a colour that acts over a cover

A Hecke colour acts on a crystal on bundles.  On pairs of bundles over a cover with labelled points
this is a universal map from the product of the crystal on the first bundle with a kernel to the
value on the second bundle.  The permutations of the labels act on all of this.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_firstBundles`: the crystal on the first bundles.
* `SatakeTheory.MainEquivalence.exists_coverKernel`: the kernel.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd deRhamMap)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel LanglandsTheory.Hecke
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.HeckeActionOperad (positionsMap toFinPtd)
open ModuleOperation (modulePosition)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ}
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {w : U ⟶ X} [Mono (lift w p)]
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  {hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op)}
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ≅ U'}
  {hd : d.hom ≫ lift (q ≫ w) p' = graphsComplementι _}
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hφ : ∀ σ, (b σ).comp φ = φ}
  {hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)}
  {hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ}
  {E : Deck.BaseImages (coverChains χ hχ hq d.hom hd hb hφ hz)}

variable {𝒳 : SSet.{u + 1}} {α : 𝒳 ⟶ nerve HeckeActionOperad.{u + 1}}
  {A : Deck.ActedOver (indexFunctor α) fun σ : Equiv.Perm (Fin (n + 1)) =>
    permuteBeside.{u + 1} σ⁻¹}
  {B : Deck.ActedOver (indexFunctor α) fun σ : Equiv.Perm (Fin (n + 1)) =>
    permuteModule.{u + 1} σ⁻¹}
  {j : 𝒳 ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = α)
  (hα : IsCoCartesianFibration α)

/-- The crystal on the first bundles of the pairs. -/
@[reducible] def firstBundles (F : sheafColours (squareRootGerbe L).deRham) :
    ActedSheaf (deRhamMap_moveFirst_comp hb hφ (pairsToBase (p := p) (v := w) L)) :=
  ActedSheaf.ofBase (fun σ => deRhamMap_moveFirst_snd (pairsToBase L) (hφ σ))
    ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
      ((colourPullback (deRhamMap (rootOver L))).obj F))

/-- **The module beside the colour** is the crystal on the first bundles. -/
theorem exists_iso_firstBundles
    (h₀ : (startMarks n).IsReadAt (coverAction hp E)
      (deRhamMap ((coverFirst L φ).comp (coverTuple L φ z))))
    {F : sheafColours (squareRootGerbe L).deRham}
    {iF : (ActedSheaf.values (ActedSheaf.ofBundles (n + 1) F)).obj ≅
      (ModuleSlots.tuple hj hα (startMarks n).permuted A).obj}
    (hiF : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) iF.hom)
    (hiF' : (ActedSheaf.values (ActedSheaf.ofBundles (n + 1) F)).IsEquivariant _ iF.hom) :
    ∃ i : ((coverAction hp E).component (x := LabelParts.module n) hj hα
        (deRhamMap_moveFirst_comp hb hφ (pairsToBase L)) A).obj ≅
          (ActedSheaf.values (firstBundles (p := p) (w := w) (hb := hb) (hφ := hφ) F)).obj,
      (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        ((coverAction hp E).component (x := LabelParts.module n) hj hα
          (deRhamMap_moveFirst_comp hb hφ (pairsToBase L)) A).IsEquivariant _ i.hom := by
  let t₀ := deRhamMap ((coverFirst (p := p) (v := w) L φ).comp (coverTuple L φ z))
  have ht₀ (σ) : deRhamMap (moveFirst (pairsToBase (p := p) (v := w) L) (hφ σ)) ≫ t₀ =
      t₀ ≫ ModuleSlots.permutePoints (n + 1) L σ := by
    have h₁ : t₀ = deRhamMap (coverFirst (p := p) (v := w) L φ) ≫ deRhamMap (coverTuple L φ z) :=
      (LanglandsTheory.deRhamMap_comp_eq _ _).symm
    rw [h₁, ← Category.assoc, deRhamMap_moveFirst_coverFirst, Category.assoc,
      moveFirst_coverTuple hz, Category.assoc]
  have h₁ := h₀.isEquivariant_component hj hα
    (hs := deRhamMap_moveFirst_comp hb hφ (pairsToBase (p := p) (v := w) L)) ht₀ A
  refine exists_iso_ofBase ht₀ _ _ h₁ hiF hiF' ?_
  have h₂ := Functor.congr_obj (colourPullback_of_comp (coverFirst_bundlePart (p := p) (w := w)
    (φ := φ) (z := z) (L := L))) F
  exact h₂.trans (Functor.congr_obj ((colourPullback_comp rfl).trans
    (congrArg (· ⋙ _) (colourPullback_comp rfl))) F)

/-- **The kernel of the action of a colour** on pairs over a cover. -/
theorem exists_coverKernel [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hu : ∀ e, IsCoCartesianEdge α e → IsUniversalGlobalEdge χ hχ (j.app _ e))
    (h₀ : (startMarks n).IsReadAt (coverAction hp E)
      (deRhamMap ((coverFirst L φ).comp (coverTuple L φ z))))
    (h₁ : ∀ {I : Type (u + 1)} [Category.{0} I]
        (T : I ⥤ Operation (Deck.functor (labelsAction n) ⋙ toFinPtd))
        (hT : ∀ i, IsPlaced Ends.isInitial Ends.isTerminal positionMap_labelsAction
          (finish _) (Deck.toBase (T.obj i))),
        T.prod (𝟭 _) ⋙ E.acted.functor hp (coverChains χ hχ hq d.hom hd hb hφ hz).chain_comp =
          (𝟭 I).prod ((coverSecond L φ).comp (coverTuple L φ z)).toFunctor ⋙
            (IdleLabels.ofCone (fun i => (hT i).isIdle)
              (placedCone (labelsAction n) Ends.isInitial Ends.isTerminal
                positionMap_labelsAction T)).chains χ hχ)
    {f : A.obj ⟶ B.obj} (hf : (indexFunctor α).IsStronglyCocartesian (colourAction n id) f)
    (hf₁ : ∀ σ, (A.move σ).hom ≫ f = f ≫ (B.move σ).hom)
    {F : sheafColours (squareRootGerbe L).deRham}
    {iF : (ActedSheaf.values (ActedSheaf.ofBundles (n + 1) F)).obj ≅
      (ModuleSlots.tuple hj hα (startMarks n).permuted A).obj}
    (hiF : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) iF.hom)
    (hiF' : (ActedSheaf.values (ActedSheaf.ofBundles (n + 1) F)).IsEquivariant _ iF.hom)
    {N : ActedSheaf (ModuleSlots.permutePoints_comp (m := n + 1) L)}
    {iN : (ActedSheaf.values N).obj ≅ (ModuleSlots.tuple hj hα (finishMarks n).permuted B).obj}
    (hiN : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) iN.hom)
    (hiN' : (ActedSheaf.values N).IsEquivariant _ iN.hom) :
    ∃ (K : ActedSheaf (deRhamMap_moveFirst_comp hb hφ (pairsToBase (p := p) (v := w) L)))
      (i : (ActedSheaf.values K).obj ≅ ((coverAction hp E).component (x := LabelParts.colour n)
        hj hα (deRhamMap_moveFirst_comp hb hφ (pairsToBase L)) A).obj),
      (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) i.hom ∧
        (ActedSheaf.values K).IsEquivariant _ i.hom ∧
          ∃ η : ((ActedSheaf.ofBase (fun σ => deRhamMap_moveFirst_snd (pairsToBase L) (hφ σ))
              ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
                ((colourPullback (deRhamMap (rootOver L))).obj F))).tensor K).obj ⟶
            (colourPullback (deRhamMap (coverSecond L φ))).obj
              (N.pullback (deRhamMap_moveFirst_comp hb hφ (rootBase L S))
                (deRhamMap (coverTuple L φ z)) (moveFirst_coverTuple hz)).obj,
            (colourPullback (deRhamMap (coverSecond L φ))).IsUniversalArrowTo η ∧
              ((ActedSheaf.ofBase (fun σ => deRhamMap_moveFirst_snd (pairsToBase L) (hφ σ))
                ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
                  ((colourPullback (deRhamMap (rootOver L))).obj F))).tensor K).IsEquivariant
                ((N.pullback (deRhamMap_moveFirst_comp hb hφ (rootBase L S))
                  (deRhamMap (coverTuple L φ z)) (moveFirst_coverTuple hz)).pullback
                    (deRhamMap_moveFirst_comp hb hφ (pairsToBase L)) (deRhamMap (coverSecond L φ))
                      fun σ => deRhamMap_moveFirst_coverSecond L (hφ σ)) η := by
  have hf' := hf.toIsHomLift
  let Y := (fiberProduct φ (pairsToBase (p := p) (v := w) L)).deRham
  let hs := deRhamMap_moveFirst_comp hb hφ (pairsToBase (p := p) (v := w) L)
  obtain ⟨u, hu₁, hu₂⟩ := exists_iso_firstBundles (hj := hj) (hα := hα) h₀ hiF hiF'
  have hR : (finishMarks n).IsReadAt (coverAction hp E)
      (deRhamMap (coverSecond (p := p) (v := w) L φ) ≫ deRhamMap (coverTuple L φ z)) := by
    have h := isReadAt_finishMarks h₁
    rwa [← LanglandsTheory.deRhamMap_comp_eq] at h
  obtain ⟨e, he⟩ := hR.exists_isEquivariant_component hj hα (hs := hs)
    (hs' := deRhamMap_moveFirst_comp hb hφ (rootBase L S))
    (fun σ => deRhamMap_moveFirst_coverSecond L (hφ σ)) (moveFirst_coverTuple hz) B
  obtain ⟨v, hv₁, hv₂⟩ := exists_iso_pullback (hs := deRhamMap_moveFirst_comp hb hφ (rootBase L S))
    (moveFirst_coverTuple hz) hiN hiN'
  have hu' := isUniversalOver_coverAction hj hα hH hG hu h₁ hf hf' e
  have hm := (((coverAction hp E).isEquivariant_map (x := LabelParts.start n)
    (y := LabelParts.module n) hj hα hs (X := A) (X' := A) (IsHomLift.id A.obj_eq)
    (g := PartTuple.fromAll (𝟙 _)) (φ := 𝟙 A.obj) fun σ => (Category.comp_id _).trans
      (Category.id_comp _).symm))
  have hc := (coverAction hp E).isEquivariant_map (x := LabelParts.start n)
    (y := LabelParts.colour n) hj hα hs (X := A) (X' := A) (IsHomLift.id A.obj_eq)
    (g := PartTuple.fromAll (𝟙 _)) (φ := 𝟙 A.obj) fun σ => (Category.comp_id _).trans
      (Category.id_comp _).symm
  have hf₂ := (coverAction hp E).isEquivariant_map (x := LabelParts.start n)
    (y := LabelParts.finish n) hj hα hs (X := A) (X' := B)
    (g := PartTuple.fromAll (Ends.isInitial.{u + 1}.to ⟨1⟩)) hf' hf₁
  have pm : (valuePositions Y).IsHomLift (LabelParts.selectModule n)
      (((coverAction hp E).read hj hα).map (LabelParts.toModule A)) :=
    (coverAction hp E).isHomLift_read (x := LabelParts.start n) (y := LabelParts.module n) hj hα
      (X := A) (X' := A) (g := PartTuple.fromAll (𝟙 _)) (φ := 𝟙 A.obj) (IsHomLift.id A.obj_eq)
  have pc : (valuePositions Y).IsHomLift (LabelParts.selectColour n)
      (((coverAction hp E).read hj hα).map (LabelParts.toColour A)) :=
    (coverAction hp E).isHomLift_read (x := LabelParts.start n) (y := LabelParts.colour n) hj hα
      (X := A) (X' := A) (g := PartTuple.fromAll (𝟙 _)) (φ := 𝟙 A.obj) (IsHomLift.id A.obj_eq)
  have pf : (valuePositions Y).IsHomLift (LabelParts.selectBoth n)
      (((coverAction hp E).read hj hα).map (LabelParts.toFinish hf')) :=
    (coverAction hp E).isHomLift_read (x := LabelParts.start n) (y := LabelParts.finish n) hj hα
      (X := A) (X' := B) (g := PartTuple.fromAll (Ends.isInitial.{u + 1}.to ⟨1⟩)) hf'
  have um : Operators.IsUniversalArrow (valuePositions Y)
      (((coverAction hp E).read hj hα).map (LabelParts.toModule A)) :=
    isUniversalArrow_readPositions hj _ _ _ hα _ _ _ _
  have uc : Operators.IsUniversalArrow (valuePositions Y)
      (((coverAction hp E).read hj hα).map (LabelParts.toColour A)) :=
    isUniversalArrow_readPositions hj _ _ _ hα _ _ _ _
  have hk := (coverAction hp E).position_read (x := LabelParts.colour n) hj hα A
  have hk' := (coverAction hp E).isHomLift_component (x := LabelParts.colour n) hj hα hs A
  have hw := hu'
  rw [← LabelParts.selectBoth_eq_map] at hw
  exact exists_kernel_of_components (hs := hs)
    (hs' := deRhamMap_moveFirst_comp hb hφ (rootBase L S))
    (fun σ => deRhamMap_moveFirst_coverSecond L (hφ σ)) hm um pm hu₂ hu₁ hk hk' hc uc pc hf₂ pf he
      hw hv₂ hv₁ (LabelParts.disjoint_select n) (LabelParts.selectBoth_eq n)

end SatakeTheory.MainEquivalence

end
