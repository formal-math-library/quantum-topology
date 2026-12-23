import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverKernels
import Canon.Lemmas.MainEquivalence.Families.Proofs.FixedComponents
import Canon.Lemmas.MainEquivalence.Families.Proofs.SatakeColours
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.ReductiveValues
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps

/-!
# Values of Hecke colours over a cover

A Hecke colour acts on a crystal on bundles.  Over a cover with labelled points its value is the
image of the crystal under the sheaf of the colour on pairs of bundles that agree off these points.
The permutations of the labels act on this sheaf, and trivially where they fix the points.

## Main result

* `SatakeTheory.MainEquivalence.exists_coverValue`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory Simplicial
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd deRhamMap)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel LanglandsTheory.Hecke
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- Every arrow is cocartesian if the nerve is a left fibration. -/
theorem isStronglyCocartesian_map_of_leftFibrations {C D : Type (u + 1)} [Category.{u} C]
    [Category.{u} D] {q : C ⥤ D} (hq : leftFibrations (nerveMap q)) {a b : C} (φ : a ⟶ b) :
    q.IsStronglyCocartesian (q.map φ) φ where
  universal_property' w g hg := by
    obtain ⟨χ, ⟨rfl, hχ⟩, hu⟩ := existsUnique_factor_of_leftFibrations hq φ g w
      (IsHomLift.eq_of_isHomLift q _ g)
    exact ⟨χ, ⟨inferInstance, hχ⟩, fun χ' ⟨h, h'⟩ =>
      hu χ' ⟨(IsHomLift.eq_of_isHomLift q _ χ').symm, h'⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ}

/-- **The value of a Hecke colour over a cover**, with the permutations of the points. -/
theorem exists_coverValue [ConnectedSpace (PrimeSpectrum H)] [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) (hH : HopfAlgebra.IsReductive k H)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hα : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {Q : ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin (n + 1))) => spreadDiagonal X BG σ)
      fun σ τ => (spreadDiagonal_comp X BG τ σ).symm}
    (hQ : ∀ {r : ℕ} (q : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (r + 1)))
      (σ : Equiv.Perm (ULift.{u} (Fin (n + 1)))), (∀ i, q (σ i) = q i) →
        ∃ h, (colourPullback (Tori.distinctSpreadInclusion X BG (ULift.{u} (Fin (r + 1))) ≫
          spreadDiagonal X BG q)).map (Q.move σ).hom = eqToHom h)
    {W : (Prestack.QCoh (spreadPrestack X BG (Labels n)) : SSet.{u + 1}) _⦋0⦌}
    (iW : (toSheafColours _).obj (hoObj W) ≅ Q.obj)
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    {hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀}
    (hT₀ : (S.app _ ((fromSpreadSheaves X BG n).app _ W).1).1 = ⟨_, v₀, hv₀⟩)
    {A : Deck.ActedOver (indexFunctor (globalAutomorphicFamily.proj χ hχ)) fun σ =>
      permuteBeside.{u + 1} σ⁻¹}
    {iA : (mapHo (globalAutomorphicFamily.keepColours χ hχ)).obj A.obj ≅
      (mapHo S).obj (((representationReading X BG hm).colour n).obj Q.obj)}
    (hiA : (indexFunctor (automorphicFamily.proj k H X)).IsHomLift
      (𝟙 (HeckeActionOperad.heckeObject.{u + 1} n).points) iA.hom)
    (hiA' : ∀ σ, (mapHo (globalAutomorphicFamily.keepColours χ hχ)).map (A.move σ).hom ≫ iA.hom =
      iA.hom ≫ (mapHo S).map (colourMove (representationReading X BG hm) Q
        (Equiv.ulift.symm.permCongr σ⁻¹)))
    {F : sheafColours (squareRootGerbe L).deRham}
    {iF : (ActedSheaf.values (ActedSheaf.ofBundles (n + 1) F)).obj ≅
      (ModuleSlots.tuple (j := (globalAutomorphicFamily χ hχ).ι) rfl hα (startMarks n).permuted
        A).obj}
    (hiF : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) iF.hom)
    (hiF' : (ActedSheaf.values (ActedSheaf.ofBundles (n + 1) F)).IsEquivariant _ iF.hom)
    {B : Deck.ActedOver (indexFunctor (globalAutomorphicFamily.proj χ hχ))
      fun σ : Equiv.Perm (Fin (n + 1)) => permuteModule.{u + 1} σ⁻¹}
    {f : A.obj ⟶ B.obj}
    (hf : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian
      (colourAction n id) f) (hf' : ∀ σ, (A.move σ).hom ≫ f = f ≫ (B.move σ).hom)
    {N : ActedSheaf (ModuleSlots.permutePoints_comp (m := n + 1) L)}
    {iN : (ActedSheaf.values N).obj ≅ (ModuleSlots.tuple (j := (globalAutomorphicFamily χ hχ).ι) rfl
      hα (finishMarks n).permuted B).obj}
    (hiN : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) iN.hom)
    (hiN' : (ActedSheaf.values N).IsEquivariant _ iN.hom)
    {S₀ R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
    {p : U ⟶ (algSpec (.of k)).obj (op S₀)} {w : U ⟶ X} [Mono (lift w p)]
    {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S₀).toBasedCategory}
    {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
    (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
    {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
    (d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ≅ U')
    (hd : d.hom ≫ lift (q ≫ w) p' = graphsComplementι _)
    {b : Equiv.Perm (Fin (n + 1)) →
      ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
    (hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) (hφ : ∀ σ, (b σ).comp φ = φ)
    (hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)) :
    ∃ K : ActedSheaf (deRhamMap_moveFirst_comp hb hφ (pairsToBase (p := p) (v := w) L)),
      (∀ {K₀ : Type u} [Field K₀] [IsAlgClosed K₀] [Algebra k K₀]
        (x : (affineBase (.of k K₀)).toBasedCategory ⥤ᵇ
          (fiberProduct φ (pairsToBase (p := p) (v := w) L)).toBasedCategory) (σ),
        x.comp (moveFirst (pairsToBase L) (hφ σ)) = x →
          ∃ h, (colourPullback (deRhamMap x)).map (K.move σ).hom = eqToHom h) ∧
      Nonempty (K.obj ≅ (colourPullback (deRhamMap ((coverLabels L hq d.hom hd).chains
        (isStep_colourAction.{u} id)))).obj
          ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀)))) ∧
      ∃ η : ((ActedSheaf.ofBase (fun σ => deRhamMap_moveFirst_snd (pairsToBase L) (hφ σ))
          ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
            ((colourPullback (deRhamMap (rootOver L))).obj F))).tensor K).obj ⟶
        (colourPullback (deRhamMap (coverSecond L φ))).obj
          (N.pullback (deRhamMap_moveFirst_comp hb hφ (rootBase L S₀))
            (deRhamMap (coverTuple L φ z)) (moveFirst_coverTuple hz)).obj,
        (colourPullback (deRhamMap (coverSecond L φ))).IsUniversalArrowTo η ∧
          ((ActedSheaf.ofBase (fun σ => deRhamMap_moveFirst_snd (pairsToBase L) (hφ σ))
            ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
              ((colourPullback (deRhamMap (rootOver L))).obj F))).tensor K).IsEquivariant
            ((N.pullback (deRhamMap_moveFirst_comp hb hφ (rootBase L S₀))
              (deRhamMap (coverTuple L φ z)) (moveFirst_coverTuple hz)).pullback
                (deRhamMap_moveFirst_comp hb hφ (pairsToBase L)) (deRhamMap (coverSecond L φ))
                  fun σ => deRhamMap_moveFirst_coverSecond L (hφ σ)) η := by
  have hp {a b : HeckeChain χ hχ} (φ : a ⟶ b) := isStronglyCocartesian_map_of_leftFibrations hG φ
  have hu (e) (he : IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e) :=
    isUniversalGlobalEdge_of_isCoCartesianEdge χ hχ hG hα
      (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) he
  have hα' : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  obtain ⟨E, h₀, h₁⟩ := exists_coverImages hq d.hom hd hb hφ hz hp hG
  obtain ⟨K, i, hi, hi', η, hη, hη'⟩ := exists_coverKernel rfl hα hH hG hu (isReadAt_startMarks h₀)
    h₁ hf hf' hiF hiF' hiN hiN'
  have hK := nonempty_iso_colourKernel_of_sheaf hG hp E hα hS.choose hα' iW hT₀ iA hiA i hi
  refine ⟨K, fun x σ hx => ?_, hK, η, hη, hη'⟩
  exact exists_map_move_colour hH E (exists_isHomLift_of_leftFibrations hG) hp hα hS hα' hQ hiA hiA'
    _ hi' hx

end SatakeTheory.MainEquivalence

end
