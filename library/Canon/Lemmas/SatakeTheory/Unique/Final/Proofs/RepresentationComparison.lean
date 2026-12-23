import Canon.Lemmas.SatakeTheory.Unique.Final.BaseSections
import Canon.Lemmas.SatakeTheory.Unique.Final.FiniteSums
import Canon.Lemmas.SatakeTheory.Unique.Final.OneLabelIsos
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.ImageFunctors
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.SectionComparison
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.SplitConvolution
import Canon.Lemmas.SatakeTheory.Unique.Final.UnitSquares
import Canon.Lemmas.SatakeTheory.Unique.Linear.PlainTuples

/-!
# Maps out of the families of representations with isomorphic functors of one label

Two maps from the families of representations to a family with few maps between joins of values are
naturally equivalent over the operators when the functors of one label that they give are
isomorphic: both are limits of their values on the representations that are induced from the
structure sheaves on tuples, which are sums of values of these functors.

## Main results

* `SatakeTheory.isCoCartesianEdge_inducedPower`: inducing several times keeps values.
* `SatakeTheory.areNaturallyEquivalentOver_of_oneLabelFunctors`
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory InfinityCat.vertArrows
  FactorisationOperad
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- Regular objects of equal sections. -/
theorem OneLabelFunctor.IsRegularCone.of_eq {C : Type*} [Category* C] [MonoidalCategory C]
    {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u}} {F : OneLabelFunctor C P}
    {D : Cᵒᵖ ⥤ Type*} {m : ∀ {V W : C}, D.obj (op V) → D.obj (op W) → D.obj (op (V ⊗ W))}
    {H H' : FactorisationOperad.{u} ⥤ 𝒳} (h : H = H')
    {κ : ∀ {V : C}, D.obj (op V) → (F.toFunctor.obj V ⟶ H.obj (steps 1))}
    {κ' : ∀ {V : C}, D.obj (op V) → (F.toFunctor.obj V ⟶ H'.obj (steps 1))}
    (hκ : F.IsRegularCone m H κ) (hκκ' : ∀ {V : C} (ξ : D.obj (op V)), κ ξ ≍ κ' ξ) :
    F.IsRegularCone m H' κ' := by
  subst h
  obtain rfl : @κ = @κ' := funext fun V => funext fun ξ => eq_of_heq (hκκ' ξ)
  exact hκ

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {A : SSet.{u + 1}} [Quasicategory A] {q : A ⟶ nerve FactorisationOperad.{u + 1}}
  [InnerFibration q] (hq : IsCoCartesianFibration q) (hQ : HasTuples (indexFunctor q)) {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C (indexFunctor (representationFamily.proj X W))}
  {Φ Ψ : representationFamily X W ⟶ A}
  (hΦ : PreservesValuesAndColimits (representationFamily.proj X W) q Φ)
  (hΨ : PreservesValuesAndColimits (representationFamily.proj X W) q Ψ)
  {S : OneLabelFunctor C (indexFunctor q)}
  (hs : ∀ {Λ : Type u} {E : Λ → ((truncation 2).obj A).HomotopyCategory}
    {K : ((truncation 2).obj A).HomotopyCategory} (κ : ∀ l, E l ⟶ K),
      (∀ l, (indexFunctor q).IsHomLift (𝟙 (steps 1)) (κ l)) →
        IsFiberSum (indexFunctor q) (steps 1) κ → KeepsSums (indexFunctor q) κ)
  (s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W)
  (adj : FamilyAdjunction (representationPullback X W) (tupleSheaves X).ι
    (representationFamily.proj X W) (tupleFamily.proj X))
  (hadj : adj.left = restrictToTuples s)
  {σ : tupleFamily X ⟶ vertArrows (tupleFamily.proj X) (restrictToTuples s) (𝟙 _)}
  (hσ₁ : σ ≫ π₁ _ _ _ = 𝟙 _) (hσ₀ : σ ≫ π₀ _ _ _ = adj.right)
  (hσ : ∀ y, IsFinalOver (π₁ _ _ _) (σ.app _ y))
  [hGs : ∀ Λ : Type u, PreservesColimitsOfShape (Discrete Λ)
    (mapHo (fibreMap adj.right adj.right_comp (nerveEquiv.symm (steps 1))))]
  (hlin : ∀ e, IsCoCartesianEdge (tupleFamily.proj X) e →
    (tupleFamily.proj X).app _ e ∈ BesideBase.linearArrows →
      IsCoCartesianEdge (representationFamily.proj X W) (adj.right.app _ e))

omit hGs in
include hlin in
/-- **Inducing several times keeps coCartesian edges** over the operators over which inducing once
does. -/
theorem isCoCartesianEdge_inducedPower (n : ℕ) {e : (tupleFamily X) _⦋1⦌}
    (he : IsCoCartesianEdge (tupleFamily.proj X) e)
    (hl : (tupleFamily.proj X).app _ e ∈ BesideBase.linearArrows) :
    (representationFamily.proj X W).app _
        ((inducedPower (restrictToTuples s) adj.right n).app _ e) =
      (tupleFamily.proj X).app _ e ∧ IsCoCartesianEdge (representationFamily.proj X W)
        ((inducedPower (restrictToTuples s) adj.right n).app _ e) := by
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have hr : ∀ e, (representationFamily.proj X W).app (op ⦋1⦌) (adj.right.app _ e) =
      (tupleFamily.proj X).app _ e := fun e =>
    congrArg (fun f : tupleFamily X ⟶ _ => f.app _ e) adj.right_comp
  induction n with
  | zero => exact ⟨hr e, hlin e he hl⟩
  | succ n ih =>
    rw [inducedPower_succ]
    have hs : (tupleFamily.proj X).app (op ⦋1⦌) ((restrictToTuples s).app _
        ((inducedPower (restrictToTuples s) adj.right n).app _ e)) =
          (tupleFamily.proj X).app _ e :=
      (congrArg (fun f : representationFamily X W ⟶ _ => f.app _ _)
        (restrictToTuples_proj s)).trans ih.1
    exact ⟨(hr _).trans hs, hlin _ (isCoCartesianEdge_of_preservesValuesAndColimits
      (isCoCartesianFibration_representationFamily X W) (isCoCartesianFibration_tupleFamily X)
      (preservesValuesAndColimits_restrictToTuples s) ih.2) (hs ▸ hl)⟩

variable
  {hst : ∀ Y : FactorisationOperad.{u + 1}, IsStableCategory (fibreQCat q Y).obj}
  {h : HasColourStrata fun {Y Z} => fibreTransport hq hst (X := Y) (Y := Z)}
  (hA : ∀ Y : FactorisationOperad.{u + 1}, SplitsFibre q (positionMap Y))
  {𝒥 𝒩 : ∀ Y, ObjectProperty (StableHomotopy (hst Y))} (hR : h.stratification.IsRigid 𝒥 𝒩)
  (h𝒥 : ∀ {Y : FactorisationOperad.{u + 1}} {J : StableHomotopy (hst Y)},
    S.IsCoproductOfJoins.{u} h.realisation J → 𝒥 Y J)
  (h𝒩 : ∀ {Y : FactorisationOperad.{u + 1}} {N : StableHomotopy (hst Y)},
    (∀ {U : FactorisationOperad.{u + 1}} {r : Y ⟶ U}, IsUnaryMap r → (∃ c, IsSeparateAt U c) →
      S.IsCoproductOfJoins.{u} h.realisation ((fibreTransport hq hst r).obj N)) → 𝒩 Y N)
  (hval : ∀ n, OneLabelFunctor.IsValueSection.{u + 1, u + 1, u + 1, v₁, u₁, u} F
    h.stratification.restriction
      (nerveHoFunctor (unitTuples X ≫ inducedPower (restrictToTuples s) adj.right n)))

include hs hadj hσ₁ hσ₀ hσ hGs hlin hA hR h𝒥 h𝒩 hval

/-- **Maps out of the families of representations** are naturally equivalent over the operators if
their functors of one label are isomorphic to one with rigid joins of values. -/
theorem areNaturallyEquivalentOver_of_oneLabelFunctors [HasZeroMorphisms C]
    [PreservesFiniteCoproducts F.toFiber]
    {D : Cᵒᵖ ⥤ Type u} {m : ∀ {V V' : C}, D.obj (op V) → D.obj (op V') → D.obj (op (V ⊗ V'))}
    {κ : ∀ {V : C}, D.obj (op V) → (F.toFunctor.obj V ⟶ (inducedUnits adj.right).obj (steps 1))}
    (hκ : F.IsRegularCone m (inducedUnits adj.right) κ) {B : Type u} {V : B → C}
    {ξ : ∀ b, D.obj (op (V b))} (hξ : IsGenerated ξ)
    (hsum : KeepsSums (indexFunctor (representationFamily.proj X W)) fun b => κ (ξ b))
    (hκs : ∀ {V : C} (f : F.toFunctor.obj V ⟶ (inducedUnits adj.right).obj (steps 1)),
      (indexFunctor (representationFamily.proj X W)).IsHomLift (𝟙 (steps 1)) f → ∃ ξ, κ ξ = f)
    (hF : ∀ V : C, ∃ (J : Type u) (_ : Finite J)
      (i : J → ((nerveHoFunctor (unitTuples X)).obj (steps 1) ⟶
        (mapHo (restrictToTuples s)).obj (F.toFunctor.obj V))),
        (∀ j, (indexFunctor (tupleFamily.proj X)).IsHomLift (𝟙 (steps 1)) (i j)) ∧
          IsFiberSum (indexFunctor (tupleFamily.proj X)) (steps 1) i)
    (i : (mapHo (restrictToTuples s)).obj (F.toFunctor.obj (𝟙_ C)) ≅
      (nerveHoFunctor (unitTuples X)).obj (steps 1))
    (hi : (indexFunctor (tupleFamily.proj X)).IsHomLift (𝟙 (steps 1)) i.hom)
    (hj : representationPullback X W ≫ Φ = representationPullback X W ≫ Ψ)
    (hΦl : IsCobarLimit q adj.unit adj.ι₀_unit Φ) (hΨl : IsCobarLimit q adj.unit adj.ι₀_unit Ψ)
    (e : S.toFunctor ≅ (imageFunctor hq hQ F hΦ).toFunctor)
    (he : ∀ V, (indexFunctor q).IsHomLift (𝟙 (steps 1)) (e.hom.app V))
    (hmul : ∀ (V V' : C) (h : S.pair V V' ⟶ (imageFunctor hq hQ F hΦ).pair V V')
      [(indexFunctor q).IsHomLift (𝟙 (steps 2)) h],
      h ≫ (imageFunctor hq hQ F hΦ).fst V V' = S.fst V V' ≫ e.hom.app V →
        h ≫ (imageFunctor hq hQ F hΦ).snd V V' = S.snd V V' ≫ e.hom.app V' →
          h ≫ (imageFunctor hq hQ F hΦ).mul V V' = S.mul V V' ≫ e.hom.app (V ⊗ V'))
    (e' : S.toFunctor ≅ (imageFunctor hq hQ F hΨ).toFunctor)
    (he' : ∀ V, (indexFunctor q).IsHomLift (𝟙 (steps 1)) (e'.hom.app V))
    (hmul' : ∀ (V V' : C) (h : S.pair V V' ⟶ (imageFunctor hq hQ F hΨ).pair V V')
      [(indexFunctor q).IsHomLift (𝟙 (steps 2)) h],
      h ≫ (imageFunctor hq hQ F hΨ).fst V V' = S.fst V V' ≫ e'.hom.app V →
        h ≫ (imageFunctor hq hQ F hΨ).snd V V' = S.snd V V' ≫ e'.hom.app V' →
          h ≫ (imageFunctor hq hQ F hΨ).mul V V' = S.mul V V' ≫ e'.hom.app (V ⊗ V')) :
    AreNaturallyEquivalentOver q Φ Ψ := by
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have hΦ₁ : mapHo Φ ⋙ indexFunctor q = indexFunctor (representationFamily.proj X W) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΦ.choose)
  have hΨ₁ : mapHo Ψ ⋙ indexFunctor q = indexFunctor (representationFamily.proj X W) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΨ.choose)
  -- the values of the induced sections
  have hvΦ := fun n => isValueSection_comp_mapHo hq hQ hΦ (fun V => e.app V) he (hval n)
  have hvΨ := fun n => isValueSection_comp_mapHo hq hQ hΨ (fun V => e'.app V) he' (hval n)
  have hH := (hval 0).toIsExteriorSection
  have hm : IsSplitOver (indexFunctor (representationFamily.proj X W)) convolvePair
      ((inducedUnits adj.right).map convolvePair) :=
    isSplitOver_inducedUnits s hσ₁ hσ₀ hσ hH F (fun b => hκ.isHomLift (ξ b)) hsum i hi
  -- the isomorphism of regular objects
  obtain ⟨ε, hε, hεmul⟩ := OneLabelFunctor.exists_iso_of_isos hQ e he hmul e' he' hmul'
  have hκΦ := isRegularCone_imageFunctor hq hQ hΦ hs hH hκ hξ hsum
  have hκΨ := isRegularCone_imageFunctor hq hQ hΨ hs hH hκ hξ hsum
  have hmΦ := hm.map hΦ₁ (keepsAt_of_preservesValuesAndColimits
    (isCoCartesianFibration_representationFamily X W) hq hΦ convolvePair _)
  have hmΨ := hm.map hΨ₁ (keepsAt_of_preservesValuesAndColimits
    (isCoCartesianFibration_representationFamily X W) hq hΨ convolvePair _)
  obtain ⟨β, hβ, hβκ⟩ := hκΦ.exists_iso_of_isValueSection hQ hs h𝒩 (hvΦ 0) hR h𝒥 hmΦ (hvΨ 0) hmΨ
    hκΨ ε hε hεmul
  let i' : (BesideBase.baseOperators.preimage (tupleFamily.proj X) : SSet.{u + 1}) ⟶
    representationFamily X W := representationPullback X W
  let adj' : FamilyAdjunction i' (BesideBase.baseOperators.preimage (tupleFamily.proj X)).ι
    (representationFamily.proj X W) (tupleFamily.proj X) := adj
  let j : (BesideBase.baseOperators.preimage (tupleFamily.proj X) : SSet.{u + 1}) ⟶ A := i' ≫ Φ
  have hΨj : i' ≫ Ψ = j := hj.symm
  refine FamilyAdjunction.areNaturallyEquivalentOver_of_functors (j := j) adj' (unitTuples_proj X)
    (BesideBase.hasDoubling_tupleFamily X) hq hA hΦ.choose rfl hΨ.choose hΨj hΦl hΨl
    (C := {Ξ | ∃ n, Ξ = inducedPower (restrictToTuples s) adj.right n ≫ Φ ∨
      Ξ = inducedPower (restrictToTuples s) adj.right n ≫ Ψ})
    (Q := {x | ∃ (H : FactorisationOperad.{u + 1} ⥤ ((truncation 2).obj A).HomotopyCategory)
      (Y : FactorisationOperad.{u + 1}), HomotopyCategory.mk x = H.obj Y ∧
        OneLabelFunctor.IsValueSection.{u + 1, u + 1, u + 1, v₁, u₁, u} S
          h.stratification.restriction H})
    ⟨0, .inl rfl⟩ ⟨0, .inr rfl⟩ ?_ ?_ ?_ ?_ β hβ ?_ ?_
  · rintro _ ⟨n, rfl | rfl⟩
    · refine ⟨n + 1, .inl ?_⟩
      rw [← comp_inducedPower, Category.assoc, Category.assoc, ← hadj]
    · refine ⟨n + 1, .inr ?_⟩
      rw [← comp_inducedPower, Category.assoc, Category.assoc, ← hadj]
  · rintro _ ⟨n, rfl | rfl⟩ d hd hdl
    · exact isCoCartesianEdge_of_preservesValuesAndColimits
        (isCoCartesianFibration_representationFamily X W) hq hΦ
        (isCoCartesianEdge_inducedPower s adj hlin n hd hdl).2
    · exact isCoCartesianEdge_of_preservesValuesAndColimits
        (isCoCartesianFibration_representationFamily X W) hq hΨ
        (isCoCartesianEdge_inducedPower s adj hlin n hd hdl).2
  · rintro _ ⟨n, rfl | rfl⟩ Y
    · obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective Y
      exact ⟨_, Y, rfl, hvΦ n⟩
    · obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective Y
      exact ⟨_, Y, rfl, hvΨ n⟩
  · rintro x ⟨H, Y, hx, hH⟩ y ⟨H', Y', hy, hH'⟩ n b
    exact OneLabelFunctor.IsValueSection.exists_filler_mapSpace hQ hR h𝒥 h𝒩 hs hH hH' hx hy n b
  · have hb : ∀ {Φ : representationFamily X W ⟶ A}, i' ≫ Φ = j →
        BesideBase.baseOperators.ι ≫ (unitTuples X ≫ adj.right) ≫ Φ =
          BesideBase.baseSection (unitTuples_proj X) ≫ j := fun {Φ} hΦ =>
      (congrArg (fun f => BesideBase.baseSection (unitTuples_proj X) ≫ f ≫ Φ) adj'.comp_right).trans
        (congrArg (BesideBase.baseSection (unitTuples_proj X) ≫ ·) hΦ)
    obtain ⟨e₀, he₀⟩ := nerveHoFunctor_map_eqToHom ((hb rfl).trans (hb hΨj).symm)
    refine fun Y hY => ⟨e₀ Y hY, ?_⟩
    refine (hvΦ 0).toIsExteriorSection.app_eq_eqToHom hQ.hasMembers (hvΨ 0).toIsExteriorSection
      (HasColourStrata.isSeparated _ ((hvΦ 0).isRigid hQ hs hR h𝒥)) ((hvΦ 0).isCovered hQ hs h𝒩 hmΦ)
      ((hvΨ 0).isLocal hQ hs h𝒩) hβ e₀ (fun f hZ hZ' => ?_) hY
    have h := he₀ f hZ hZ'
    rw [← map_nerveHoFunctor_map, ← map_nerveHoFunctor_map] at h
    exact h
  · intro η ε' hη hε' hεβ Y
    let O := nerveHoFunctor (unitTuples X)
    have hO : inducedUnits adj.right ⋙ mapHo Φ = O ⋙ mapHo adj.right ⋙ mapHo Φ :=
      congrArg (· ⋙ mapHo Φ) (nerveHoFunctor_comp (unitTuples X) adj.right).symm
    have hκ' := hκΦ.of_eq hO (κ' := fun ξ => (mapHo Φ).map (κ ξ)) fun ξ => HEq.rfl
    have hL : mapHo adj.left ⋙ indexFunctor (tupleFamily.proj X) =
        indexFunctor (representationFamily.proj X W) :=
      (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor adj.left_comp)
    have hG : mapHo adj.right ⋙ indexFunctor (representationFamily.proj X W) =
        indexFunctor (tupleFamily.proj X) :=
      (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor adj.right_comp)
    have hO₁ : nerveHoFunctor (unitTuples X ≫ inducedPower (restrictToTuples s) adj.right 1) ⋙
        mapHo Ψ = O ⋙ mapHo adj.right ⋙ mapHo adj.left ⋙ mapHo adj.right ⋙ mapHo Ψ := by
      rw [inducedPower_succ, ← hadj]
      change nerveHoFunctor (unitTuples X ≫ adj.right ≫ adj.left ≫ adj.right) ⋙ mapHo Ψ = _
      rw [← nerveHoFunctor_comp, mapHo_comp, mapHo_comp]
      rfl
    have hk := keepsAt_of_preservesValuesAndColimits
      (isCoCartesianFibration_representationFamily X W) hq hΦ
    refine OneLabelFunctor.IsRegularCone.app_comp_map_unit η ε' hQ hs h𝒩 hR h𝒥 hL hG hΦ₁ hΨ₁ hη hε'
      (hO ▸ hvΦ 0) ?_ (hO₁ ▸ hvΨ 1) (hasSheafTuples_representationPoints X W).hasTuples hk
      (fun ξ => hκ.isHomLift ξ) hκs hκ' hε (fun ξ => ?_) (fun V z a b ha hb hab => ?_) Y
    · have h := map_nerveHoFunctor_map (unitTuples X) adj.right convolvePair
      exact (congrArg (fun t => IsSplitOver (indexFunctor q) convolvePair ((mapHo Φ).map t)) h).mpr
        hmΦ
    · exact (congrArg ((mapHo Φ).map (κ ξ) ≫ ·) (hεβ (steps 1))).trans (hβκ ξ)
    · have hT := isCoCartesianFibration_tupleFamily X
      have := hT.1
      have := quasicategory_of_innerFibration (tupleFamily.proj X)
      let x : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm (steps 1)
      have hs₁ : IsStableCategory (fibre (tupleFamily.proj X) x : SSet.{u + 1}) :=
        @isStableCategory_tupleFibre _ _ _ _ _ _ _ _ _ x hT.1
      obtain ⟨_⟩ : Nonempty (Preadditive ((indexFunctor (tupleFamily.proj X)).Fiber (steps 1))) :=
        nonempty_preadditive_fiber hs₁
      have : HasFiniteCoproducts ((indexFunctor (tupleFamily.proj X)).Fiber (steps 1)) :=
        hasFiniteCoproducts_fiber hs₁
      obtain ⟨_⟩ : Nonempty (Preadditive ((indexFunctor q).Fiber (steps 1))) :=
        nonempty_preadditive_fiber (s := x) (hst (steps 1))
      rw [← hadj] at hF
      obtain ⟨J, _, j, hj, hJ⟩ := hF V
      have hTr : (mapHo adj.right ⋙ mapHo Ψ) ⋙ indexFunctor q =
          indexFunctor (tupleFamily.proj X) :=
        (congrArg (mapHo adj.right ⋙ ·) hΨ₁).trans hG
      refine eq_of_isFiberSum (T := mapHo adj.right ⋙ mapHo Ψ) (X := steps 1) hTr
        (fun {Λ _ E K} κ hK hκ hs => ?_) ?_ ?_ hj hJ ha hb hab
      · have := hGs Λ
        refine isFiberSum_map_of_preservesValuesAndColimits hΨ
          (isCocomplete_fibre_sheafFamily (leftFibrations_representationPoints X W)) ?_ ?_
          (isFiberSum_map_of_fibre adj.right_comp (G := fibreMap adj.right adj.right_comp x)
            (Subcomplex.lift_ι _ _) hK hκ hs)
        · exact (congrArg (fun T => T.obj K) hG).trans hK
        · intro l
          have : (mapHo adj.right ⋙ indexFunctor (representationFamily.proj X W)).IsHomLift
              (𝟙 (steps 1)) (κ l) := hG ▸ hκ l
          exact isHomLift_map_of_comp _ _ _ (κ l)
      · exact congrArg (fun T => T.obj (steps 1))
          (nerveHoFunctor_comp_indexFunctor_of_section (unitTuples_proj X))
      · exact (congrArg (fun T => T.obj (F.toFunctor.obj V)) hL).trans (F.obj_toFunctor V)

end SatakeTheory

end
