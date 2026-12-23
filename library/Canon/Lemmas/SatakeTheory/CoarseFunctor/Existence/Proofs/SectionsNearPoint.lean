import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.AdjunctFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.FurtherReading
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.MarkedArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.TensorAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ZeroOverTuples
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitSections

/-!
# Sections of colours near a point

Let `x` be a point of a curve, and let a section of colours be the values of a sheaf `N` over the
Ran space.  Suppose that it is also the adjunct, for the tensor product with a colour from `x`, of
its values at colours with a further label.  Then it only depends on the restriction of `N` to the
finite subsets that contain `x`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.bijective_comp_tensor_value`: maps out of tensor products with a colour
  from a point.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalentOver_furtherReading`: sheaves that agree near a
  point.
* `SatakeTheory.CoarseFunctor.coloursAtLabels`: the values of a section of colours.
* `SatakeTheory.CoarseFunctor.exists_sectionsNearPoint`: sections of colours near a point.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsTheory
  DerivedGeometry.Prestack LanglandsSpectral
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels FramedFamily

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

variable (X W) in
/-- The values of a section of colours over the module without labels. -/
abbrev coloursAtLabels (s : (colourSectionsOver (representationFamily.proj X W)
    (PlainOperator.moduleObject 0) : SSet.{u + 1}) _⦋0⦌) :
    nerve (NewLabels.{u + 1} 0) ⟶ representationFamily X W :=
  lift (𝟙 _) (SSet.const s) ≫ colourSectionValues (representationFamily.proj X W)
    (PlainOperator.moduleObject 0)

/-- Tensor products of a pullback with a fixed sheaf, and their classes. -/
theorem exists_isTensorOfSheaves_class {P P' : Prestack k} (f : P' ⟶ P)
    (B : (QCoh P' : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : (QCoh P : SSet.{u + 1}) ⟶ (QCoh P' : SSet.{u + 1}),
      IsTensorOfSheaves ![underlyingPullback f, SSet.const B] N ∧
        ∀ z, sheafClass (N.app _ z) = pullbackClass f (sheafClass z) * sheafClass B := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hm P')
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT (P := underlyingPullback f)
    (Q := SSet.const B) (areNaturallyEquivalent_refl _)
  refine ⟨_, ht.isTensorOfSheaves, fun z => ?_⟩
  rw [pullbackClass_sheafClass]
  exact (congrArg (fun b => sheafClass (T.app _ ((underlyingPullback f).app _ z, b)))
    (const_app_zero B z)).trans (sheafClass_tensorProduct hm hT _ B)

omit [CharZero k] in
/-- The finite subsets that contain a point, as finite subsets. -/
theorem markPoint_toSpread (ι : Type u) (x : (algebraPoints X).sections) :
    markPoint W ι x ≫ markedSpread.toSpread X W ι =
      (spreads X W).map (toSubsets (all x).obj) ≫ (allSpreadIso X W).hom :=
  (spreads_map_toRan W (pointMarked ι x) rfl).trans (spreads_map_toRan W (toSubsets _) rfl).symm

variable [IsProper X.hom] {Q : NewLabels.{u + 1} 0} {x : (algebraPoints X).sections}
  {F : sheafColours (Prestack.point k)} {A : sheafColours (tuplesDeRham X (Labels.{u} Q.card))}
  {η : F ⟶ (colourPullback (constantPoint (Labels.{u} Q.card) x)).obj A}
  (hη : (colourPullback (constantPoint (Labels.{u} Q.card) x)).IsUniversalArrowTo η)
  {B : (QCoh (spreadPrestack X W (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌}
  (hB : sheafClass B = pullbackClass (spreadProj X W _) (toSkeleton A)) {v T}
  (h : IsTensorWithColour (representationFamily.proj X W) (Q := Q)
    ((fromSpreadSheaves X W Q.card).app _ B) v T)
  {U M : (QCoh (markedSpread X W (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌} (c : Edge U M)
  (hc : IsIso ((sheafPullback (markPoint W (Labels.{u} Q.card) x)).map
    (HomotopyCategory.homMk c.toTruncated)))

include hη hB h hc

/-- Maps out of the values of the tensor product with a colour at a point. -/
theorem bijective_comp_tensor_value {J : NewLabels.{u + 1} 0}
    {E : (QCoh (spreadPrestack X W (Labels.{u} (J.card + Q.card + 1))) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))) (nerveEquiv.symm J)}
    (hE : IsEquivalence E) (hE' : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      fromSpreadSheaves X W (J.card + Q.card + 1) ≫ (fibre _ _).ι)
    {V : (QCoh (markedSpread X W (Labels.{u} Q.card)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))) (nerveEquiv.symm J)}
    (hV : V = underlyingPullback (spreadMarked X W fun i : Labels.{u} Q.card =>
      (⟨rightLabel J.card Q.card i.down⟩ : Labels.{u} (J.card + Q.card + 1))) ≫ E)
    (z : (fibre (pullback.snd (representationFamily.proj X W) (nerveMap colour))
      (nerveEquiv.symm J) : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective fun f : hoObj ((InfinityCat.fibreMap T h.comp_snd _).app _ z) ⟶
        hoObj (V.app _ U) =>
      f ≫ HomotopyCategory.homMk (c.map V).toTruncated := by
  obtain ⟨E₀, hE₀, hE₀'⟩ := exists_coloursOver_of_spreadSheaves X W colour (d := J) rfl
  have hE₁ := hE.2.1
  obtain ⟨-, -, G₀, -, hG₀⟩ := hE₀
  obtain ⟨ν, hν⟩ : ∃ ν : Edge (E₀.app _ (G₀.app _ z)) z, IsInvertibleEdge ν := hG₀.exists_edge _
  obtain ⟨N, hN, hN'⟩ := exists_isTensorOfSheaves_class
    (spreadDiagonal X W fun i : Labels.{u} J.card =>
      (ULift.up (leftLabel J.card Q.card i.down) : Labels.{u} (J.card + Q.card + 1)))
    ((underlyingPullback (spreadDiagonal X W fun i : Labels.{u} Q.card =>
      (ULift.up (rightLabel J.card Q.card i.down) : Labels.{u} (J.card + Q.card + 1)))).app _ B)
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (h.areNaturallyEquivalent_sheaves hE₀' hE' hN) (G₀.app _ z)
  have j := (hoFunctor.map (InfinityCat.fibreMap T h.comp_snd
    (nerveEquiv.symm J))).toFunctor.mapIso (nonempty_hoIso_of_edge ν hν).some
  have hT : sheafClass (N.app _ (G₀.app _ z)) = _ := hN' _
  have w : spreadDiagonal X W (fun i : Labels.{u} Q.card =>
      (ULift.up (rightLabel J.card Q.card i.down) : Labels.{u} (J.card + Q.card + 1))) ≫
        spreadProj X W _ = spreadProj X W _ ≫ tuplesDiagonal X _ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w
      (mappingFibration.pushBase (isDiscreteLeftFibration_tuplesDiagonal X _)
        (incidenceRestrict X _) (targetRestrict X W _))))
  rw [← pullbackClass_sheafClass, hB, pullbackClass_pullbackClass, w] at hT
  exact bijective_comp_map_value _ hE hV hη hT (j.symm ≪≫ i) c hc

/-- **Sheaves with marks that agree near a point** have equivalent values under the right adjoint of
the tensor product with a colour at this point. -/
theorem areNaturallyEquivalentOver_furtherReading
    {h₁ h₂} {G : (⟨_, h₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h₁⟩}
    {adj : InfinityCat.Adjunction (ObjectProperty.homMk T) G}
    (hadj : adj.IsOver (pullback.snd _ _) (pullback.snd _ _)) :
    AreNaturallyEquivalentOver (pullback.snd (representationFamily.proj X W) (nerveMap colour))
      (lift (SSet.const U) (𝟙 _) ≫ furtherReading Q X W ≫ G.hom)
      (lift (SSet.const M) (𝟙 _) ≫ furtherReading Q X W ≫ G.hom) := by
  have hr := isCoCartesianFibration_representationFamily X W
  have hM := hr.of_isPullback (IsPullback.of_hasPullback _ (nerveMap colour.{u + 1}))
  have hN := hr.of_isPullback (IsPullback.of_hasPullback _
    (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)))
  have := hM.1
  have := hN.1
  let s : (Δ[1] : SSet.{u + 1}) ⟶ QCoh (markedSpread X W (Labels.{u} Q.card)) :=
    SSet.yonedaEquiv.symm c.edge
  let P : (nerve (NewLabels.{u + 1} 0) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      QCoh (markedSpread X W (Labels.{u} Q.card)) ⊗ nerve (NewLabels 0) :=
    lift (snd _ _ ≫ s) (fst _ _)
  have hP₀ : ι₀ ≫ P = lift (SSet.const U) (𝟙 _) := CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, lift_fst, ι₀_snd_yonedaEquiv_symm, c.src_eq])
    (by rw [Category.assoc, lift_snd, lift_snd, ι₀_fst])
  have hP₁ : ι₁ ≫ P = lift (SSet.const M) (𝟙 _) := CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, lift_fst, ι₁_snd_yonedaEquiv_symm, c.tgt_eq])
    (by rw [Category.assoc, lift_snd, lift_snd, ι₁_fst])
  have hH : (P ≫ furtherReading Q X W) ≫ pullback.snd _ _ = fst _ _ ≫ 𝟙 _ := by
    rw [Category.assoc, furtherReading_snd, lift_snd, Category.comp_id]
  have key := areNaturallyEquivalentOver_of_bijective_comp hadj hH fun J => ?_
  · rwa [Category.assoc, reassoc_of% hP₀, reassoc_of% hP₁] at key
  obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective J
  obtain ⟨E, hE, hE', hV⟩ := exists_furtherReading_value Q X W J
  let V := underlyingPullback (spreadMarked X W fun i : Labels.{u} Q.card =>
    (⟨rightLabel J.card Q.card i.down⟩ : Labels.{u} (J.card + Q.card + 1))) ≫ E
  refine ⟨V.app _ U, V.app _ M, c.map V, ?_,
    bijective_comp_tensor_value hη hB h c hc hE hE' rfl⟩
  have e : lift (SSet.const (nerveEquiv.symm J)) (𝟙 Δ[1]) ≫ P =
      s ≫ lift (𝟙 _) (SSet.const (nerveEquiv.symm J)) :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, Category.assoc, lift_fst, lift_fst, lift_snd_assoc, Category.id_comp,
        Category.comp_id])
      (by
        rw [Category.assoc, Category.assoc, lift_snd, lift_snd, lift_fst]
        exact (comp_const _ _).symm)
  have e' := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ furtherReading Q X W) e).trans
    ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) hV)))
  rw [e', SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- **Values of a family of colours near a point**: let the family be the values of a sheaf `N` over
the Ran space, and the adjunct of its values at the colours with a further label.  Then it is the
adjunct of the values of any sheaf with a mark that agrees with `N` near the point. -/
theorem areNaturallyEquivalentOver_of_further
    {h₁ h₂} {G : (⟨_, h₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h₁⟩}
    {adj : InfinityCat.Adjunction (ObjectProperty.homMk T) G}
    (hadj : adj.IsOver (pullback.snd _ _) (pullback.snd _ _))
    {N : (QCoh (ranSpread X W) : SSet.{u + 1}) _⦋0⦌}
    (hN : (underlyingPullback (markedSpread.toSpread X W _)).app _ N = M)
    {f : nerve (NewLabels.{u + 1} 0) ⟶ representationFamily X W}
    (hf : AreNaturallyEquivalentOver (representationFamily.proj X W) f
      (lift (SSet.const N) (nerveMap toLabelSet) ≫ FurtherNotions.ranReading X W))
    {f₁ : nerve (NewLabels.{u + 1} 0) ⟶ pullback (representationFamily.proj X W)
      (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))}
    (hf₁ : f₁ ≫ pullback.snd _ _ = 𝟙 _)
    (hf₁' : AreNaturallyEquivalentOver (representationFamily.proj X W) (f₁ ≫ pullback.fst _ _)
      (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union) ≫ f))
    (hfG : AreNaturallyEquivalentOver (representationFamily.proj X W) f
      (f₁ ≫ G.hom ≫ pullback.fst _ _)) :
    AreNaturallyEquivalentOver (representationFamily.proj X W) f
      (lift (SSet.const U) (𝟙 _) ≫ furtherReading Q X W ≫ G.hom ≫ pullback.fst _ _) := by
  have hr := isCoCartesianFibration_representationFamily X W
  have := hr.1
  have h₀ := areNaturallyEquivalentOver_comp_base (r := representationFamily.proj X W)
    (pullback.fst _ _) pullback.condition
      (areNaturallyEquivalentOver_furtherReading hη hB h c hc hadj)
  have e : lift (SSet.const M) (𝟙 _) ≫ furtherReading Q X W ≫ pullback.fst _ _ =
      nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union) ≫
        lift (SSet.const N) (nerveMap toLabelSet) ≫ FurtherNotions.ranReading X W := by
    have e₁ : furtherReading Q X W ≫ pullback.fst _ _ = (furtherMarks Q).reading X W :=
      pullback.lift_fst _ _ _
    have e₂ : lift (SSet.const M) (𝟙 (nerve (NewLabels.{u + 1} 0))) = lift (SSet.const N) (𝟙 _) ≫
        underlyingPullback (markedSpread.toSpread X W _) ▷ _ := by
      rw [lift_whiskerRight, SSet.const_comp, hN]
    rw [e₁, e₂, Category.assoc, LabelMarks.toSpread_reading, lift_whiskerLeft_assoc,
      Category.id_comp, comp_lift_assoc, comp_const]
    rfl
  have h₃ : AreNaturallyEquivalentOver (pullback.snd (representationFamily.proj X W) _) f₁
      (lift (SSet.const M) (𝟙 _) ≫ furtherReading Q X W) := by
    refine areNaturallyEquivalentOver_of_isPullback (.of_hasPullback _ _) hr ?_ ?_
    · rw [Category.assoc, furtherReading_snd, lift_snd, hf₁]
    · rw [Category.assoc, e]
      exact CatTransfer.areNaturallyEquivalentOver_trans hr hf₁'
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ hf)
  have h₄ := areNaturallyEquivalentOver_comp_base (r := representationFamily.proj X W)
    (m := nerveMap colour) (G.hom ≫ pullback.fst _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hadj.2.1]) h₃
  simp only [Category.assoc] at h₀ h₄
  exact CatTransfer.areNaturallyEquivalentOver_trans hr hfG
    (CatTransfer.areNaturallyEquivalentOver_trans hr h₄
      (CatTransfer.areNaturallyEquivalentOver_symm hr h₀))

omit c hc in
/-- **Sections of colours near a point**: those that are the values of a sheaf `N` over the Ran
space, and the adjuncts of their values at the colours with a further label, only depend on the
restriction of `N` to the finite subsets that contain the point. -/
theorem exists_sectionsNearPoint
    {h₁ h₂} {G : (⟨_, h₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h₁⟩}
    {adj : InfinityCat.Adjunction (ObjectProperty.homMk T) G}
    (hadj : adj.IsOver (pullback.snd _ _) (pullback.snd _ _)) :
    ∃ Φ : qcohHo.obj (op ((spreads X W).obj (all x).obj)) ⥤ hoFunctor.obj (colourSectionsOver
        (representationFamily.proj X W) (PlainOperator.moduleObject 0)),
      ∀ N s, AreNaturallyEquivalentOver (representationFamily.proj X W) (coloursAtLabels X W s)
          (lift (SSet.const N) (nerveMap toLabelSet) ≫ FurtherNotions.ranReading X W) →
        (∃ f₁ : nerve (NewLabels.{u + 1} 0) ⟶ pullback (representationFamily.proj X W)
            (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)),
          f₁ ≫ pullback.snd _ _ = 𝟙 _ ∧
          AreNaturallyEquivalentOver (representationFamily.proj X W) (f₁ ≫ pullback.fst _ _)
            (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union) ≫ coloursAtLabels X W s) ∧
          AreNaturallyEquivalentOver (representationFamily.proj X W) (coloursAtLabels X W s)
            (f₁ ≫ G.hom ≫ pullback.fst _ _)) →
        Nonempty (hoObj s ≅ Φ.obj ((sheafPullback ((spreads X W).map (toSubsets (all x).obj) ≫
          (allSpreadIso X W).hom)).obj (hoObj N))) := by
  have hr := isCoCartesianFibration_representationFamily X W
  have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject 0)
  have := quasicategory_qcoh (markedSpread X W (Labels.{u} Q.card))
  obtain ⟨L, a, ha⟩ := exists_adjunction_markPoint W (Labels.{u} Q.card) x
  obtain ⟨g, hg⟩ := (SectionFamily.isFamilyObject_values (m := nerveMap LabelledOperator.colours) hr
    (NewLabels.toFibre (PlainOperator.moduleObject 0))).exists_map_iso
      ((β_ _ _).hom ≫ furtherReading Q X W ≫ G.hom ≫ pullback.fst _ _) (by
        have h₀ := congrArg (fun F => nerveMap F) NewLabels.over_comp_colours.{u + 1}
        have h₁ := hadj.2.1
        simp only [Category.assoc]
        rw [pullback.condition, reassoc_of% h₁, reassoc_of% (furtherReading_snd Q X W),
          braiding_hom_snd_assoc]
        exact congrArg (fst _ _ ≫ ·) h₀.symm)
  refine ⟨L ⋙ (hoFunctor.map g).toFunctor, fun N s hs ⟨f₁, hf₁, hf₁', hfG⟩ => ?_⟩
  let M := (underlyingPullback (markedSpread.toSpread X W (Labels.{u} Q.card))).app _ N
  have e : (sheafPullback ((spreads X W).map (toSubsets (all x).obj) ≫
      (allSpreadIso X W).hom)).obj (hoObj N) = (sheafPullback (markPoint W _ x)).obj (hoObj M) := by
    rw [← markPoint_toSpread (Labels.{u} Q.card) x, sheafPullback_comp]
    rfl
  rw [e]
  suffices ∀ (A : qcohHo.obj (op (markedSpread X W (Labels.{u} Q.card)))) (ε : A ⟶ hoObj M),
      IsIso ((sheafPullback (markPoint W (Labels.{u} Q.card) x)).map ε) →
        Nonempty (hoObj s ≅ (hoFunctor.map g).toFunctor.obj A) from this _ _ (ha (hoObj M))
  intro A ε hε
  obtain ⟨U, rfl⟩ := HomotopyCategory.mk_surjective A
  obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq ε
  exact hg (by
    rw [lift_braiding_hom_assoc]
    exact areNaturallyEquivalentOver_of_further hη hB h c hε hadj rfl hs hf₁ hf₁' hfG)

end SatakeTheory.CoarseFunctor

end
