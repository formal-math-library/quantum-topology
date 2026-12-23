import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.FamilyPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.SectionTransformation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.UniversalTransformation

/-!
# Embeddings in sections agree where the mate is invertible

Let two families be embedded in the sections of colours, let `Φ` be a map between them and let `T`
be a transformation from the universal colours of the first embedding to those of the second one
after `Φ`.  On the objects at which `T` is invertible for all labels, the first embedding is
naturally equivalent to `Φ` followed by the second one.

See more: Lurie, *Higher algebra*, Section 4.7.4.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_map_of_isIso_mateAt`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

attribute [local instance] quasicategory_fibre

variable {E₁ E₂ R : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R} {Y₁ : ColourEmbedding q₁ r col₁} {Y₂ : ColourEmbedding q₂ r col₂} {Φ : E₁ ⟶ E₂}
  (hΦ : Φ ≫ q₂ = q₁) {T : relabelled q₁ ⊗ Δ[1] ⟶ newColours r} (T₀ : ι₀ ≫ T = Y₁.adjoint)
  (T₁ : ι₁ ≫ T = relabelledMap Φ hΦ ≫ Y₂.adjoint)
  (hT : T ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _)
  [InnerFibration (pullback.snd r (nerveMap colours))]

/-- The edge of a transformation of universal colours is invertible where the mate is. -/
theorem isInvertibleEdge_of_isIso_mateAt {S : LabelledOperator.{w}}
    (x : (fibre (pullback.snd q₁ (nerveMap relabel)) (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌)
    (h : IsIso (mateAt hΦ T₀ T₁ hT x)) :
    InfinityCat.IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (const x.1) (𝟙 Δ[1]) ≫ T))) := by
  have := quasicategory_fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm S)
  have h' := (MapEdge.isInvertibleTransformation_iff_at (fibreTransformation T hT _)
    (ι₀_fibreTransformation hT _ Y₁.isOver.2.1 T₀)
    (ι₁_fibreTransformation_comp hT _ (relabelledMap_snd hΦ) Y₂.isOver.2.1 T₁) x).2 h
  refine isInvertibleEdge_of_edge_eq ?_ (h'.map (fibre _ _).ι)
  exact Adjunction.component_edge_of_comp_ι (fibreTransformation_ι T hT _) x

/-- **The maps to sections agree on objects where the mate is invertible.** -/
theorem equivalent_map_of_isIso_mateAt (hr : IsCoCartesianFibration r)
    (hq₂ : IsCoCartesianFibration q₂)
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e)) {K : SSet.{w}}
    (a : K ⟶ E₁)
    (h : ∀ (k : K _⦋0⦌) (z : (matchedPairs q₁ (nerveMap LabelledOperator.proj) : SSet.{w}) _⦋0⦌)
      {S : LabelledOperator.{w}}
      (x : (fibre (pullback.snd q₁ (nerveMap relabel)) (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌),
      a.app _ k = z.1.1 → x.1 = Y₁.restrict.app _ z → IsIso (mateAt hΦ T₀ T₁ hT x)) :
    AreNaturallyEquivalentOver (SectionFamily.proj _ _) (a ≫ Y₁.map) (a ≫ Φ ≫ Y₂.map) := by
  have hΦ' : (a ≫ Φ) ≫ q₂ = a ≫ q₁ := by rw [Category.assoc, hΦ]
  have e₁ : a ≫ Y₁.map = SectionFamily.lift (σ := a ≫ q₁)
      (pairsMap a rfl ≫ Y₁.restrict ≫ Y₁.adjoint) (valueMap_comp_snd rfl Y₁) :=
    comp_map_eq_lift rfl Y₁
  have e₂ : a ≫ Φ ≫ Y₂.map = SectionFamily.lift (σ := a ≫ q₁)
      (pairsMap (a ≫ Φ) hΦ' ≫ Y₂.restrict ≫ Y₂.adjoint) (valueMap_comp_snd hΦ' Y₂) :=
    (Category.assoc _ _ _).symm.trans (comp_map_eq_lift hΦ' Y₂)
  rw [e₁, e₂]
  have hr' : IsCoCartesianFibration (pullback.snd r (nerveMap colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have hp : pairsMap a rfl ≫ pairsMap Φ hΦ = pairsMap (a ≫ Φ) hΦ' := by
    rw [← cancel_mono (matchedPairs _ _).ι]
    simp only [Category.assoc, pairsMap_ι, reassoc_of% pairsMap_ι, comp_whiskerRight]
  refine SectionFamily.areNaturallyEquivalentOver_lift _ _ hr' ?_
  rw [← hp, Category.assoc]
  refine CatTransfer.areNaturallyEquivalentOver_trans hr' (G := pairsMap a rfl ≫ Y₁.restrict ≫
    relabelledMap Φ hΦ ≫ Y₂.adjoint) ?_ (CatTransfer.areNaturallyEquivalentOver_comp_left _ ?_)
  · refine areNaturallyEquivalentOver_of_transformation ((pairsMap a rfl ≫ Y₁.restrict) ▷ Δ[1] ≫ T)
      (by rw [ι₀_comp_assoc, T₀, Category.assoc]) (by rw [ι₁_comp_assoc, T₁, Category.assoc])
      ?_ fun z => ?_
    · have h₁ : Y₁.adjoint ≫ pullback.snd r (nerveMap colours) = pullback.snd _ _ := Y₁.isOver.2.1
      simp only [Category.assoc, hT, whiskerRight_fst_assoc, h₁]
    · let y := Y₁.restrict.app _ ((pairsMap a rfl).app _ z)
      let S := nerveEquiv ((pullback.snd q₁ (nerveMap relabel)).app _ y)
      have hy : y ∈ (fibre (pullback.snd q₁ (nerveMap relabel)) (nerveEquiv.symm S)).obj _ :=
        (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.symm_apply_apply _).symm
      refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_of_isIso_mateAt hΦ T₀ T₁ hT ⟨y, hy⟩
        (h z.1.1 ((pairsMap a rfl).app _ z) ⟨y, hy⟩ ?_ rfl))
      · refine congrArg SSet.yonedaEquiv ?_
        rw [lift_whiskerRight_assoc, const_comp]
        rfl
      · exact (congrArg Prod.fst
          (ConcreteCategory.congr_hom (NatTrans.congr_app (pairsMap_ι rfl) (op ⦋0⦌)) z)).symm
  · have := CatTransfer.areNaturallyEquivalentOver_comp_right Y₂.adjoint Y₂.isOver.2.1
      (equivalent_restrict hΦ Y₁ Y₂ hq₂ hc)
    simpa only [Category.assoc] using this

end SatakeTheory.CoarseFunctor

end
