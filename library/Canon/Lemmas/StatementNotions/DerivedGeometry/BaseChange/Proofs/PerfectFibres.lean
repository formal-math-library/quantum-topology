import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Assembly
import Canon.InfinityCat.ExchangeEquivalence
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSheaves
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaConverse
import Canon.Lemmas.InfinityCat.Operators.ProjectionPointwise
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PerfectFibresBaseChange
import Canon.Lemmas.StatementNotions.DerivedGeometry.BaseChange.ProjectionTransport

/-!
# Base change and the projection formula for perfect morphisms

Let `f : X ⟶ Y` be a map of prestacks whose fibre products with the affines over `Y` have
compactly generated sheaves, the compact ones being the dualisable ones; `X` and `Y` are any
prestacks.  Pushforward along `f` preserves small colimits, satisfies the projection formula and
commutes with pullback along every map of prestacks to `Y` (Ben-Zvi, Francis and Nadler,
Proposition 3.10).

## Main results

* `StatementNotions.satisfiesProjectionFormula_of_perfect_fibres`: the projection formula.
* `StatementNotions.exists_pushforward_baseChange_of_perfect_fibres`: all of it together.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack
open scoped Cardinal

namespace StatementNotions

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)
  (hf : ∀ (U : Prestack k) (u₀ : U ⟶ Y),
    (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
      InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) ∧
        ∀ x : (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
          InfinityCat.IsDualisable (qcohProj (fibreProduct u₀ f)) x)

include hq hf in
/-- **The projection formula along the path replacement** of a map with perfect fibres: over each
slice of the base pushforward commutes with pullback and satisfies it, the slice being affine. -/
theorem isIso_projectionMap_proj {Γ}
    (adjC : Prestack.colourPullback hq (fibreProduct.fst (𝟙 Y) f) ⊣ Γ) (B A) :
    IsIso (adjC.projectionMap B A) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have := quasicategory_dgPoints Y
  have hT := isEquivalence_toAnimated k
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_proj_of_perfect_fibres hq f hf
  have hP : HasPointwisePushforward (fibreProduct.fst (𝟙 Y) f) :=
    LanglandsSpectral.hasPointwisePushforward_proj_of_perfect_fibres hq f hf
  let r := fun z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ => pointSlice.toBase Y z.1.1
  refine Operators.isIso_projectionMap_of_pointwise (Y := qcohMonoidal hq Y)
    (X₁ := qcohMonoidal hq (fibreProduct (𝟙 Y) f))
    (Prestack.isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst (𝟙 Y) f))
    (ι := (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (C' := fun z => qcohMonoidal hq (pointSlice Y z.1.1))
    (D' := fun z => qcohMonoidal hq (fibreProduct (r z ≫ 𝟙 Y) f))
    (fun z => Prestack.isSymmetricMonoidalFunctor_pullback hq (r z))
    (fun z => Prestack.isSymmetricMonoidalFunctor_pullback hq
      (fibreProduct.mapLeft (g := f) (r z) rfl))
    (fun z => Prestack.isSymmetricMonoidalFunctor_pullback hq
      (fibreProduct.fst (r z ≫ 𝟙 Y) f)) adj
    (fun z => by rw [← pullback_comp, ← pullback_comp, (exists_fibreProduct_slice (r z) (𝟙 Y) f).1])
    (fun {M N} d hd => isIso_of_forall_pullback hq r
      (fun z => ⟨z, _, pointSlice.dgPointsMap_identityDGPoint Y z⟩) d hd)
    (fun z => ?_) adjC B A
  have := quasicategory_dgPoints (pointSlice Y z.1.1)
  have hy := pointSlice.isStronglyInitial_identityDGPoint Y z hT
  have h := hf _ (r z ≫ 𝟙 Y) ⟨_, hy⟩
  obtain ⟨G', adj', hG'⟩ :=
    exists_pushforward_fst_of_isStronglyInitial hq hy (r z ≫ 𝟙 Y) f h.1 h.2
  obtain ⟨w, hsq⟩ := exists_fibreProduct_slice (r z) (𝟙 Y) f
  have hQ : underlyingPullback (fibreProduct.fst (𝟙 Y) f) ≫
      underlyingPullback (fibreProduct.mapLeft (g := f) (r z) rfl) =
        underlyingPullback (r z) ≫ underlyingPullback (fibreProduct.fst (r z ≫ 𝟙 Y) f) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  exact ⟨G', adj', Adjunction.isExchangeEquivalence_of_isStronglyFinal adj adj'
      (ObjectProperty.homMk (underlyingPullback (r z)))
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.mapLeft (g := f) (r z) rfl))) hQ
      (fun x => isStronglyFinal_mapSquare_counitObject hq.1 (fibreProduct.fst (𝟙 Y) f) rfl hq₁ hP
        adj (pointSlice.leftFibrations_dgPointsMap Y _) hsq hQ x),
    satisfiesProjectionFormula_underlyingPullback_of_affine hq
      (pointSlice.isEquivalence_underlyingEvaluation Y z hT hq.1)
      (fibreProduct.fst (r z ≫ 𝟙 Y) f) adj' hG'⟩

include hf in
/-- **The projection formula for a map with perfect fibres over affines.** -/
theorem satisfiesProjectionFormula_of_perfect_fibres
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adj : InfinityCat.Adjunction (Prestack.qcatPullback hq f) G) :
    SatisfiesProjectionFormula
      (Prestack.isSymmetricMonoidalFunctor_pullback hq f) adj := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  let π := fibreProduct.fst (𝟙 Y) f
  let ι := pathReplacement.incl f
  obtain ⟨G₁, adj₁, -⟩ := exists_cocontinuous_pushforward_proj_of_perfect_fibres hq f hf
  let hs := fun {U V : Prestack k} (φ : U ⟶ V) =>
    Prestack.isSymmetricMonoidalFunctor_pullback hq φ
  have := isLeftAdjoint_colourFunctor (hs π) adj₁
  have := isLeftAdjoint_colourFunctor (hs f) adj
  let adjP := CategoryTheory.Adjunction.ofIsLeftAdjoint (Prestack.colourPullback hq π)
  let adjF := CategoryTheory.Adjunction.ofIsLeftAdjoint (Prestack.colourPullback hq f)
  obtain ⟨e, hmon, -⟩ := exists_strictColourSquare (hs π) (hs (𝟙 Y)) (hs ι) (hs f)
    (by rw [pullback_id, Category.id_comp, ← pullback_comp]
        exact congrArg Prestack.pullback (pathReplacement.incl_proj f).symm)
  have : (sheafPullback (𝟙 Y)).IsEquivalence := by
    rw [show sheafPullback (𝟙 Y) = (qcohHo.map (𝟙 Y).op).toFunctor from rfl,
      op_id, qcohHo.map_id]
    exact inferInstanceAs (𝟭 _).IsEquivalence
  have : (sheafPullback ι).IsEquivalence := isEquivalence_qcohHo_map_incl f
  have := LanglandsSpectral.isEquivalence_colourPullback hq (𝟙 Y)
  have := LanglandsSpectral.isEquivalence_colourPullback hq ι
  exact satisfiesProjectionFormula_of_isIso_projectionMap (hs f) adj adjF
    (isIso_projectionMap_of_equivalences adjP adjF e
      (isIso_projectionMap_proj hq f hf adjP))

include hf in
/-- **Base change and the projection formula for a map with perfect fibres over affines**: pullback
has a right adjoint, every right adjoint preserves small colimits and satisfies the projection
formula, and commutes with pullback along every map of prestacks to the base. -/
theorem exists_pushforward_baseChange_of_perfect_fibres :
    ∃ (hY₀ : Quasicategory (QCoh Y : SSet.{u + 1})) (hX₀ : Quasicategory (QCoh X : SSet.{u + 1}))
      (hCY : IsSymmetricMonoidal (qcohProj Y)) (hCX : IsSymmetricMonoidal (qcohProj X))
      (hs : IsSymmetricMonoidalFunctor ⟨_, qcohProj Y, hCY⟩ ⟨_, qcohProj X, hCX⟩
        (Prestack.pullback f)),
      let F : (⟨_, hY₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX₀⟩ :=
        ObjectProperty.homMk (underlyingPullback f)
      (∃ G, Nonempty (InfinityCat.Adjunction F G)) ∧
      ∀ (G : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY₀⟩) (adj : InfinityCat.Adjunction F G),
        SSet.PreservesSmallColimits.{u} G.hom ∧
        SatisfiesProjectionFormula hs adj ∧
        ∀ (Y' : Prestack k) (g : Y' ⟶ Y),
          ∃ (hY' : Quasicategory (QCoh Y' : SSet.{u + 1}))
            (hX' : Quasicategory (QCoh (Prestack.fibreProduct g f) : SSet.{u + 1})),
            let f' : (⟨_, hY'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX'⟩ :=
              ObjectProperty.homMk (underlyingPullback (Prestack.fibreProduct.fst g f))
            (∃ G', Nonempty (InfinityCat.Adjunction f' G')) ∧
            ∀ G' (adj' : InfinityCat.Adjunction f' G'),
              IsExchangeEquivalence adj adj' (ObjectProperty.homMk (underlyingPullback g))
                (ObjectProperty.homMk (underlyingPullback (Prestack.fibreProduct.snd g f)))
                (Prestack.fibreProduct.pullbackTransformation g f) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have hX₀ : Quasicategory (QCoh X : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq X)).property
  have hY₀ : Quasicategory (QCoh Y : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq Y)).property
  obtain ⟨G₀, ⟨adj₀⟩, hG₀⟩ := exists_cocontinuous_pushforward_of_perfect_fibres f hf hX₀ hY₀
  refine ⟨hY₀, hX₀, isSymmetricMonoidal_qcohProj hq Y, isSymmetricMonoidal_qcohProj hq X,
    isSymMonFunctor_pullback hq f, ⟨G₀, ⟨adj₀⟩⟩, fun G adj => ⟨?_, ?_, fun Y' g => ?_⟩⟩
  · exact preservesSmallColimits_of_areNaturallyEquivalent
      (fun K hK => hasColimitsOfShape_of_isCocomplete (qcoh_stable_cocomplete hq.1
        exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
        exists_adjunction_baseChange Y).2.1 hK) hG₀
      (adj₀.areNaturallyEquivalent_right adj (areNaturallyEquivalent_refl _))
  · exact satisfiesProjectionFormula_of_perfect_fibres hq f hf adj
  · refine ⟨(underlyingQCat (qcohMonoidal hq Y')).property,
      (underlyingQCat (qcohMonoidal hq (Prestack.fibreProduct g f))).property, ?_,
      fun G' adj' => ?_⟩
    · exact exists_adjunction_fst f g hq.1 (hq.1.of_isPullback isPullback_moduleOneProj)
        (isEquivalence_toAnimated k)
        (fun Z g₀ z _ => LanglandsSpectral.hasPointwisePushforward_fst_slice hq f hf Z g₀ z) _ _
    · obtain ⟨G₁, adj₁, -⟩ := exists_cocontinuous_pushforward_proj_of_perfect_fibres hq f hf
      exact isExchangeEquivalence_fibreProduct f g hq
        (LanglandsSpectral.hasPointwisePushforward_proj_of_perfect_fibres hq f hf) adj adj₁ adj'

end StatementNotions
