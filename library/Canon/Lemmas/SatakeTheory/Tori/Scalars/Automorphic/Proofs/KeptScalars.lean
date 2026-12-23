import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.KeptPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.ScalarPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ConstantTuples

/-!
# The base colours of sheaves when scalars are colours

A sheaf over an operator with a further label of the module has scalars.  Over the operator whose
scalars are colours these are the constant sheaves on the base colours, where the other colours are
forgotten.

## Main results

* `SatakeTheory.hom_ext_of_scalar`: points of the spaces over operations with scalar outputs.
* `SatakeTheory.isTransportOf_keepScalars`: the scalars are transported to the base colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- Maps to an iterated pullback are given by two of their parts if the third is unique. -/
theorem hom_ext_of_isPullback_of_unique {Z W P D A Q C O : SSet.{u + 1}} {q : W ⟶ P} {r : W ⟶ D}
    {a : P ⟶ A} {t : D ⟶ A} (hP : IsPullback q r a t) {h : P ⟶ Q} {c : P ⟶ C} {R : Q ⟶ O}
    {B : C ⟶ O} (hc : IsPullback h c R B) {v w : Z ⟶ W} (hh : v ≫ q ≫ h = w ≫ q ≫ h)
    (hr : v ≫ r = w ≫ r) (hu : ∀ d z, ∀ x y : C.obj d, B.app d x = B.app d y →
      R.app d ((w ≫ q ≫ h).app d z) = B.app d y → x = y) : v = w :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z =>
    app_ext_of_isPullback_of_unique hP hc (ConcreteCategory.congr_hom (NatTrans.congr_app hh d) z)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hr d) z) (hu d z))

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- **Points over operations with scalar outputs** are given by the operations and the algebras. -/
theorem hom_ext_of_scalar {C : SSet.{u + 1}} (τ : C ⟶ nerve ScalarOperation.{u + 1})
    {a b : C ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
    (ha : a ≫ globalOperations χ hχ = τ ≫ nerveMap (KeptOperation.toWhole _))
    (hb : b ≫ globalOperations χ hχ = τ ≫ nerveMap (KeptOperation.toWhole _))
    (h : a ≫ globalAlgebras χ hχ = b ≫ globalAlgebras χ hχ) : a = b := by
  have hc : IsPullback (globalAutomorphicPoints χ hχ).hom (globalAutomorphicPoints.toChains χ hχ)
    (reducedHeckeChains (k := k)) (nerveMap (HeckeChain.toBase χ hχ)) :=
      IsPullback.of_hasPullback _ _
  have e : pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
    (globalAutomorphicPoints χ hχ).hom ≫ snd _ _ = pullback.snd _ _ ≫ toAnimated k :=
      pullback.condition
  have hq : a ≫ pullback.fst _ _ ≫ (globalAutomorphicPoints χ hχ).hom =
      b ≫ pullback.fst _ _ ≫ (globalAutomorphicPoints χ hχ).hom :=
    CartesianMonoidalCategory.hom_ext _ _ (by simpa only [Category.assoc] using ha.trans hb.symm)
      (by simpa only [Category.assoc, e] using h =≫ toAnimated k)
  have hQ : ∀ {d} (v : (nerve HeckeOperation.{u} ⊗ animatedAlgebras k).obj d) i,
      (((reducedHeckeChains (k := k)).app d v).obj i).1 = v.1.obj i := fun _ _ => rfl
  refine hom_ext_of_isPullback_of_unique (IsPullback.of_hasPullback _ _) hc hq h
    fun d z x y f f' => chains_eq_of_scalar χ hχ f fun i => ⟨(τ.app d z).obj i, ?_⟩
  refine (congrArg (fun T : ComposableArrows (HeckeOperationWithAlgebra k) _ => (T.obj i).1)
    (f.trans f'.symm)).trans ((hQ _ i).trans ?_)
  exact congrArg (fun T : ComposableArrows HeckeOperation.{u} _ => T.obj i)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hb d) z)

end

/-- The base colours that stand for scalars, as positions of the operator with a further label. -/
abbrev constantPositions : PositionEmbedding ((furtherLabel.{u + 1} ⋙ scalarPart) ⋙ constantColours)
    (furtherLabel ⋙ toFinPtd) FactorisationOperad.toFinPtd :=
  (scalarEmbedding.comap furtherLabel).comp (Φ₁ := 𝟭 _) (π₂ := 𝟭 _) constantEmbedding

lemma isCompositeEmbedding_constantPositions : IsCompositeEmbedding (Φ₁ := 𝟭 _)
    (scalarEmbedding.comap furtherLabel.{u + 1}) constantEmbedding constantPositions :=
  fun _ _ => rfl

lemma isCompositeEmbedding_baseColours : IsCompositeEmbedding (G := baseColours)
    (Φ₁ := ColourPart.whole) colourPositions.{u} ColourPart.positions constantPositions :=
  fun _ _ => Fin.ext rfl

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

include hH in
/-- **The base colours of a sheaf over an operator whose scalars are colours** are the constant
sheaves of its scalars. -/
theorem isTransportOf_keepScalars (d : ColourPoints χ hχ) : IsTransportOf (localHeckeProj k H X)
    dropColours (pullback.fst (nerveMap furtherLabel)
      (correspondenceFamily.proj (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k)))
    (d.family ≫ globalHeckeSheaves.keepColours χ hχ)
    (pullback.snd _ _ ≫ correspondenceFamily.keep scalarEmbedding (moduleFamilyProj k)
      (keptScalarDgPoints χ hχ) (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) ≫
        constantTuples X ≫ automorphicPullback H X) := by
  obtain ⟨c, h⟩ := exists_forgottenPoints (X := X) hH
  let p := moduleFamilyProj k
  let α := keptColourDgPoints χ hχ
  have αω := keptColourDgPoints_operations χ hχ
  have αβ : α ≫ globalAlgebras χ hχ = pullback.snd _ _ ≫ localAlgebras k H X :=
    pullback.lift_snd _ _ _
  have h₁ := compositePoints_operation isCompositeEmbedding_colourPositions d.map d.map_operation α
    αω
  have h₂ := compositePoints_base isCompositeEmbedding_colourPositions d.map d.map_base α αω αβ
  have e₁ : d.family ≫ globalHeckeSheaves.keepColours χ hχ =
      correspondenceFamily.span colourPositions p _ h₁ h₂ :=
    span_keep isCompositeEmbedding_colourPositions p d.map d.map_operation d.map_base α αω αβ
  rw [e₁]
  have e₂ := span_span isCompositeEmbedding_baseColours p _ h₁ h₂ c.map c.map_operation c.map_base
  refine Eq.mp (congrArg (IsTransportOf (localHeckeProj k H X) _ _ _) (e₂.trans ?_))
    (c.isTransportOf h baseColours (correspondenceFamily.span_proj colourPositions p _ h₁ h₂).symm)
  let β := keptScalarDgPoints χ hχ
  have βω := keptScalarDgPoints_operations χ hχ
  have ββ : β ≫ globalAlgebras χ hχ = pullback.snd _ _ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
  have e₃ := snd_keep (ι₂ := scalarEmbedding) p β βω ββ furtherLabel
  have hω := comapPoints_operation β βω furtherLabel
  have hβ := comapPoints_base β ββ furtherLabel
  have γω := constantPoints_toOperation X
  have e₄ := span_keep isCompositeEmbedding_constantPositions p _ hω hβ (constantPoints X) γω
    (pullback.lift_snd _ _ _)
  have e₅ : constantTuples X ≫ automorphicPullback H X = constantSheaves X ≫ _ :=
    (Category.assoc _ _ _).symm.trans (constantTuples_ι X =≫ _)
  refine Eq.symm ((pullback.snd _ _ ≫= _ ≫= e₅).trans ((Category.assoc _ _ _).symm.trans
    ((e₃ =≫ _).trans ((Category.assoc _ _ _).symm.trans ((e₄ =≫ _).trans ?_)))))
  refine span_pullback constantPositions p _ _ _ _ _ _ (hom_ext_of_scalar (pullback.fst _ _ ≫
    nerveMap (isCompositeEmbedding_constantPositions.first ⋙
      comapOperation scalarEmbedding furtherLabel)) ?_ ?_ ?_) _ _
  · refine (Category.assoc _ _ _).trans ((_ ≫= compositePoints_operation
      isCompositeEmbedding_constantPositions _ hω _ γω).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (pullback.lift_fst _ _ _ =≫ _)
  · exact compositePoints_operation isCompositeEmbedding_baseColours _ h₁ _ c.map_operation
  · refine (Category.assoc _ _ _).trans ((_ ≫= compositePoints_base
      isCompositeEmbedding_constantPositions _ hβ _ γω (pullback.lift_snd _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (pullback.lift_snd _ _ _ =≫ _)).trans (Eq.trans ?_
      (compositePoints_base isCompositeEmbedding_baseColours _ h₂ _ c.map_operation
        c.map_base).symm)
    exact (Category.assoc _ _ _).trans (_ ≫= pullback.lift_snd _ _ _)

end SatakeTheory

end
