import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.SurfacePerfect
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.StrictBaseChange
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.StacksWithLoops
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.UniversalModel

/-!
# Quotient stacks along a homomorphism of groups

Let `G' → G` be a homomorphism of affine groups. A quotient stack `[Spec R / G]` lies over the
classifying stack of `G`. Its base change to the classifying stack of `G'` is `[Spec R / G']`. The
map of classifying stacks need only be induced by the homomorphism up to homotopy: it is replaced by
a left fibration, for which the statement is `IsAffineQuotient.exists_of_isPullback_of_strict`.

## Main results

* `MainEquivalence.IsAffineQuotient.exists_of_isPullback`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry HopfAlgebra InfinityCat SatakeTheory.DerivedFoundations
open SSet
open scoped TensorProduct

namespace MainEquivalence

variable {k H R H' R' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [CommRing R'] [Algebra k R'] {c : AffineCoaction k H R}
  {c' : AffineCoaction k H' R'} {ψ : H →ₐc[k] H'} {a : R →ₐ[k] R'} {BG Z BG' Z' : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {η' : classifyingPoints k H' ⟶ BG'.obj}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
  {j : BG' ⟶ BG} {p : Z' ⟶ Z} {f' : Z' ⟶ BG'}

/-- **Quotient stacks along a homomorphism of groups.** The inverse image of the quotient of an
affine scheme by `G` along `BG' → BG` is its quotient by `G'`. -/
theorem IsAffineQuotient.exists_of_isPullback (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) (hη' : IsClassifyingStack k H' η')
    (hj : IsInducedClassifyingMap ψ η' η j) (ha : Function.Bijective a)
    (hc : c'.coact.comp a = (Algebra.TensorProduct.map (ψ : H →ₐ[k] H') a).comp c.coact)
    (sq : IsPullback (Prestack.Hom.points p) (Prestack.Hom.points f') (Prestack.Hom.points f)
      (Prestack.Hom.points j)) :
    ∃ ζ', IsAffineQuotient η' c' ζ' f' := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨W, φ, e, η₁, hφ, he, heφ, hη₁, hηφ, hηη⟩ :=
    SatakeTheory.MainEquivalence.exists_universalModel hη' hη.1 (f := j.hom)
      (g := classifyingPointsMap ψ ≫ η) hj
  let W' : Prestack k := ⟨W, hη₁.1⟩
  let φ' : W' ⟶ BG := ObjectProperty.homMk φ
  have hf₁ : leftFibrations (pullback.snd (Prestack.Hom.points f) φ.left) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ h.leftFibrations_points
  let Z₁ : Prestack k := ⟨Over.mk (pullback.snd (Prestack.Hom.points f) φ.left ≫ W.hom),
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hf₁ hη₁.1⟩
  let f₁ : Z₁ ⟶ W' := ObjectProperty.homMk (Over.homMk (pullback.snd _ _))
  let p₁ : Z₁ ⟶ Z := ObjectProperty.homMk (Over.homMk (pullback.fst _ _)
    ((congrArg (pullback.fst _ _ ≫ ·) (Prestack.Hom.points_proj f).symm).trans
      ((pullback.condition_assoc BG.proj).trans (congrArg (pullback.snd _ _ ≫ ·) (Over.w φ)))))
  obtain ⟨ζ₁, h₁⟩ := h.exists_of_isPullback_of_strict (p := p₁) (f' := f₁) (j := φ') hη hη₁ hφ hηφ
    ha hc (IsPullback.of_hasPullback _ _)
  -- the fibre product over the given classifying stack
  have hw : Prestack.Hom.points p ≫ Prestack.Hom.points f =
      (Prestack.Hom.points f' ≫ e.left) ≫ φ.left :=
    sq.w.trans ((congrArg (Prestack.Hom.points f' ≫ ·) (congrArg CommaMorphism.left heφ).symm).trans
      (Category.assoc _ _ _).symm)
  let E : Z'.obj ⟶ Z₁.obj := Over.homMk (pullback.lift _ _ hw)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.hom) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (Prestack.Hom.points f' ≫ ·) (Over.w e)).trans
        (Prestack.Hom.points_proj f')))))
  have sq' : IsPullback E.left (Prestack.Hom.points f') (Prestack.Hom.points f₁) e.left := by
    refine .of_right (h₁₂ := pullback.fst _ _) (h₂₂ := φ.left) ?_ (pullback.lift_snd _ _ hw)
      (IsPullback.of_hasPullback _ _)
    rw [show E.left ≫ pullback.fst _ _ = Prestack.Hom.points p from pullback.lift_fst _ _ hw,
      show e.left ≫ φ.left = Prestack.Hom.points j from congrArg CommaMorphism.left heφ]
    exact sq
  have : Quasicategory BG'.obj.left := quasicategory_of_leftFibrations BG'.property
  have : Quasicategory W.left := quasicategory_of_leftFibrations hη₁.1
  have hE : InfinityCat.IsEquivalence E.left := by
    obtain ⟨-, -, g, -, hg⟩ := id he.isEquivalence
    exact ((leftFibrations.isCoCartesianFibration hf₁).exists_isEquivalence_lift_of_isPullback
      sq' he.isEquivalence hg.symm).1
  let t : (ClassicalPrestack.quotient (affineAction c')).animatedPoints ⟶ classifyingPoints k H' :=
    Over.homMk (nerveMap (affineAction c').torsorFunctor) rfl
  have hζ₁ : AreNaturallyEquivalentOver W.hom (ζ₁ ≫ f₁.hom).left (t ≫ η' ≫ e).left := by
    rw [show (ζ₁ ≫ f₁.hom).left = t.left ≫ η₁.left from h₁.comp_points]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left t.left
      (CatTransfer.areNaturallyEquivalentOver_symm
        (leftFibrations.isCoCartesianFibration hη₁.1) hηη)
  obtain ⟨ζ₂, hζ, hζζ⟩ := exists_comp_eq_of_areNaturallyEquivalentOver (φ := f₁.hom) hf₁ Z₁.property
    hζ₁
  let ζ' : (ClassicalPrestack.quotient (affineAction c')).animatedPoints ⟶ Z'.obj :=
    Over.homMk (sq'.lift ζ₂.left (t ≫ η').left (congrArg CommaMorphism.left hζ))
      ((congrArg (_ ≫ ·) (Prestack.Hom.points_proj f').symm).trans
        ((sq'.lift_snd_assoc _ _ _ _).trans (Over.w (t ≫ η'))))
  have hζE : ζ' ≫ E = ζ₂ := Over.OverMorphism.ext (sq'.lift_fst _ _ _)
  refine ⟨ζ', ⟨Z'.property, ?_, fun V hV hPV ↦ ?_⟩, ?_, sq'.lift_snd _ _ _⟩
  · exact (Prestack.isDerivedStack_iff_of_isEquivalenceOver E (hE.isEquivalenceOver
      (leftFibrations.isCoCartesianFibration Z'.property)
      (leftFibrations.isCoCartesianFibration Z₁.property) (Over.w E))).2 h₁.isUniversalMapTo.2.1
  · refine IsLocalAlong.of_comp_right (isLocalAlong_of_isEquivalence E hE hV) ?_
    rw [hζE]
    exact .of_areNaturallyEquivalentOver hV hζζ (h₁.isUniversalMapTo.2.2 V hV hPV)
  · exact MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq h.leftFibrations_points

end MainEquivalence

end
