import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ChangeOfGroup
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.QuotientCriterion
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.UniversalPairs

/-!
# Quotient stacks and smaller groups, over strict maps of classifying stacks

Let a homomorphism of affine algebraic groups `G' → G` induce a left fibration of classifying
stacks `BG' → BG`, strictly over the homomorphism.  The base change of the quotient stack of
`Spec R` by `G` is the quotient stack of `Spec R` by `G'`.

## Main definitions and results

* `MainEquivalence.translationFunctor`: a homomorphism on the points of the groups.
* `MainEquivalence.torsorSlice_snd_map`: arrows out of trivial torsors, along a homomorphism.
* `MainEquivalence.IsAffineQuotient.exists_of_isPullback_of_strict`: the base change.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry MonoidalCategory
open InfinityCat.LeftLocalization InfinityCat.mappingFibration SatakeTheory.DerivedFoundations

noncomputable section

namespace MainEquivalence

variable {k H H' : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (ψ : H →ₐc[k] H')

/-- A homomorphism of groups on the points of the groups. -/
def translationFunctor : Translation k H' ⥤ Translation k H where
  obj b := ⟨b.base, pointsPrecomp ψ b.base (Translation.groupPoint b)⟩
  map {b b'} f := ⟨f.base, pointsPrecomp ψ b'.base f.elem,
    (congrArg (pointsPrecomp ψ b'.base f.elem * ·)
      (pointsMap_pointsPrecomp ψ f.base (Translation.groupPoint b))).trans
        ((map_mul (pointsPrecomp ψ b'.base) f.elem _).symm.trans
          (congrArg (pointsPrecomp ψ b'.base) (Translation.act_groupPoint f)))⟩
  map_id b := ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (pointsPrecomp ψ b.base))
  map_comp {_ _ c} f g := ActedFunctor.QuotientPoint.Hom.ext rfl
    ((map_mul (pointsPrecomp ψ c.base) g.elem _).trans
      (congrArg (pointsPrecomp ψ c.base g.elem * ·) (pointsMap_pointsPrecomp ψ g.base f.elem).symm))

/-- The arrows from the identity point to the points of the groups, along a homomorphism. -/
theorem transformationFunctor_originArrow_comp :
    transformationFunctor (Translation.originArrow H') ⋙ (classifyingFunctor ψ).toFunctor =
      (𝟭 (Fin 2)).prod (translationFunctor ψ) ⋙
        transformationFunctor (Translation.originArrow H) := by
  let G := (classifyingFunctor ψ).toFunctor
  refine CategoryTheory.Functor.hext (fun ⟨i, b⟩ => ?_) fun ⟨i, b⟩ ⟨i', b'⟩ ⟨f, g⟩ => ?_
  · fin_cases i <;> rfl
  · have hf := leOfHom f
    obtain rfl : f = homOfLE hf := Subsingleton.elim _ _
    fin_cases i <;> fin_cases i'
    · exact heq_of_eq ((G.map_comp _ _).trans (congrArg₂ (· ≫ ·) (G.map_id _) (G.map_id _)))
    · exact heq_of_eq (G.map_comp _ _)
    · exact absurd hf (not_le_of_gt Nat.zero_lt_one)
    · exact heq_of_eq ((G.map_comp _ _).trans (congrArg (· ≫ G.map _) (G.map_id _)))

/-- The homotopy from the identity point to the points of the groups, along a homomorphism. -/
theorem nerveHomotopy_originArrow_comp :
    nerveHomotopy (Translation.originArrow H') ≫ nerveMap (classifyingFunctor ψ).toFunctor =
      (nerveMap (translationFunctor ψ) ▷ Δ[1]) ≫ nerveHomotopy (Translation.originArrow H) := by
  ext n ⟨σ, t⟩
  exact congrArg ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ ·)
    (transformationFunctor_originArrow_comp ψ)

variable {ψ} {S S' : Over (animatedAlgebras k)} {η : classifyingPoints k H ⟶ S}
  {η' : classifyingPoints k H' ⟶ S'} {j : S' ⟶ S}

/-- The arrows out of the trivial torsors, along a homomorphism. -/
theorem torsorSlice_snd_map (h : η' ≫ j = classifyingPointsMap ψ ≫ η) :
    (torsorSlice H' η' ≫ pullback.snd _ _) ≫ (ihom (Δ[1] : SSet.{u + 1})).map j.left =
      nerveMap (translationFunctor ψ) ≫ torsorSlice H η ≫ pullback.snd _ _ := by
  have e : nerveHomotopy (Translation.originArrow H') ≫ η'.left ≫ j.left =
      (nerveMap (translationFunctor ψ) ▷ Δ[1]) ≫ nerveHomotopy (Translation.originArrow H) ≫
        η.left :=
    (congrArg (nerveHomotopy (Translation.originArrow H') ≫ ·)
      (congrArg CommaMorphism.left h)).trans (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ η.left) (nerveHomotopy_originArrow_comp ψ))).trans (Category.assoc _ _ _))
  rw [torsorSlice, torsorSlice, sliceLift, sliceLift, pullback.lift_snd, pullback.lift_snd,
    ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left]
  exact congrArg MonoidalClosed.curry (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans e))).trans
      (BraidedCategory.braiding_naturality_right_assoc _ _ _).symm)

section Slices

variable {B B' Z Z' : SSet.{u}} {f : Z ⟶ B} {f' : Z' ⟶ B'} {p : Z' ⟶ Z} {j : B' ⟶ B}

/-- The fibres over arrows out of a point and out of its image. -/
theorem exists_rlp_sliceEnd (sq : IsPullback p f' f j) (hj : leftFibrations j) (v' : B' _⦋0⦌) :
    ∃ T : pullback f' (sliceEnd v') ⟶ pullback f (sliceEnd (j.app _ v')),
      (MorphismProperty.monomorphisms SSet.{u}).rlp T ∧
        T ≫ pullback.fst _ _ = pullback.fst _ _ ≫ p ∧
          T ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
            pullback.snd _ _ ≫ pullback.snd _ _ ≫ (ihom (Δ[1] : SSet.{u})).map j := by
  have hs := sliceMap_sliceEnd j v'
  let T : pullback f' (sliceEnd v') ⟶ pullback f (sliceEnd (j.app _ v')) :=
    pullback.lift (pullback.fst _ _ ≫ p) (pullback.snd _ _ ≫ sliceMap j v')
      (((Category.assoc _ _ _).trans (congrArg (pullback.fst f' _ ≫ ·) sq.w)).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) pullback.condition)).trans
          (((Category.assoc _ _ _).trans (congrArg (pullback.snd f' _ ≫ ·) hs.symm)).trans
            (Category.assoc _ _ _).symm)))
  have h₁ : T ≫ pullback.fst _ _ = pullback.fst _ _ ≫ p := pullback.lift_fst _ _ _
  have h₂ : T ≫ pullback.snd _ _ = pullback.snd _ _ ≫ sliceMap j v' := pullback.lift_snd _ _ _
  have h := (IsPullback.of_hasPullback f' (sliceEnd v')).paste_horiz sq
  rw [← h₁, ← hs] at h
  refine ⟨T, MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (h.of_right h₂ (IsPullback.of_hasPullback f (sliceEnd (j.app _ v')))).flip
      (rlp_sliceMap hj v'), h₁, ?_⟩
  rw [reassoc_of% h₂, sliceMap, pullback.lift_snd]

/-- Strongly initial points of fibres over arrows out of equal points. -/
theorem isStronglyInitial_of_sliceEnd {v w : B _⦋0⦌} (h : v = w)
    {y : (pullback f (sliceEnd v) : SSet.{u}) _⦋0⦌} {z : (pullback f (sliceEnd w) : SSet.{u}) _⦋0⦌}
    (h₁ : (pullback.fst f (sliceEnd v)).app _ y = (pullback.fst f (sliceEnd w)).app _ z)
    (h₂ : (pullback.snd f (sliceEnd v) ≫ pullback.snd (SSet.const v) (arrowSource B)).app _ y =
      (pullback.snd f (sliceEnd w) ≫ pullback.snd (SSet.const w) (arrowSource B)).app _ z)
    (hz : IsStronglyInitial z) : IsStronglyInitial y := by
  subst h
  obtain rfl : y = z := pullback_app_ext h₁ (pullback_app_ext
    (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)) h₂)
  exact hz

end Slices

section Quotients

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H R H' R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing H'] [HopfAlgebra k H'] [CommRing R'] [Algebra k R'] {c : AffineCoaction k H R}
  {c' : AffineCoaction k H' R'} {ψ : H →ₐc[k] H'} {a : R →ₐ[k] R'}
  {BG Z BG' Z' : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {η' : classifyingPoints k H' ⟶ BG'.obj}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
  {j : BG' ⟶ BG} {p : Z' ⟶ Z} {f' : Z' ⟶ BG'}

/-- **The quotient stack by a smaller group**: over a strict map of classifying stacks that is a
left fibration, the base change of the quotient stack of `Spec R` is a quotient stack of
`Spec R`. -/
theorem IsAffineQuotient.exists_of_isPullback_of_strict [CharZero k] [Algebra.FiniteType k H]
    [Algebra.FiniteType k H'] (hη : IsClassifyingStack k H η) (h : IsAffineQuotient η c ζ f)
    (hη' : IsClassifyingStack k H' η') (hj : leftFibrations (Prestack.Hom.points j))
    (hjη : η' ≫ j.hom = classifyingPointsMap ψ ≫ η) (ha : Function.Bijective a)
    (hc : c'.coact.comp a = (Algebra.TensorProduct.map (ψ : H →ₐ[k] H') a).comp c.coact)
    (sq : IsPullback (Prestack.Hom.points p) (Prestack.Hom.points f') (Prestack.Hom.points f)
      (Prestack.Hom.points j)) :
    ∃ ζ', IsAffineQuotient η' c' ζ' f' := by
  let E := (quotientMapAlong hc).toFunctor
  have e : (nerveMap E ≫ ζ.left) ≫ Prestack.Hom.points f =
      (nerveMap (affineAction c').torsorFunctor ≫ η'.left) ≫ Prestack.Hom.points j :=
    ((Category.assoc _ _ _).trans (congrArg (nerveMap E ≫ ·) h.comp_points)).trans
      ((Category.assoc _ _ _).trans (congrArg (nerveMap (affineAction c').torsorFunctor ≫ ·)
        (congrArg CommaMorphism.left hjη))).symm
  let ζ' : (ClassicalPrestack.quotient (affineAction c')).animatedPoints ⟶ Z'.obj :=
    Over.homMk (sq.lift _ _ e) ((congrArg (sq.lift _ _ e ≫ ·) (Over.w f'.hom).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ BG'.obj.hom) (sq.lift_snd _ _ e)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w η')).trans rfl)))))
  have hζ₁ : ζ'.left ≫ Prestack.Hom.points p = nerveMap E ≫ ζ.left := sq.lift_fst _ _ e
  have hζ₂ : ζ'.left ≫ Prestack.Hom.points f' =
      nerveMap (affineAction c').torsorFunctor ≫ η'.left := sq.lift_snd _ _ e
  have hf' : leftFibrations (Prestack.Hom.points f') :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq h.leftFibrations_points
  have hZ' : IsDerivedStack Z'.obj := by
    have hX : IsDerivedStack (Over.mk (j.hom.left ≫ BG.obj.hom)) := (Over.w j.hom).symm ▸ hη'.2.1
    refine isDerivedStack_of_rlp (Q := Over.mk (pullback.snd f.hom.left j.hom.left ≫
      j.hom.left ≫ BG.obj.hom)) (Over.homMk sq.isoPullback.hom ?_) ?_
        (isDerivedStack_pullback f.hom h.leftFibrations_points h.isUniversalMapTo.2.1 hη.2.1
          j.hom.left hj hX)
    · exact (sq.isoPullback_hom_snd_assoc _).trans
        ((congrArg (Prestack.Hom.points f' ≫ ·) (Over.w j.hom)).trans (Over.w f'.hom))
    · exact MorphismProperty.of_isIso _ sq.isoPullback.hom
  refine ⟨ζ', isUniversalMapTo_of_framedPoint hη' hZ' hf' hζ₂ ?_, hf', hζ₂⟩
  obtain ⟨T, hT, hT₁, hT₂⟩ := exists_rlp_sliceEnd sq hj (torsorVertex H' η')
  refine (isStronglyInitial_app_iff_of_trivialFibration hT _).1 ?_
  have : IsIso (CommAlgCat.ofHom a) := (CommAlgCat.isoMk (AlgEquiv.ofBijective a ha)).isIso_hom
  let F := framedFibreMap η' ζ' f'.hom hζ₂
  let F₀ := framedFibreMap η ζ f.hom h.comp_points
  let Q₁ := (ClassicalPrestack.quotientMap (affineAction c').framedFst).toFunctor
  let Q₂ := (ClassicalPrestack.quotientMap (affineAction c').framedSnd).toFunctor
  have e₁ : F.left ≫ T ≫ pullback.fst _ _ = nerveMap Q₁ ≫ nerveMap E ≫ ζ.left :=
    (congrArg (F.left ≫ ·) hT₁).trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Prestack.Hom.points p) (pullback.lift_fst _ _ _))).trans
        ((Category.assoc _ _ _).trans (congrArg (nerveMap Q₁ ≫ ·) hζ₁)))
  have e₂ : F.left ≫ T ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
      nerveMap Q₂ ≫ nerveMap (translationFunctor ψ) ≫ torsorSlice H η ≫ pullback.snd _ _ :=
    (congrArg (F.left ≫ ·) hT₂).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (nerveMap Q₂ ≫ ·) ((Category.assoc _ _ _).symm.trans
          (torsorSlice_snd_map hjη))))))
  let u : (affineAction c).framed.QuotientPoint := ⟨_, (CommAlgCat.ofHom a, 1)⟩
  have f₁ : F₀.left ≫ pullback.fst _ _ =
      nerveMap (ClassicalPrestack.quotientMap (affineAction c).framedFst).toFunctor ≫ ζ.left :=
    pullback.lift_fst _ _ _
  have f₂ : F₀.left ≫ pullback.snd _ _ =
      nerveMap (ClassicalPrestack.quotientMap (affineAction c).framedSnd).toFunctor ≫
        torsorSlice H η := pullback.lift_snd _ _ _
  refine isStronglyInitial_of_sliceEnd (SatakeTheory.MainEquivalence.app_torsorVertex hjη) ?_ ?_
    (h.isStronglyInitial_framedFibreMap hη (CommAlgCat.ofHom a))
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋0⦌)) _).trans (Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app f₁ (op ⦋0⦌)) (ComposableArrows.mk₀ u)).symm)
    exact congrArg (ζ.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ (op ⦋0⦌)) _).trans (congrArg
      ((pullback.snd (SSet.const (torsorVertex H η)) (arrowSource _)).app (op ⦋0⦌)) (Eq.trans ?_
        (ConcreteCategory.congr_hom (NatTrans.congr_app f₂ (op ⦋0⦌))
          (ComposableArrows.mk₀ u)).symm))
    exact congrArg ((torsorSlice H η).app (op ⦋0⦌)) (ComposableArrows.ext₀
      (congrArg (fun g => (⟨_, g⟩ : Translation k H)) (map_one (pointsPrecomp ψ _))))

end Quotients

end MainEquivalence

end
