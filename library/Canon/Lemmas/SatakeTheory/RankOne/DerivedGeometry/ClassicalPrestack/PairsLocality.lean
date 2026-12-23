import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ExtensionPoints
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation
import Canon.Lemmas.InfinityCat.PathFibreProduct.UnitFibreSplit
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.ProductUniversal

/-!
# Stackification commutes with products

Let `η` and `η'` be universal maps from the points of two prestacks in groupoids to derived
stacks.  The pairs of points over the same algebras map to the product of the stacks, and derived
stacks into which maps form derived stacks are local along this map: the points extend to all
animated algebras without changing the pairs over ordinary algebras, and stackification commutes
with products with such an extension.

## Main results

* `SSet.IsLocalAlong.of_areNaturallyEquivalentOver`: locality only depends on the homotopy class.
* `InfinityCat.areNaturallyEquivalentOver_pairs`: homotopic components give homotopic pairs.
* `DerivedGeometry.ClassicalPrestack.isLocalAlong_pairs_of_isUniversalMapTo`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.mappingFibration
  InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.SSet

variable {B : SSet.{u}}

/-- Locality along a map only depends on its homotopy class over the base. -/
theorem IsLocalAlong.of_areNaturallyEquivalentOver [Quasicategory B] {T T' W : Over B}
    (hW : leftFibrations W.hom) {f g : T ⟶ T'}
    (h : AreNaturallyEquivalentOver T'.hom f.left g.left) (hf : IsLocalAlong f W) :
    IsLocalAlong g W := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  rw [Over.w f] at hH
  rw [isLocalAlong_iff_isEquivalence_precomp] at hf ⊢
  exact hf.of_areNaturallyEquivalent (areNaturallyEquivalent_precomp hW H h₀ h₁ hH)

end SatakeTheory.RankOne.SSet

namespace SatakeTheory.RankOne.InfinityCat

variable {S : SSet.{u}} [Quasicategory S] {M N : Over S}

/-- Maps into a product over the base with homotopic components are homotopic over the base. -/
theorem areNaturallyEquivalentOver_pairs (hM : leftFibrations M.hom) (hN : leftFibrations N.hom)
    {A : SSet.{u}} {F G : A ⟶ pullback M.hom N.hom}
    (h₁ : AreNaturallyEquivalentOver M.hom (F ≫ pullback.fst M.hom N.hom)
      (G ≫ pullback.fst M.hom N.hom))
    (h₂ : AreNaturallyEquivalentOver N.hom (F ≫ pullback.snd M.hom N.hom)
      (G ≫ pullback.snd M.hom N.hom)) :
    AreNaturallyEquivalentOver (pullback.snd M.hom N.hom ≫ N.hom) F G := by
  obtain ⟨-, H, a₀, a₁, aH, -⟩ := h₁
  obtain ⟨-, K, b₀, b₁, bK, -⟩ := h₂
  refine areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk ((F ≫ pullback.snd M.hom N.hom) ≫ N.hom))
    (Q := Over.mk (pullback.snd M.hom N.hom ≫ N.hom))
    (SSet.leftHornInclusions.{u}.rlp.comp_mem _ _
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _ hM) hN)
    (pullback.lift H K (by
      rw [aH, bK, Category.assoc, Category.assoc, pullback.condition])) ?_ ?_
    ((pullback.lift_snd_assoc _ _ _ _).trans bK)
  · exact pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans a₀))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans b₀))
  · exact pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans a₁))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans b₁))

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k) {Y : ClassicalPrestack k}
  {P : SSet.{u + 1}} {q₁ : P ⟶ X.points} {q₂ : P ⟶ Y.points}

/-- The pairs of points over the same algebras as pairs of a point and a point of an
extension. -/
theorem isLocalOver_pairs_extension (sq : IsPullback q₂ q₁ Y.pointsProjection X.pointsProjection)
    {D : Over (animatedAlgebras k : SSet.{u + 1})} (hD : leftFibrations D.hom)
    (i : Y.animatedPoints ⟶ D)
    (hi : ∀ W : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations W.hom →
      IsLocalAlong i W)
    (φ : P ⟶ pullback X.animatedPoints.hom D.hom)
    (hφ₁ : φ ≫ pullback.fst X.animatedPoints.hom D.hom = q₁)
    (hφ₂ : φ ≫ pullback.snd X.animatedPoints.hom D.hom = q₂ ≫ i.left)
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom) :
    IsLocalOver W φ (pullback.snd X.animatedPoints.hom D.hom ≫ D.hom) := by
  have := animatedAlgebras.quasicategory k
  let o := animatedAlgebras.ofAlgebraFunctor k
  have h := Y.isEquivalenceOver_extensionPoints hD i hi
  have hp := X.leftFibrations_pointsProjection
  have hr : leftFibrations (pullback.snd D.hom o) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback D.hom o) hD
  have := hp.innerFibration
  have := hr.innerFibration
  have := Y.leftFibrations_pointsProjection.innerFibration
  have : Quasicategory X.points :=
    inferInstanceAs (Quasicategory (nerve X.obj : SSet.{u + 1}))
  have : Quasicategory Y.points :=
    inferInstanceAs (Quasicategory (nerve Y.obj : SSet.{u + 1}))
  have hc : pullback.snd X.animatedPoints.hom D.hom ≫ D.hom =
      (pullback.fst X.animatedPoints.hom D.hom ≫ X.pointsProjection) ≫ o :=
    pullback.condition.symm.trans (Category.assoc _ _ _).symm
  let iY : pullback X.animatedPoints.hom D.hom ⟶ pullback D.hom o :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ X.pointsProjection) hc
  have hY : IsPullback iY (pullback.fst X.animatedPoints.hom D.hom) (pullback.snd D.hom o)
      X.pointsProjection := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback D.hom o)
    rw [show iY ≫ pullback.fst D.hom o = pullback.snd _ _ from pullback.lift_fst _ _ _]
    exact (IsPullback.of_hasPullback X.animatedPoints.hom D.hom).flip
  have he : φ ≫ iY = q₂ ≫ Y.toExtensionPoints i := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine hφ₂.trans ?_
      exact (congrArg (q₂ ≫ ·) (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.pointsProjection) hφ₁)).trans ?_
      refine sq.w.symm.trans ?_
      exact (congrArg (q₂ ≫ ·) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm
  have hE := h.isEquivalence_baseChange sq hY he hφ₁
  exact isLocalAlong_of_isEquivalence (Over.homMk φ rfl :
    Over.mk (φ ≫ pullback.snd X.animatedPoints.hom D.hom ≫ D.hom) ⟶ Over.mk _) hE hW

/-- Restriction along a map homotopic to a universal map is a weak equivalence on maps into the
mapping objects of a derived stack. -/
theorem isWeakEquivalence_fibre_precomp_extension {Z D W : Over (animatedAlgebras k)}
    {η : X.animatedPoints ⟶ Z} (hη : IsUniversalMapTo IsDerivedStack η)
    (hD : leftFibrations D.hom) (i : X.animatedPoints ⟶ D)
    (hi : ∀ V : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations V.hom →
      IsLocalAlong i V)
    (j : D ⟶ Z) (hj : AreNaturallyEquivalentOver Z.hom (i ≫ j).left η.left)
    (hW : leftFibrations W.hom)
    (hMaps : ∀ Y : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations Y.hom →
      IsDerivedStack (mappingFibration Y W))
    (a : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (pullback.map (mappingFibration Z W).hom (SSet.const (X := Δ[0]) a)
        (mappingFibration D W).hom (SSet.const a) (precomp j W).left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w (precomp j W)).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have := animatedAlgebras.quasicategory k
  let M := mappingFibration (Over.mk (sliceEnd a)) W
  have hM : leftFibrations M.hom := leftFibrations_hom hW
  have hη' := hη.2.2 M hM (hMaps _ (leftFibrations_sliceEnd a))
  have hij : IsLocalAlong (i ≫ j) M := SSet.IsLocalAlong.of_areNaturallyEquivalentOver hM
    (CatTransfer.areNaturallyEquivalentOver_symm hη.1.isCoCartesianFibration hj) hη'
  refine isWeakEquivalence_fibre_precomp_of_slice j hη.1 a ?_
    (isWeakEquivalence_precomp_constTriple D.hom hD (sliceEnd a) W.hom)
  have := hM.kanComplex_mapOver D.hom
  have := hM.kanComplex_mapOver Z.hom
  exact (SSet.isEquivalence_iff_isWeakEquivalence _).1
    ((SSet.isLocalAlong_iff_isEquivalence_precomp j M).1
      (IsLocalAlong.of_comp_left (hi M hM) hij))

variable [Algebra ℚ k]

/-- **Derived stacks do not distinguish the pairs of points from the product of the stacks.** -/
theorem isLocalAlong_pairs_of_isUniversalMapTo
    (hE : InfinityCat.IsEquivalence (toAnimated k)) (hflat : ∀ x, Module.Flat k (X.p.obj x))
    {T : Over (animatedAlgebras k : SSet.{u + 1})} {r₁ : T.left ⟶ X.points}
    {r₂ : T.left ⟶ Y.points} (sq : IsPullback r₂ r₁ Y.pointsProjection X.pointsProjection)
    {Z Z' W : Over (animatedAlgebras k : SSet.{u + 1})} {η : X.animatedPoints ⟶ Z}
    (hη : IsUniversalMapTo IsDerivedStack η) {η' : Y.animatedPoints ⟶ Z'}
    (hη' : IsUniversalMapTo IsDerivedStack η') (hW : leftFibrations W.hom)
    (hMaps : ∀ Y : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations Y.hom →
      IsDerivedStack (mappingFibration Y W))
    (κ : T ⟶ Over.mk (pullback.snd Z.hom Z'.hom ≫ Z'.hom))
    (hκ₁ : κ.left ≫ pullback.fst Z.hom Z'.hom = r₁ ≫ η.left)
    (hκ₂ : κ.left ≫ pullback.snd Z.hom Z'.hom = r₂ ≫ η'.left) :
    IsLocalAlong κ W := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨E, i₀, p₀, -, hi₀, hp₀, hfac⟩ :=
    exists_leftAnodyne_comp_leftFibration Y.animatedPoints.hom
  let D : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk p₀
  let i : Y.animatedPoints ⟶ D := Over.homMk i₀ hfac
  have hD : leftFibrations D.hom := hp₀
  have hi : ∀ V : Over (animatedAlgebras k : SSet.{u + 1}), leftFibrations V.hom →
      IsLocalAlong i V := fun V hV => isLocalAlong_of_leftAnodyne i hi₀ hV
  obtain ⟨j, hj⟩ := (hi Z' hη'.1).exists_comp_areNaturallyEquivalentOver hη'.1 η'
  -- to the extension
  obtain ⟨φ, hφ₁, hφ₂⟩ := (IsPullback.of_hasPullback X.animatedPoints.hom D.hom).exists_lift
    r₁ (r₂ ≫ i.left) ((((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) sq.w.symm)).trans
        (Category.assoc _ _ _)).trans
      ((congrArg (r₂ ≫ ·) (Over.w i).symm).trans (Category.assoc _ _ _).symm))
  have h₁ := X.isLocalOver_pairs_extension sq hD i hi φ hφ₁ hφ₂ hW
  -- the first component to the stack
  have h₂ : IsLocalOver W (pairsMap η.left (Over.w η) D.hom)
      (pullback.snd Z.hom D.hom ≫ D.hom) :=
    (IsLocalOver.iff_of_eq (pairsMap_hom η.left (Over.w η) D.hom)).2
      (X.isLocalAlong_pairsMap_of_isUniversalMapTo hE hflat η hη hW hMaps hD i hi fun d =>
        ⟨nerveEquiv (Y.pointsProjection.app _ d),
          congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _)
            (Equiv.symm_apply_apply _ _).symm⟩)
  -- the second one
  have hK := isWeakEquivalence_precomp_product j (𝟙 Z) hη.1 hW
    (fun V hV => isLocalAlong_of_isIso hV (𝟙 Z)) fun d =>
      Y.isWeakEquivalence_fibre_precomp_extension hη' hD i hi j hj hW hMaps _
  have h₃ : IsLocalOver W (pairsEnd j Z) (pullback.snd Z.hom Z'.hom ≫ Z'.hom) := by
    have := hW.kanComplex_mapOver (Over.mk (pullback.snd Z.hom D.hom ≫ D.hom)).hom
    have := hW.kanComplex_mapOver (Over.mk (pullback.snd Z.hom Z'.hom ≫ Z'.hom)).hom
    refine (IsLocalOver.iff_of_eq (pairsEnd_hom j Z)).2
      ((SSet.isLocalAlong_iff_isEquivalence_precomp _ W).2 ?_)
    exact (SSet.isEquivalence_iff_isWeakEquivalence _).2 hK
  rw [← pairsEnd_hom j Z] at h₂
  have h₂₃ := h₂.comp h₃
  have hpe : (pairsMap η.left (Over.w η) D.hom ≫ pairsEnd j Z) ≫
      pullback.snd Z.hom Z'.hom ≫ Z'.hom = pullback.snd X.animatedPoints.hom D.hom ≫ D.hom := by
    rw [Category.assoc, pairsEnd_hom, pairsMap_hom]
  rw [← hpe] at h₁
  have h := h₁.comp h₂₃
  let f := φ ≫ pairsMap η.left (Over.w η) D.hom ≫ pairsEnd j Z
  have hf₁ : f ≫ pullback.fst Z.hom Z'.hom = r₁ ≫ η.left := by
    simp only [f, pairsEnd, pairsMap, Category.assoc, pullback.lift_fst]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left) hφ₁)
  have hf₂ : f ≫ pullback.snd Z.hom Z'.hom = r₂ ≫ (i ≫ j).left := by
    simp only [f, pairsEnd, pairsMap, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j.left) hφ₂)).trans
      (Category.assoc _ _ _)
  have := hη.1.innerFibration
  have := hη'.1.innerFibration
  have hne : AreNaturallyEquivalentOver (pullback.snd Z.hom Z'.hom ≫ Z'.hom) f κ.left := by
    refine areNaturallyEquivalentOver_pairs hη.1 hη'.1 ?_ ?_
    · rw [hf₁, hκ₁]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
    · rw [hf₂, hκ₂]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left r₂ hj
  have hw : f ≫ pullback.snd Z.hom Z'.hom ≫ Z'.hom = T.hom :=
    (CatTransfer.comp_eq_of_areNaturallyEquivalentOver hne).symm.trans (Over.w κ)
  exact SSet.IsLocalAlong.of_areNaturallyEquivalentOver hW
    (f := (Over.homMk f hw : T ⟶ Over.mk (pullback.snd Z.hom Z'.hom ≫ Z'.hom))) hne
    ((IsLocalOver.iff_of_eq hw).1 h)

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

end
