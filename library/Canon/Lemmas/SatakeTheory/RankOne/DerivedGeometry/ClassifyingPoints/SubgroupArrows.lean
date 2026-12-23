import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.SubgroupPairs

/-!
# The pairs of arrows of a subgroup among lifted pairs

The lifted pairs of maps out of a trivial torsor to points of `[G'/G]` go to the pairs of arrows of
the induced torsors of `G'`.  The points of `G` give lifted pairs with an arrow from the identity
coset, whose underlying pairs of arrows are those of the torsors of `G`.

## Main results

* `DerivedGeometry.cosetPairs_pairsToArrows`: the images in `S`.
* `DerivedGeometry.isStronglyInitial_torsorPairs_of_originPairs`: the pairs of `G`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization SatakeTheory.RankOne.InfinityCat.LeftLocalization
  InfinityCat.mappingFibration
open SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.LeftLocalization

/-- Pairs of arrows are known from their evaluations. -/
theorem isStronglyInitial_pairs_congr {S Z : SSet.{u}} {v v' r : S _⦋0⦌} (hv : v = v')
    (f : Z ⟶ pullback (sliceEnd v) (sliceEnd r)) (g : Z ⟶ pullback (sliceEnd v') (sliceEnd r))
    (h₁ : (Δ[1] ◁ (f ≫ pullback.fst _ _)) ≫ sliceEval v =
      (Δ[1] ◁ (g ≫ pullback.fst _ _)) ≫ sliceEval v')
    (h₂ : f ≫ pullback.snd _ _ = g ≫ pullback.snd _ _) (z : Z _⦋0⦌)
    (h : IsStronglyInitial (f.app _ z)) : IsStronglyInitial (g.app _ z) := by
  subst hv
  obtain rfl : f = g := pullback.hom_ext (slice_hom_ext h₁) h₂
  exact h

end SatakeTheory.RankOne.InfinityCat.LeftLocalization

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] (ι : affineGroupFunctor k H ⟶ affineGroupFunctor k K)
  {BG S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ BG)
  (η' : classifyingPoints k K ⟶ S) (φ : BG ⟶ S)
  (hfac : η.left ≫ φ.left = nerveMap (inducedTorsors ι) ≫ η'.left)

include hfac in
/-- The lifted pairs go to the pairs of the induced torsors. -/
theorem cosetPairs_pairsToArrows (R : TrivialTorsors k H) :
    cosetPairs ι η η' φ hfac R ≫ trivialisedPairsMap φ.left _ _ ≫ pairsToArrows _ _ =
      nerveMap (inducedArrows ι R ⋙ structuredToComma ((inducedTorsors ι).obj R)) ≫
        torsorArrows η' := by
  apply pullback.hom_ext
  · have e₁ : pairsToArrows (torsorVertex K η') (φ.left.app _ (torsorImage η R)) ≫
        pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    rw [Category.assoc, Category.assoc, e₁, trivialisedPairsMap_fst, cosetPairs_fst_assoc,
      cosetPoints_snd,
      Category.assoc, torsorArrows, pullback.lift_fst]
    rfl
  · have e₂ : pairsToArrows (torsorVertex K η') (φ.left.app _ (torsorImage η R)) ≫
        pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
    rw [Category.assoc, Category.assoc, e₂, reassoc_of%
      (trivialisedPairsMap_snd φ.left (torsorVertex K η')
      (torsorImage η R)), cosetPairs_snd_assoc, sliceMap, pullback.lift_snd, Category.assoc,
      torsorArrows, pullback.lift_snd, ← Category.assoc (cosetArrows ι η R)]
    refine toHomotopy_injective ?_
    rw [toHomotopy_comp_ihom_map, toHomotopy_cosetArrows, toHomotopy_comp, torsorArrow,
      toHomotopy_toArrows]
    refine (Category.assoc _ _ _).trans ((congrArg (InfinityCat.nerveHomotopy _ ≫ ·) hfac).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ η'.left) ?_)
      (Category.assoc _ _ _))
    refine (nerveHomotopy_whiskerRight _ _).trans (Eq.trans ?_
      (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm)
    exact nerveHomotopy_congr (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq ((inducedTorsors ι).map_id R))
      (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl) fun _ => HEq.rfl

variable (k H) in
/-- The maps from the identity point. -/
def Translation.originTrans :
    (Functor.const (Translation k H)).obj (Translation.origin : Translation k H) ⟶ 𝟭 _ where
  app b := Translation.homOfBase (CommAlgCat.ofHom (Algebra.ofId k b.base))
  naturality _ _ _ := Translation.hom_ext
    (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _))

/-- The identity coset, trivialised. -/
abbrev originCoset : (pullback φ.left (sliceEnd (torsorVertex K η'))) _⦋0⦌ :=
  (cosetPoints ι η η' φ hfac).app _ (nerveEquiv.symm ((translationCoset ι).obj Translation.origin))

/-- The arrows from the identity coset to the cosets of the points of `G`. -/
def originCosetArrows : nerve (Translation k H) ⟶
    LeftLocalization.slice (originCoset ι η η' φ hfac) :=
  sliceLift ((β_ _ _).hom ≫ InfinityCat.nerveHomotopy (Translation.originTrans k H) ≫
      nerveMap (translationCoset ι) ≫ cosetPoints ι η η' φ hfac) (by
    have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (β_ Δ[1] (nerve (Translation k H))).hom = ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    refine ((Category.assoc _ _ _).symm.trans (e =≫ _)).trans ?_
    refine ((ι₀_nerveHomotopy_assoc (Translation.originTrans k H) _)).trans ?_
    rw [nerveMap_const]
    refine (SSet.const_comp _ _).trans ?_
    exact congrArg SSet.const (congrArg ((cosetPoints ι η η' φ hfac).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)))

/-- They end at the cosets. -/
theorem originCosetArrows_sliceEnd :
    originCosetArrows ι η η' φ hfac ≫ sliceEnd (originCoset ι η η' φ hfac) =
      nerveMap (translationCoset ι) ≫ cosetPoints ι η η' φ hfac := by
  have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (β_ Δ[1] (nerve (Translation k H))).hom = ι₁ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have h : originCosetArrows ι η η' φ hfac ≫ endIncl 1 _ =
      endIncl 1 (nerve (Translation k H)) ≫ (Δ[1] ◁ originCosetArrows ι η η' φ hfac) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [endIncl]
  refine ((congrArg (_ ≫ ·) (endIncl_one_sliceEval _)).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sliceEval _) h).trans
      ((Category.assoc _ _ _).trans
        (congrArg (endIncl 1 _ ≫ ·) (whiskerLeft_sliceLift_sliceEval _ _)))))).trans ?_
  exact (((Category.assoc _ _ _).symm.trans (e =≫ _))).trans
    ((ι₁_nerveHomotopy_assoc (Translation.originTrans k H) _).trans rfl)

/-- The maps out of a trivial torsor to points of `G`, as maps to cosets. -/
abbrev toCosetArrows (R : TrivialTorsors k H) :
    StructuredArrow R (Translation.forgetPoint k H) ⥤
      StructuredArrow R (subgroupTranslation ι).torsorFunctor where
  obj t := StructuredArrow.mk (Y := (translationCoset ι).obj t.right) t.hom
  map f := StructuredArrow.homMk ((translationCoset ι).map f.right) (StructuredArrow.w f)
  map_id _ := StructuredArrow.ext _ _ ((translationCoset ι).map_id _)
  map_comp _ _ := StructuredArrow.ext _ _ ((translationCoset ι).map_comp _ _)

/-- The lifted pairs of the points of `G`, with the arrows from the identity coset. -/
def originPairs (R : TrivialTorsors k H) :
    nerve (StructuredArrow R (Translation.forgetPoint k H)) ⟶
      pullback (pullback.fst (pullback.fst φ.left (sliceEnd (torsorVertex K η')))
        (sliceEnd (torsorImage η R))) (sliceEnd (originCoset ι η η' φ hfac)) :=
  pullback.lift (nerveMap (toCosetArrows ι R) ≫ cosetPairs ι η η' φ hfac R)
    (nerveMap (StructuredArrow.proj R (Translation.forgetPoint k H)) ≫
      originCosetArrows ι η η' φ hfac)
    (((Category.assoc _ _ _).trans
        (congrArg (nerveMap (toCosetArrows ι R) ≫ ·) (cosetPairs_fst ι η η' φ hfac R))).trans
      (((Category.assoc _ _ _).trans
        (congrArg (nerveMap (StructuredArrow.proj R (Translation.forgetPoint k H)) ≫ ·)
          (originCosetArrows_sliceEnd ι η η' φ hfac))).trans rfl).symm)

include hfac in
/-- **The pairs of `G` under the forgetful map.** -/
theorem isStronglyInitial_torsorPairs_of_originPairs (R : TrivialTorsors k H)
    (z : (nerve (StructuredArrow R (Translation.forgetPoint k H))) _⦋0⦌)
    (h : IsStronglyInitial ((originPairs ι η η' φ hfac R ≫ forgetTrivialisation φ.left
      (torsorVertex K η') (torsorImage η R) (originCoset ι η η' φ hfac)).app _ z)) :
    IsStronglyInitial ((torsorPairs η R).app _ z) := by
  have hv : (pullback.fst φ.left (sliceEnd (torsorVertex K η'))).app _
      (originCoset ι η η' φ hfac) = torsorVertex H η :=
    (congrArg (fun f : nerve (Coset ι) ⟶ BG.left =>
      f.app (op ⦋0⦌) (nerveEquiv.symm ((translationCoset ι).obj Translation.origin)))
        (pullback.lift_fst _ _ _)).trans
      (congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  refine isStronglyInitial_pairs_congr hv _ _ ?_ ?_ z h
  · rw [Category.assoc, forgetTrivialisation, pullback.lift_fst, originPairs,
      pullback.lift_snd_assoc, torsorPairs_fst, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, Category.assoc, sliceMap_sliceEval, originCosetArrows,
      reassoc_of% whiskerLeft_sliceLift_sliceEval]
    refine congrArg ((Δ[1] ◁ nerveMap _) ≫ ·) (Eq.trans ?_
      (whiskerLeft_sliceLift_sliceEval _ _).symm)
    refine (Category.assoc _ _ _).trans (congrArg ((β_ _ _).hom ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (InfinityCat.nerveHomotopy _ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (cosetPoints_fst ι η η' φ hfac)))).trans ?_)
    refine (congrArg (InfinityCat.nerveHomotopy _ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left) ?_))
    refine (nerveHomotopy_whiskerRight _
      (translationCoset ι ⋙ (subgroupTranslation ι).torsorFunctor)).trans
        (nerveHomotopy_congr (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)
          (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl) fun b =>
            heq_of_eq (ActedFunctor.QuotientPoint.Hom.ext rfl ?_))
    change (Translation.groupPoint b : (affineGroupFunctor k H).obj b.base) *
      ((affineGroupFunctor k H).map (CommAlgCat.ofHom (Algebra.ofId k b.base))
        (1 : (affineGroupFunctor k H).obj (CommAlgCat.of k k)))⁻¹ =
      (Translation.groupPoint b : (affineGroupFunctor k H).obj b.base)
    rw [map_one, inv_one, mul_one]
  · refine (Category.assoc _ _ _).trans ((congrArg (originPairs ι η η' φ hfac R ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((pullback.lift_fst_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (nerveMap (toCosetArrows ι R) ≫ ·) (cosetPairs_snd ι η η' φ hfac R)).trans ?_))))
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (toHomotopy_injective ?_)
    rw [Category.assoc, Category.assoc, toHomotopy_torsorPairs_snd, toHomotopy_comp,
      toHomotopy_cosetArrows]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left) ?_)
    refine (whiskerRight_nerveMap_comp_nerveHomotopy _ _).trans
      (nerveHomotopy_congr (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)
        (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl) fun _ => HEq.rfl)

end SatakeTheory.RankOne.DerivedGeometry
