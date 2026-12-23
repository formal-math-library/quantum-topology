import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MonoCommas
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.DiscreteLoops
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.TorsorPairs

/-!
# Pairs of arrows of a classifying stack above those of a larger group

Let `ι` be a homomorphism from the points of `G = Spec H` to those of `G' = Spec K`, let `η` and
`η'` go from the trivial torsors of `G` and `G'` to left fibrations `BG` and `S`, compatibly with a
map `φ : BG ⟶ S`.  The points of the category of cosets `[G'/G]` then give points of `BG` with a
trivialisation in `S`, and their maps from a trivial torsor give lifted pairs of arrows.

## Main definitions and results

* `DerivedGeometry.subgroupTranslation`: `G` acting on `G'` by translation.
* `DerivedGeometry.cosetPoints`: trivialised points of `BG`.
* `DerivedGeometry.cosetPairs`: lifted pairs.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization SatakeTheory.RankOne.InfinityCat.LeftLocalization
  InfinityCat.mappingFibration
open SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] (ι : affineGroupFunctor k H ⟶ affineGroupFunctor k K)

/-- A homomorphism of groups of points commutes with change of algebra. -/
theorem pointsHom_map {R R' : CommAlgCat.{u} k} (f : R ⟶ R')
    (g : (affineGroupFunctor k H).obj R) :
    ι.app R' ((affineGroupFunctor k H).map f g) = (affineGroupFunctor k K).map f (ι.app R g) :=
  NatTrans.naturality_apply ι f g

/-- A group acting on the points of a larger one by translation on the left. -/
def subgroupTranslation : ActedFunctor (affineGroupFunctor k H) where
  space := (translationAction k K).space
  act R := ((translationAction k K).act R).comp (ι.app R).hom
  natural f g x := ((translationAction k K).natural f (ι.app _ g) x).trans
    (congrArg (fun h => (translationAction k K).act _ h ((translationAction k K).space.map f x))
      (pointsHom_map ι f g).symm)

/-- The points of `[G'/G]`. -/
abbrev Coset : Type (u + 1) := (subgroupTranslation ι).QuotientPoint

/-- The trivial torsors of the larger group induced from those of `G`. -/
abbrev inducedTorsors : TrivialTorsors k H ⥤ TrivialTorsors k K where
  obj a := Translation.torsor a.base
  map {_ b} f := ⟨f.base, ι.app b.base f.elem, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (ι.app a.base).hom)
  map_comp {_ _ c} f g := ActedFunctor.QuotientPoint.Hom.ext rfl
    ((map_mul (ι.app c.base).hom _ _).trans
      (congrArg (ι.app c.base g.elem * ·) (pointsHom_map ι g.base f.elem)))

/-- The points of `[G'/G]` as points of `G'`. -/
abbrev cosetToTranslation : Coset ι ⥤ Translation k K where
  obj a := ⟨a.base, a.point⟩
  map {_ b} f := ⟨f.base, ι.app b.base f.elem, f.act_map⟩
  map_id _ := Translation.hom_ext rfl
  map_comp _ _ := Translation.hom_ext rfl

/-- Forgetting the point is compatible with the induced torsors. -/
theorem cosetToTranslation_forgetPoint :
    cosetToTranslation ι ⋙ Translation.forgetPoint k K =
      (subgroupTranslation ι).torsorFunctor ⋙ inducedTorsors ι :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The points of `G` in `[G'/G]`. -/
abbrev translationCoset : Translation k H ⥤ Coset ι where
  obj a := ⟨a.base, ι.app a.base (Translation.groupPoint a)⟩
  map {_ b} f := ⟨f.base, f.elem,
    (((map_mul (ι.app b.base).hom _ _).trans
      (congrArg (ι.app b.base f.elem * ·) (pointsHom_map ι f.base _))).symm.trans
        (congrArg (ι.app b.base) (Translation.act_groupPoint f)))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The maps out of a trivial torsor to the torsors of points of `[G'/G]`, as a transformation. -/
def structuredTrans {J D : Type (u + 1)} [Category.{u} J] [Category.{u} D] (F : J ⥤ D) (r : D) :
    (Functor.const (StructuredArrow r F)).obj r ⟶ StructuredArrow.proj r F ⋙ F where
  app t := t.hom
  naturality _ _ f := (Category.id_comp _).trans (StructuredArrow.w f).symm

/-- The maps out of a trivial torsor to points of `[G'/G]`, as maps of induced torsors. -/
abbrev inducedArrows (R : TrivialTorsors k H) :
    StructuredArrow R (subgroupTranslation ι).torsorFunctor ⥤
      StructuredArrow ((inducedTorsors ι).obj R) (Translation.forgetPoint k K) where
  obj t := StructuredArrow.mk (Y := (cosetToTranslation ι).obj t.right)
    ((inducedTorsors ι).map t.hom)
  map {t _} f := StructuredArrow.homMk ((cosetToTranslation ι).map f.right)
    (((inducedTorsors ι).map_comp t.hom ((subgroupTranslation ι).torsorFunctor.map
      f.right)).symm.trans
      (congrArg (inducedTorsors ι).map (StructuredArrow.w f)))
  map_id _ := StructuredArrow.ext _ _ ((cosetToTranslation ι).map_id _)
  map_comp _ _ := StructuredArrow.ext _ _ ((cosetToTranslation ι).map_comp _ _)

variable {BG S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ BG)

/-- The trivialised points of the classifying stack of the points of `[G'/G]`. -/
def cosetPoints (η' : classifyingPoints k K ⟶ S) (φ : BG ⟶ S)
    (hfac : η.left ≫ φ.left = nerveMap (inducedTorsors ι) ≫ η'.left) : nerve (Coset ι) ⟶
    pullback φ.left (sliceEnd (torsorVertex K η')) :=
  pullback.lift (nerveMap (subgroupTranslation ι).torsorFunctor ≫ η.left)
    (nerveMap (cosetToTranslation ι) ≫ torsorSlice K η')
    ((Category.assoc _ _ _).trans
      ((congrArg (nerveMap (subgroupTranslation ι).torsorFunctor ≫ ·) hfac).trans
        ((congrArg (fun F => nerveMap F ≫ η'.left) (cosetToTranslation_forgetPoint ι)).symm.trans
          ((congrArg (nerveMap (cosetToTranslation ι) ≫ ·) (torsorSlice_sliceEnd K η')).symm.trans
            (Category.assoc _ _ _).symm))))

/-- The points under the trivialised points. -/
@[reassoc]
theorem cosetPoints_fst (η' : classifyingPoints k K ⟶ S) (φ : BG ⟶ S)
    (hfac : η.left ≫ φ.left = nerveMap (inducedTorsors ι) ≫ η'.left) :
    cosetPoints ι η η' φ hfac ≫ pullback.fst _ _ =
      nerveMap (subgroupTranslation ι).torsorFunctor ≫ η.left :=
  pullback.lift_fst _ _ _

/-- The trivialisations of the points. -/
@[reassoc]
theorem cosetPoints_snd (η' : classifyingPoints k K ⟶ S) (φ : BG ⟶ S)
    (hfac : η.left ≫ φ.left = nerveMap (inducedTorsors ι) ≫ η'.left) :
    cosetPoints ι η η' φ hfac ≫ pullback.snd _ _ =
      nerveMap (cosetToTranslation ι) ≫ torsorSlice K η' :=
  pullback.lift_snd _ _ _

/-- The arrows out of a trivial torsor of the maps to points of `[G'/G]`. -/
def cosetArrows (R : TrivialTorsors k H) :
    nerve (StructuredArrow R (subgroupTranslation ι).torsorFunctor) ⟶
      LeftLocalization.slice (torsorImage η R) :=
  pullback.lift (stdSimplex.isTerminalObj₀.from _)
    (toArrows (InfinityCat.nerveHomotopy (structuredTrans _ R) ≫ η.left)) (by
      rw [comp_const, comp_source, toHomotopy_toArrows]
      refine ((ι₀_nerveHomotopy_assoc _ _).trans ?_).symm
      rw [nerveMap_const]
      exact SSet.const_comp _ _)

/-- The arrows end at the torsors of the points. -/
theorem cosetArrows_sliceEnd (R : TrivialTorsors k H) :
    cosetArrows ι η R ≫ sliceEnd (torsorImage η R) =
      nerveMap (StructuredArrow.proj R (subgroupTranslation ι).torsorFunctor) ≫
        nerveMap (subgroupTranslation ι).torsorFunctor ≫ η.left := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
  rw [comp_target, toHomotopy_toArrows]
  exact (ι₁_nerveHomotopy_assoc _ _).trans rfl

/-- The lifted pairs of the maps out of a trivial torsor to points of `[G'/G]`. -/
def cosetPairs (η' : classifyingPoints k K ⟶ S) (φ : BG ⟶ S)
    (hfac : η.left ≫ φ.left = nerveMap (inducedTorsors ι) ≫ η'.left) (R : TrivialTorsors k H) :
    nerve (StructuredArrow R (subgroupTranslation ι).torsorFunctor) ⟶
      trivialisedPairs φ.left (torsorVertex K η') (torsorImage η R) :=
  pullback.lift (nerveMap (StructuredArrow.proj R (subgroupTranslation ι).torsorFunctor) ≫
      cosetPoints ι η η' φ hfac) (cosetArrows ι η R) (by
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (cosetPoints_fst ι η η' φ hfac))).trans
      (cosetArrows_sliceEnd ι η R).symm)

/-- The trivialised points of the lifted pairs. -/
@[reassoc]
theorem cosetPairs_fst (η' : classifyingPoints k K ⟶ S) (φ : BG ⟶ S)
    (hfac : η.left ≫ φ.left = nerveMap (inducedTorsors ι) ≫ η'.left) (R : TrivialTorsors k H) :
    cosetPairs ι η η' φ hfac R ≫ pullback.fst _ _ =
      nerveMap (StructuredArrow.proj R (subgroupTranslation ι).torsorFunctor) ≫
        cosetPoints ι η η' φ hfac :=
  pullback.lift_fst _ _ _

/-- The arrows of the lifted pairs. -/
@[reassoc]
theorem cosetPairs_snd (η' : classifyingPoints k K ⟶ S) (φ : BG ⟶ S)
    (hfac : η.left ≫ φ.left = nerveMap (inducedTorsors ι) ≫ η'.left) (R : TrivialTorsors k H) :
    cosetPairs ι η η' φ hfac R ≫ pullback.snd _ _ = cosetArrows ι η R :=
  pullback.lift_snd _ _ _

/-- The family of the arrows. -/
theorem toHomotopy_cosetArrows (R : TrivialTorsors k H) :
    toHomotopy (cosetArrows ι η R ≫ pullback.snd _ _) =
      InfinityCat.nerveHomotopy (structuredTrans (subgroupTranslation ι).torsorFunctor R) ≫
        η.left :=
  (congrArg toHomotopy (pullback.lift_snd _ _ _)).trans (toHomotopy_toArrows _)

/-- The first component of the pairs of torsors. -/
theorem torsorPairs_fst (R : TrivialTorsors k H) :
    torsorPairs η R ≫ pullback.fst _ _ =
      nerveMap (StructuredArrow.proj R (Translation.forgetPoint k H)) ≫ torsorSlice H η := by
  have h := torsorPairs_pairsToArrows η R =≫ pullback.fst _ _
  rw [Category.assoc, pairsToArrows, pullback.lift_fst, Category.assoc, torsorArrows,
    pullback.lift_fst] at h
  exact h

/-- The second component of the pairs of torsors. -/
theorem torsorPairs_snd (R : TrivialTorsors k H) :
    torsorPairs η R ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
      nerveMap (structuredToComma R) ≫ torsorArrow η (𝟭 _) := by
  have h := torsorPairs_pairsToArrows η R =≫ pullback.snd _ _
  rw [Category.assoc, pairsToArrows, pullback.lift_snd, Category.assoc, torsorArrows,
    pullback.lift_snd] at h
  exact h

/-- The homotopy of a map of trivial torsors is the transformation of maps out of a torsor. -/
theorem toHomotopy_torsorPairs_snd (R : TrivialTorsors k H) :
    toHomotopy (torsorPairs η R ≫ pullback.snd _ _ ≫ pullback.snd _ _) =
      InfinityCat.nerveHomotopy (structuredTrans (Translation.forgetPoint k H) R) ≫ η.left := by
  rw [torsorPairs_snd, toHomotopy_comp, torsorArrow, toHomotopy_toArrows]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left)
    (whiskerRight_nerveMap_comp_nerveHomotopy (structuredToComma R)
      (Comma.natTrans (𝟭 (TrivialTorsors k H)) (Translation.forgetPoint k H))))).trans rfl

end SatakeTheory.RankOne.DerivedGeometry
