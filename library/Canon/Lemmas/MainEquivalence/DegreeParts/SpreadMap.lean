import Canon.LanglandsStatement.RanPrestack

/-!
# Maps of targets on neighbourhoods of tuples of points

A map `f : W ⟶ W'` of prestacks gives a map `W_{X^ι} ⟶ W'_{X^ι}` over the tuples of points of `X`:
a map to `W` out of the neighbourhood of a tuple is followed by `f`.

## Main definitions and results

* `MainEquivalence.spreadMap X f ι`: the map.
* `MainEquivalence.spreadMap_proj`, `MainEquivalence.spreadMap_id`,
  `MainEquivalence.spreadMap_comp`, `MainEquivalence.spreadDiagonal_spreadMap`: compatibilities.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

/-- Moving mapping objects along a map of bases commutes with maps of targets. -/
theorem InfinityCat.mappingFibration.postcomp_pushBase {S S' : SSet.{u}} {s : S' ⟶ S}
    (hs : IsDiscreteLeftFibration s) {N : Over S} {N' : Over S'} {W V : Over S} {W' V' : Over S'}
    (g : (Over.pullback s).obj N ⟶ N') (w : (Over.map s).obj W' ⟶ W) (v : (Over.map s).obj V' ⟶ V)
    (f : W ⟶ V) (f' : W' ⟶ V') (h : f'.left ≫ v.left = w.left ≫ f.left) :
    (postcomp N' f').left ≫ (pushBase hs g v).left =
      (pushBase hs g w).left ≫ (postcomp N f).left := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext ?_)
  change triplesLift hs g (Sigma.fst x) _ rfl ≫ ((Sigma.snd x).left ≫ f'.left) ≫ v.left =
    (triplesLift hs g (Sigma.fst x) _ rfl ≫ (Sigma.snd x).left ≫ w.left) ≫ f.left
  simp only [Category.assoc, h]

namespace MainEquivalence

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) {W W' W'' : Prestack k}
  (f : W ⟶ W') (ι : Type u)

/-- The map `W_{X^ι} ⟶ W'_{X^ι}` of a map `f : W ⟶ W'`: composition with `f`. -/
def spreadMap : spreadPrestack X W ι ⟶ spreadPrestack X W' ι :=
  ObjectProperty.homMk ((Over.map (tuplesDeRham X ι).proj).map
    (mappingFibration.postcomp (incidenceDeRham X ι)
      ((Over.pullback (tuplesDeRham X ι).proj).map f.hom)))

/-- Maps of targets do not change the tuple. -/
@[reassoc]
theorem spreadMap_proj : spreadMap X f ι ≫ spreadProj X W' ι = spreadProj X W ι :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (mappingFibration.postcomp _ _)))

theorem spreadMap_id : spreadMap X (𝟙 W) ι = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  change (mappingFibration.postcomp _ ((Over.pullback (tuplesDeRham X ι).proj).map (𝟙 _))).left =
    𝟙 _
  rw [CategoryTheory.Functor.map_id]
  rfl

@[reassoc]
theorem spreadMap_comp (g : W' ⟶ W'') :
    spreadMap X (f ≫ g) ι = spreadMap X f ι ≫ spreadMap X g ι := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  change (mappingFibration.postcomp _
      ((Over.pullback (tuplesDeRham X ι).proj).map (f.hom ≫ g.hom))).left =
    (mappingFibration.postcomp _ ((Over.pullback (tuplesDeRham X ι).proj).map f.hom)).left ≫
      (mappingFibration.postcomp _ ((Over.pullback (tuplesDeRham X ι).proj).map g.hom)).left
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- Maps of targets commute with the diagonals. -/
@[reassoc]
theorem spreadDiagonal_spreadMap {ι κ : Type u} (φ : ι → κ) :
    spreadDiagonal X W φ ≫ spreadMap X f ι = spreadMap X f κ ≫ spreadDiagonal X W' φ := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (mappingFibration.postcomp_pushBase _ _ _ _ _ _ ?_).symm)
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (Eq.symm ?_)))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
        (Eq.symm ?_))))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _))

end MainEquivalence
