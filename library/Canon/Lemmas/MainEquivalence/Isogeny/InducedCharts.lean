import Canon.Lemmas.MainEquivalence.Isogeny.InducedLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ChartedChain
import Canon.MainEquivalence.InducedLoops

/-!
# Loops of induced chains of modifications

A homomorphism of groups takes a chain of bundles with a coordinate and frames to one for the second
group, with the same coordinate and the images of the frames.  Its loops are the images of the loops
of the given chain, naturally.

## Main definitions and results

* `MainEquivalence.InducedBundles.charts`: the coordinate and the frames of induced bundles.
* `SatakeTheory.MainEquivalence.inducedCharts`: the functor of chains with coordinates and frames.
* `SatakeTheory.MainEquivalence.exists_inducedCharts_hom`: its loops.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsTheory.ChainMoves
  LanglandsTheory.LoopFamilies SatakeTheory.OneLabel

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

variable {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  {I : Type v}

variable {π : H →ₐc[k] H'} {P Q : ChartedChain.{u, v, w} X H' I}

namespace InducedBundles

section

variable {A B : ChainPoint.{u, w} X (hopfGroup k H')} (T : InducedBundles π A)
  (S : InducedBundles π B)

omit [IsAlgClosed k] in
/-- Images of sections of induced bundles. -/
theorem imageSection_along (f : ChainPoint.Hom A B) {n : ChainNode A.operation}
    {m : ChainNode B.operation} (h : n ≤ m.lift f.operation) {s : Disc A n ⟶ (A.torsor n).tot}
    (hs : s ≫ (A.torsor n).proj = 𝟙 _) : imageSection f h s hs ≫ (S.along m).hom =
      imageSection (map T S f) h (s ≫ (T.along n).hom) (T.section_proj hs) := by
  refine eq_imageSection (map T S f) (S.section_proj (imageSection_proj f)) ?_
  have e : (S.along m).hom ≫ (mapTorsor T S f m).hom ≫ (T.restrict h).hom =
      ((f.torsor m).hom ≫ (A.restrict h).hom) ≫ (T.along n).hom := by
    rw [T.along_mapTorsor_assoc S f m, Category.assoc, T.restrict_along h]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (imageSection_hom f)).trans ?_)
  exact Category.assoc _ _ _

end

variable (T : InducedBundles π P.chain) (S : InducedBundles π Q.chain)

/-- The coordinate and the frames of induced bundles. -/
@[reducible] def charts : ChartedChain.{u, v, w} X H I where
  chain := T.chain
  isHecke := P.isHecke
  card_points := P.card_points
  cut := P.cut
  coordinate := P.coordinate
  span_coordinate := P.span_coordinate
  frame i := P.frame i ≫ (T.along _).hom
  frame_proj i := T.section_proj (P.frame_proj i)
  outer := P.outer ≫ (T.along _).hom
  outer_proj := T.section_proj P.outer_proj

/-- The loops of the frames of induced bundles are the images of those of the given frames. -/
theorem charts_loop (i : I) : T.charts.loop i = imagePoint π _ (P.loop i) := by
  have e := (T.charts.exists_loop i).choose_spec.unique (T.isMove (P.exists_loop i).choose_spec)
  exact (congrArg (pointMap T.charts.laurent.toAlgHom) e).trans
    (pointMap_isogenyHom π P.laurent.toAlgHom _)

variable (f : P ⟶ Q)

/-- The map of charts of induced bundles. -/
def chartsMap : T.charts ⟶ S.charts :=
  ⟨map T S f.chain, f.cut_le, f.top_le⟩

/-- The change of the coordinate is that of the given map. -/
theorem change_chartsMap : ChartedChain.change (chartsMap T S f) = ChartedChain.change f :=
  DiscChange.ext rfl rfl rfl

/-- The change of the frame off the point is the image of that of the given map. -/
theorem shift_chartsMap :
    ChartedChain.shift (chartsMap T S f) = imagePoint π _ (ChartedChain.shift f) :=
  (ChartedChain.shift_eq (chartsMap T S f) (imageSection_along T S f.chain f.top_le P.outer_proj)
    (S.isMove (ChartedChain.exists_shift f).choose_spec)).trans
      (pointMap_isogenyHom π Q.laurent.toAlgHom _)

end InducedBundles

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')

/-- The coordinates and the frames of induced chains. -/
def inducedCharts {I : Type v} : ChartedChain.{u, v, w} X H' I ⥤ ChartedChain.{u, v, w} X H I where
  obj P := (induced π P.chain).charts
  map f := (induced π _).chartsMap (induced π _) f
  map_id P := ChartedChain.Hom.ext ((chainFunctor π X).map_id P.chain)
  map_comp f g := ChartedChain.Hom.ext ((chainFunctor π X).map_comp f.chain g.chain)

/-- The loops of charts of induced chains are the images of the loops. -/
theorem exists_inducedCharts_hom (I : Type v) :
    ∃ η : inducedCharts π ⋙ ChartedChain.toLoops.{u, v, w} (X := X) (H := H) (I := I) ⟶
        ChartedChain.toLoops ⋙ (LoopChain.induce π I).toFunctor,
      ∀ P, (η.app P).change = DiscChange.id P.chain.algebra := by
  have h (P : ChartedChain.{u, v, w} X H' I) (i : I) :
      (ChartedChain.toLoops.obj ((inducedCharts π).obj P)).loop i =
        ((LoopChain.induce π I).obj (ChartedChain.toLoops.obj P)).loop i :=
    (induced π P.chain).charts_loop i
  let η (P : ChartedChain.{u, v, w} X H' I) :
      LoopChain.Hom (ChartedChain.toLoops.obj ((inducedCharts π).obj P))
        ((LoopChain.induce π I).obj (ChartedChain.toLoops.obj P)) :=
    ⟨DiscChange.id P.chain.algebra, 1, fun i => by
      rw [h]
      exact LoopChain.Hom.isArc
        (𝟙 ((LoopChain.induce π I).obj (ChartedChain.toLoops.obj P))) i⟩
  refine ⟨{ app := η, naturality := fun P Q f => LoopChain.Hom.ext ?_ ?_ }, fun P => rfl⟩
  · exact InducedBundles.change_chartsMap _ _ f
  · have hs := InducedBundles.shift_chartsMap (induced π P.chain) (induced π Q.chain) f
    refine (one_mul _).trans (Eq.trans ?_
      ((congrArg (_ * ·) (map_one _)).trans (mul_one _)).symm)
    exact hs

end SatakeTheory.MainEquivalence

end
