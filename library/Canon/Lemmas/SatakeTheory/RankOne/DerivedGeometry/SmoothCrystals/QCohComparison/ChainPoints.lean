import Canon.DerivedGeometry.FamilyComparison
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.PointPullback

/-!
# Chains of tuples with chains of points of their last schemes

A chain of tuples of K-flat complexes together with a chain of affine points of the scheme of its
last tuple gives a chain of tuples with points, by composing with the maps of schemes; this is a
map of simplicial sets, over the algebras and the positions.

## Main definitions and results

* `DerivedGeometry.pointPairs`: the pairs;
* `DerivedGeometry.pointPairs.toTuplePoint`, with `toTuplePoint_base`: the map.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] (P : ObjectProperty (Over (Spec (CommRingCat.of k))))

/-- The simplicial sets of affine points of the schemes with the property `P`. -/
abbrev affinePointsDiagram : P.FullSubcategory ⥤ SSet.{u + 1} :=
  P.ι ⋙ schemeOrdinaryPoints k ⋙ Over.forget _

/-- The pairs of a chain of tuples and a chain of points of its last scheme. -/
abbrev pointPairs :
    (nerve (Scheme.KFlatTuple P) ⊗ diagramMappingSimplex (affinePointsDiagram P)).Subcomplex :=
  fibreProduct (operatorToBase (Scheme.KFlatTuple.proj.{u} (P := P)))
    (diagramMappingSimplex.base _)

namespace pointPairs

variable {P} (hP : P ≤ qcsSchemes k) {n : ℕ}
  (σ : ComposableArrows (Scheme.KFlatTuple P) n)
  (s : ComposableArrows
    ((Scheme.schemePoints (CommRingCat.of k)).obj (σ.obj (Fin.last n)).base.obj).Elements n)

/-- The point of the scheme of the `i`-th tuple: the point of the last scheme, composed with the
map of schemes. -/
def pointAt (i : Fin (n + 1)) :
    (tupleSchemes hP).obj (σ.obj i) ⟶ (affineSchemes k).obj (s.obj i).1 :=
  (tupleSchemes hP).map (σ.map (homOfLE (Fin.le_last i))) ≫
    (ObjectProperty.homMk (s.obj i).2).op

theorem pointAt_naturality {i j : Fin (n + 1)} (g : i ⟶ j) :
    (tupleSchemes hP).map (σ.map g) ≫ pointAt hP σ s j =
      pointAt hP σ s i ≫ (affineSchemes k).map (s.map g).1 := by
  refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ ?_)
  change ((s.obj j).2 ≫ (σ.map (homOfLE (Fin.le_last j))).base) ≫ (σ.map g).base =
    _ ≫ (s.obj i).2 ≫ (σ.map (homOfLE (Fin.le_last i))).base
  have hσ : (σ.map (homOfLE (Fin.le_last j))).base ≫ (σ.map g).base =
      (σ.map (homOfLE (Fin.le_last i))).base :=
    (congrArg Scheme.KFlatTuple.Hom.base ((σ.map_comp g _).symm.trans
      (congrArg σ.map (Subsingleton.elim _ _))) :)
  have hs := (s.map g).2
  exact ((Category.assoc _ _ _).trans (congrArg ((s.obj j).2 ≫ ·) hσ)).trans
    ((congrArg (· ≫ _) hs.symm).trans (Category.assoc _ _ _))

/-- The points along a chain of tuples, as a natural transformation. -/
def pointsAt :
    σ ⋙ tupleSchemes hP ⟶ (s ⋙ CategoryOfElements.π _) ⋙ affineSchemes k where
  app := pointAt hP σ s
  naturality _ _ g := pointAt_naturality hP σ s g

/-- A chain of tuples with points, from its two parts and a natural transformation. -/
def chainOfNatTrans (L : ComposableArrows (Scheme.KFlatTuple P) n)
    (R : ComposableArrows (CommAlgCat.{u} k) n)
    (η : L ⋙ tupleSchemes hP ⟶ R ⋙ affineSchemes k) :
    ComposableArrows (TuplePoint hP) n where
  obj i := { left := L.obj i, right := R.obj i, hom := η.app i }
  map g := { left := L.map g, right := R.map g, w := η.naturality g }
  map_id i := CommaMorphism.ext (L.map_id i) (R.map_id i)
  map_comp g h := CommaMorphism.ext (L.map_comp g h) (R.map_comp g h)

/-- The chain of tuples with points. -/
def chain : ComposableArrows (TuplePoint hP) n :=
  chainOfNatTrans hP σ (s ⋙ CategoryOfElements.π _) (pointsAt hP σ s)

/-- Chains of tuples with points, at a chain of schemes equal to that of the tuples. -/
def chainAt (c : ComposableArrows P.FullSubcategoryᵒᵖ n)
    (e : σ ⋙ Scheme.KFlatTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c)
    (t : ComposableArrows
      ((Scheme.schemePoints (CommRingCat.of k)).obj (c.obj (Fin.last n)).unop.obj).Elements n) :
    ComposableArrows (TuplePoint hP) n :=
  Eq.ndrec (motive := fun c => ComposableArrows
      ((Scheme.schemePoints (CommRingCat.of k)).obj (c.obj (Fin.last n)).unop.obj).Elements n →
        ComposableArrows (TuplePoint hP) n)
    (fun t => chain hP σ t) e t

/-- Reindexing a chain of tuples with points. -/
theorem chain_comp {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (σ : ComposableArrows (Scheme.KFlatTuple P) d.unop.len)
    (s : ComposableArrows
      ((Scheme.schemePoints (CommRingCat.of k)).obj
        (σ.obj (Fin.last d.unop.len)).base.obj).Elements d.unop.len) :
    chain hP ((nerve (Scheme.KFlatTuple P)).map θ σ)
        (ContravariantSimplex.map (G := affinePointsDiagram P) θ
          ⟨σ ⋙ Scheme.KFlatTuple.proj.{u} ⋙ CategoryTheory.Prod.fst _ _, s⟩).2 =
      (nerve (TuplePoint hP)).map θ (chain hP σ s) := by
  let F : Fin (d'.unop.len + 1) ⥤ Fin (d.unop.len + 1) :=
    (SimplexCategory.toCat.map θ.unop).toFunctor
  change chain hP _ _ = chainOfNatTrans hP (F ⋙ σ) (F ⋙ s ⋙ CategoryOfElements.π _)
    (Functor.whiskerLeft F (pointsAt hP σ s))
  refine congrArg (chainOfNatTrans hP (F ⋙ σ) (F ⋙ s ⋙ CategoryOfElements.π _))
    (NatTrans.ext (funext fun i => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ ?_)))
  change (_ ≫ (σ.map _).base) ≫ (σ.map _).base = _ ≫ (σ.map _).base
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (congrArg Scheme.KFlatTuple.Hom.base ((σ.map_comp _ _).symm.trans
    (congrArg σ.map (Subsingleton.elim _ _))) :)

variable (P)

/-- **The map to chains of tuples with points.** -/
def toTuplePoint : (pointPairs P : SSet.{u + 1}) ⟶ nerve (TuplePoint hP) where
  app d := ↾fun x => chainAt hP x.1.1 x.1.2.1 x.2 x.1.2.2
  naturality {d d'} θ := by
    ext ⟨⟨σ, ⟨c, t⟩⟩, e⟩
    change σ ⋙ Scheme.KFlatTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c at e
    subst e
    exact chain_comp hP θ σ t

/-- The map lies over the algebras and the positions. -/
theorem toTuplePoint_base {d : SimplexCategoryᵒᵖ} (x : (pointPairs P : SSet.{u + 1}).obj d) :
    (toTuplePoint P hP).app d x ⋙ TuplePoint.base hP =
      Functor.prod' (x.1.2.2 ⋙ CategoryOfElements.π _)
        (x.1.1 ⋙ Scheme.KFlatTuple.proj ⋙ CategoryTheory.Prod.snd _ _) := by
  obtain ⟨⟨σ, ⟨c, t⟩⟩, e⟩ := x
  change σ ⋙ Scheme.KFlatTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c at e
  subst e
  rfl

end pointPairs

end SatakeTheory.RankOne.DerivedGeometry

end
