import Canon.Lemmas.Tangle.Higher.LittleDisks.GlueEquivalence
import Canon.Lemmas.Tangle.Higher.LittleDisks.WallsOnly
import Canon.Tangle.Higher.Empty

/-!
# Framed tangles with their unit from placements of little disks

The maps from the bar construction of the placements of little disks and the tuples of tangles in
the disk to the framed tangles, and to the families of intervals as their unit, are natural.  So
they are a map of diagrams on the product of the arrow with the multi-indices, and it is a weak
equivalence at every level.

## Main definitions and results

* `HigherTangle.glueTransformation m k`: the map.
* `HigherTangle.isWeakEquivalence_glueTransformation_app`.
-/

open CategoryTheory Opposite Simplicial InfinityCat HigherBord HigherCat

namespace HigherCat

universe v u

variable {D : Type} [SmallCategory D] {E : Type u} [Category.{v} E] {A B : D ⥤ E}

/-- The map to the functor of a transformation given by maps to its source and its target. -/
def arrowFunctor.lift {H : Fin 2 × D ⥤ E} {η : A ⟶ B} (f : (Functor.curry.obj H).obj 0 ⟶ A)
    (g : (Functor.curry.obj H).obj 1 ⟶ B)
    (w : (Functor.curry.obj H).map (homOfLE (Fin.zero_le 1)) ≫ g = f ≫ η) : H ⟶ arrowFunctor η :=
  (Functor.currying.counitIso.app H).inv ≫ Functor.uncurry.map (ComposableArrows.homMk₁ f g w)

end HigherCat

namespace HigherTangle

variable (m k : ℕ)

/-- The tuples of tangles with selected intervals. -/
theorem currySecond_diskTuples_map {Q Q' : (Fin k → SimplexCategory)ᵒᵖ} (g : Q ⟶ Q')
    (o : DiskOperators m)
    (T : DiskTuple m k (fun i => ((zeroAddIndex k).obj Q.unop i).len) o.1.len o.2) :
    ((currySecond (diskTuples m k)).map g).app o T =
      DiskTuple.reindex (fun i => ((zeroAddIndex k).map g.unop i).toOrderHom) T :=
  congrArg (DiskTuple.reindex _) ((congrArg (DiskTuple.operate _) (DiskTuple.spatial_id T)).trans
    (DiskTuple.operate_id T))

variable {m k} in
/-- Filled placements without disks are empty tangles. -/
theorem DiskPlacement.glue_zero {l : ℕ} {K : Fin (m + k) → SimplexCategory}
    (w : DiskPlacement m l 0 fun j => K (Fin.castAdd k j))
    (T : DiskTuple m k (fun i => (K (lastIndex m i)).len) l 0) :
    w.glue T = TangSimplex.empty 0 (joinI (K := fun i => (K i).len) w.I T.I) := by
  refine TangSimplex.ext_framedPoints (w.glue_I T) (Set.ext fun x => ?_)
  refine (mem_framedPoints_glue w T).trans ⟨fun ⟨i, _⟩ => i.elim0, fun h => ?_⟩
  exact (TangSimplex.mem_of_mem_framedPoints h).elim

/-- Placements of little disks filled with tuples of tangles in the disk, as framed tangles with
their unit. -/
noncomputable def glueTransformation :
    splitArrow m k ⋙ bimoduleBar (diskTuples m k) (pointedPlacements m) ⟶
      arrowFunctor (Tang.empty 0 m k) :=
  arrowFunctor.lift
    { app := fun K => (wallPairing m k K).desc
      naturality := fun K K' g => by
        refine BarPairing.map_desc (wallPairing m k K) (wallPairing m k K') _ _ _ fun o L T x => ?_
        refine (eq_joinI (K := fun i => (K'.unop i).len) (fun j => ?_) fun i => ?_).symm
        · exact congrArg (IntSimplex.reindex (g.unop (Fin.castAdd k j)).toOrderHom)
            (joinI_castAdd (K := fun i => (K.unop i).len) (DiskPlacement.I (p := 0) x.2)
              (DiskTuple.spatial x.1.toOrderHom T).I j)
        · refine (congrArg (IntSimplex.reindex (g.unop (lastIndex m i)).toOrderHom)
            (joinI_lastIndex (K := fun i => (K.unop i).len) (DiskPlacement.I (p := 0) x.2)
              (DiskTuple.spatial x.1.toOrderHom T).I i)).trans ?_
          exact congrArg (fun T => (DiskTuple.spatial x.1.toOrderHom T).I i)
            (currySecond_diskTuples_map m k ((tailIndex m k).op.map g) o T).symm }
    { app := fun K => (gluePairing m k K).desc
      naturality := fun K K' g => by
        refine BarPairing.map_desc (gluePairing m k K) (gluePairing m k K') _ _ _ fun o L T x => ?_
        refine Eq.trans ?_ (DiskPlacement.glue_reindex (p := o.2) g.unop x.2 _).symm
        refine congrArg (DiskPlacement.glue (K := K'.unop) (p := o.2) _) ?_
        exact (congrArg (DiskTuple.spatial x.1.toOrderHom)
          (currySecond_diskTuples_map m k ((tailIndex m k).op.map g) o T)).trans
            (DiskTuple.spatial_reindex _ _ T) }
    (by
      refine NatTrans.ext (funext fun K => ?_)
      refine BarPairing.map_desc (wallPairing m k K) (gluePairing m k K) _ _ _ fun o L T x => ?_
      let w : DiskPlacement m L.unop.len 0 fun j => K.unop (Fin.castAdd k j) := x.2
      change (w.operate (DiskOperator.restrict (p := 0) x.1.toOrderHom default)).glue (K := K.unop)
        (p := o.2) (DiskTuple.spatial x.1.toOrderHom _) = TangSimplex.empty 0
          (joinI w.I (DiskTuple.spatial x.1.toOrderHom T).I)
      refine (w.glue_operate (K := K.unop) (p := o.2) _ _).trans ((w.glue_zero _).trans ?_)
      let Φ := (currySecond (diskTuples m k)).obj ((tailIndex m k).op.obj K)
      exact congrArg (fun T : Φ.obj o => TangSimplex.empty 0 (joinI (K := fun i => (K.unop i).len)
        w.I (DiskTuple.spatial x.1.toOrderHom T).I)) (ConcreteCategory.congr_hom
          (NatTrans.congr_app ((currySecond (diskTuples m k)).map_id _) o) T))

/-- **Framed tangles with their unit** are placements of little disks filled with tuples of tangles
in the disk, up to weak equivalence at every level. -/
theorem isWeakEquivalence_glueTransformation_app (a : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((glueTransformation m k).app a) := by
  obtain ⟨i, K⟩ := a
  fin_cases i
  · exact isWeakEquivalence_wallPairing_desc K
  · exact isWeakEquivalence_gluePairing_desc m k K

end HigherTangle
