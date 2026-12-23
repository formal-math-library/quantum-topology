import Canon.Lemmas.HigherCat.BarPairing
import Canon.Lemmas.HigherCat.CoherentExchange
import Canon.Lemmas.HigherCat.SplitIndex
import Canon.Lemmas.Tangle.Higher.LittleDisks.Join
import Canon.Lemmas.Tangle.Higher.LittleDisks.PlacementPair

/-!
# Framed tangles from placements of little disks

The framed tangles in `ℝ^m × ℝ^k` with walls in the first `m` directions are made of placements of
little disks between the walls and of tangles in the disk.  This is a map from the bar construction
of the placements and the tuples of tangles in the disk to the tangles with their empty ones.

## Main definitions

* `HigherTangle.diskTuples m k`: the tuples of tangles in the disk as a diagram of sets on the
  product of the operators with the multi-indices.
* `HigherTangle.gluePairing m k K`, `HigherTangle.wallPairing m k K`: the parts of the map at the
  tangles and at the empty ones.
-/

open CategoryTheory Opposite Simplicial InfinityCat HigherBord HigherCat

namespace HigherTangle

variable (m k : ℕ)

/-- A multi-index of length `k` as one of length `0 + k`. -/
def zeroAddIndex : (Fin k → SimplexCategory) ⥤ (Fin (0 + k) → SimplexCategory) :=
  selectIndex fun i => some (Fin.cast (zero_add k) i)

/-- The tuples of framed tangles in the disk, as a diagram of sets on the product of the operators
of the little disks operad with the multi-indices. -/
noncomputable def diskTuples : DiskOperators m × (Fin k → SimplexCategory)ᵒᵖ ⥤ Type :=
  (𝟭 _).prod (zeroAddIndex k).op ⋙ Functor.uncurry.obj (littleDisksTang m k)

/-- Placements filled with tuples of tangles in the disk are framed tangles. -/
noncomputable def gluePairing (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    BarPairing ((pointedPlacements m).flip.obj (1, (headIndex m k).op.obj K))
      ((currySecond (diskTuples m k)).obj ((tailIndex m k).op.obj K)) ((Tang 0 m k).obj K) where
  pair {o} _ T x := DiskPlacement.glue (K := K.unop) (p := o.2) x.2
    (DiskTuple.spatial x.1.toOrderHom T)
  map_pair {o _ _} θ T x :=
    (DiskPlacement.glue_spatial (K := K.unop) (p := o.2) θ.unop.toOrderHom x.2 _).trans
      (congrArg (DiskPlacement.glue (K := K.unop) (p := o.2) _)
        (DiskTuple.spatial_comp θ.unop.toOrderHom x.1.toOrderHom T).symm)
  pair_map {o o'} f _ T x := by
    let f' : DiskOperators.Hom o o' := f
    refine Eq.trans ?_ (DiskPlacement.glue_operate (K := K.unop) (p := o.2) (q := o'.2)
      (f'.2.restrict x.1.toOrderHom) x.2 _).symm
    refine congrArg (DiskPlacement.glue (K := K.unop) (p := o'.2) x.2)
      ((congrArg (DiskTuple.spatial x.1.toOrderHom) (DiskTuple.reindex_id _)).trans
        ((DiskTuple.spatial_operate x.1.toOrderHom f'.2 _).trans ?_))
    exact congrArg (DiskTuple.operate (f'.2.restrict x.1.toOrderHom))
      (DiskTuple.spatial_comp x.1.toOrderHom f'.1.toOrderHom T).symm

/-- The walls without disks with the intervals of the tuples of tangles are families of intervals
in all directions. -/
noncomputable def wallPairing (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    BarPairing ((pointedPlacements m).flip.obj (0, (headIndex m k).op.obj K))
      ((currySecond (diskTuples m k)).obj ((tailIndex m k).op.obj K)) ((IntN (m + k)).obj K) where
  pair {o} _ T x := joinI (K := fun i => (K.unop i).len) (DiskPlacement.I (p := 0) x.2)
    (DiskTuple.spatial x.1.toOrderHom T).I
  map_pair {_ _ _} θ T x := by
    refine eq_joinI (K := fun i => (K.unop i).len) (fun j => ?_) fun i => ?_
    · exact congrArg (IntSimplex.spatial θ.unop.toOrderHom)
        (joinI_castAdd (K := fun i => (K.unop i).len) (DiskPlacement.I (p := 0) x.2)
          (DiskTuple.spatial x.1.toOrderHom T).I j)
    · exact (congrArg (IntSimplex.spatial θ.unop.toOrderHom)
        (joinI_lastIndex (K := fun i => (K.unop i).len) (DiskPlacement.I (p := 0) x.2)
          (DiskTuple.spatial x.1.toOrderHom T).I i)).trans
            (IntSimplex.spatial_comp θ.unop.toOrderHom x.1.toOrderHom (T.I i)).symm
  pair_map {o o'} f _ T x :=
    congrArg (joinI (K := fun i => (K.unop i).len) _) (funext fun i =>
      (IntSimplex.spatial_comp x.1.toOrderHom
        (show DiskOperators.Hom o o' from f).1.toOrderHom _).symm)

end HigherTangle
