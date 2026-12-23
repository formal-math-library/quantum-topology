import Canon.Lemmas.HigherCat.RepresentableBar
import Canon.Lemmas.Tangle.Higher.LittleDisks.Join

/-!
# The bar construction of placements and tuples of tangles

Placements of little disks between walls are filled with tuples of tangles, compatibly with the
operators of the little disks operad.  So the bar construction of the placements with the tuples
maps to the walled tuples, and this map is a weak equivalence.

## Main definitions and results

* `HigherTangle.fillPairing m k P Q`: filling as a pairing.
* `HigherTangle.isWeakEquivalence_fillPairing_desc`: the weak equivalence.
-/

open CategoryTheory Opposite Simplicial InfinityCat HigherBord HigherCat
open CobordismProgram.Bisimplicial (diag)
open SatakeTheory.AnimatedEquivalence (coefficientBarMap isWeakEquivalence_diag_coefficientBarMap)

namespace HigherTangle

/-- Filling placements with tuples of tangles is a pairing. -/
noncomputable def fillPairing (m k : ℕ) (P : (Fin m → SimplexCategory)ᵒᵖ)
    (Q : (Fin (0 + k) → SimplexCategory)ᵒᵖ) :
    BarPairing ((placements m).flip.obj P) (littleDisksTang m k ⋙ (evaluation _ _).obj Q)
      ((walledTuples m k P.unop).obj Q) where
  pair _ T x := x.2.fill (T.spatial x.1.toOrderHom)
  map_pair θ T x := (x.2.fill_spatial θ.unop.toOrderHom _).trans
    (congrArg (x.2.spatial θ.unop.toOrderHom).fill
      (DiskTuple.spatial_comp θ.unop.toOrderHom x.1.toOrderHom T).symm)
  pair_map {o o'} f _ T x := by
    let f' : DiskOperators.Hom o o' := f
    refine Eq.trans ?_ (DiskPlacement.fill_operate (f'.2.restrict x.1.toOrderHom) x.2 _).symm
    refine congrArg x.2.fill ((DiskTuple.spatial_operate x.1.toOrderHom f'.2 _).trans ?_)
    exact congrArg (DiskTuple.operate (f'.2.restrict x.1.toOrderHom))
      (DiskTuple.spatial_comp x.1.toOrderHom f'.1.toOrderHom T).symm

/-- Filling placements and then forgetting the walls is forgetting the walls and then applying the
operators to the tuples. -/
theorem fillPairing_desc_comp (m k : ℕ) (P : (Fin m → SimplexCategory)ᵒᵖ)
    (Q : (Fin (0 + k) → SimplexCategory)ᵒᵖ) :
    (fillPairing m k P Q).desc ≫ forgetTupleWalls m k P.unop Q =
      diag.map (coefficientBarMap (𝟭 _) (forgetWalls P) (𝟙 _)) ≫
        (BarPairing.eval (DiskOperators.degrees m (DeltaN.numCells P.unop))
          (littleDisksTang m k ⋙ (evaluation _ _).obj Q)).desc :=
  rfl

/-- **Placements filled with tuples of tangles** give all walled tuples, up to weak equivalence. -/
theorem isWeakEquivalence_fillPairing_desc (m k : ℕ) (P : (Fin m → SimplexCategory)ᵒᵖ)
    (Q : (Fin (0 + k) → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (fillPairing m k P Q).desc := by
  refine (isWeakEquivalence_forgetTupleWalls m k P.unop Q).of_comp_right ?_
  rw [fillPairing_desc_comp]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_eval_desc _ _)
  exact isWeakEquivalence_diag_coefficientBarMap
    (Q := mapsInto (DiskOperators.degrees m (DeltaN.numCells P.unop))) (forgetWalls P)
      (isWeakEquivalence_forgetWalls P)

end HigherTangle
