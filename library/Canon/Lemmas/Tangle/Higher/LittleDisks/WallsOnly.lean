import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.RepresentableBar
import Canon.Lemmas.Tangle.Higher.LittleDisks.Comparison

/-!
# Walls without disks

The walls without disks are a contractible choice.  So the bar construction of these walls with the
tuples of tangles in the disk is weakly equivalent to the space of intervals in all directions,
which is contractible too.

## Main results

* `HigherTangle.isWeakEquivalence_forgetEmptyWalls`,
  `HigherTangle.isWeakEquivalence_wallPairing_desc`.
-/

open CategoryTheory Opposite Simplicial InfinityCat HigherBord HigherCat MonoidalCategory
open CartesianMonoidalCategory (toUnit toUnit_unique)
open CobordismProgram.Bisimplicial (diag)
open SatakeTheory.AnimatedEquivalence (isWeakEquivalence_diag_coefficientBarMap)

namespace HigherTangle

variable {m k : ℕ}

/-- The map from the walls without disks to the operators without outputs. -/
noncomputable def forgetEmptyWalls (P : (Fin m → SimplexCategory)ᵒᵖ) :
    (pointedPlacements m).flip.obj ((0 : Fin 2), P) ⟶ mapsInto (DiskOperators.degrees m 0) where
  app o :=
    { app := fun L => TypeCat.ofHom fun x =>
        (⟨x.1, default⟩ : DiskOperators.Hom o.unop ⟨L.unop, 0⟩)
      naturality := fun L L' φ => by
        ext x : 3
        exact DiskOperators.Hom.ext rfl
          (Subsingleton.elim (α := DiskOperator m L'.unop.len o.unop.2 0) _ _) }
  naturality o o' f := by
    ext L x : 4
    exact DiskOperators.Hom.ext rfl
      (Subsingleton.elim (α := DiskOperator m L.unop.len o'.unop.2 0) _ _)

/-- The walls without disks are a contractible choice. -/
theorem isWeakEquivalence_forgetEmptyWalls (P : (Fin m → SimplexCategory)ᵒᵖ)
    (o : (DiskOperators m)ᵒᵖ) : IsWeakEquivalence ((forgetEmptyWalls P).app o) := by
  let o' : (DiskOperators m)ᵒᵖ := op ((DiskOperators.noInput m).obj o.unop)
  let β : (mapsInto (DiskOperators.degrees m (DeltaN.numCells P.unop))).obj o' ⟶
      (mapsInto (DiskOperators.degrees m 0)).obj o :=
    { app := fun L => TypeCat.ofHom fun (x : DiskOperators.Hom o'.unop _) =>
        (⟨x.1, default⟩ : DiskOperators.Hom o.unop ⟨L.unop, 0⟩)
      naturality := fun L L' φ => by
        ext x : 3
        exact DiskOperators.Hom.ext rfl
          (Subsingleton.elim (α := DiskOperator m L'.unop.len o.unop.2 0) _ _) }
  have hβ : ∀ L, IsIso (β.app L) := fun L => (isIso_iff_bijective _).2
    ⟨fun (x y : DiskOperators.Hom o'.unop _) h => DiskOperators.Hom.ext
        (congrArg (fun z : DiskOperators.Hom o.unop ⟨L.unop, 0⟩ => z.1) h)
        (DiskOperator.ext (funext fun i => i.elim0)),
      fun (y : DiskOperators.Hom o.unop ⟨L.unop, 0⟩) =>
        ⟨(⟨y.1, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩ :
            DiskOperators.Hom o'.unop ⟨L.unop, DeltaN.numCells P.unop⟩),
          DiskOperators.Hom.ext rfl
            (Subsingleton.elim (α := DiskOperator m L.unop.len o.unop.2 0) _ _)⟩⟩
  have := NatIso.isIso_of_isIso_app β
  exact (isWeakEquivalence_forgetWalls P o').comp (isWeakEquivalence_of_isIso β)

/-- **The bar construction of the walls without disks** with the tuples of tangles is the space of
intervals in all directions, up to weak equivalence. -/
theorem isWeakEquivalence_wallPairing_desc (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (wallPairing m k K).desc := by
  let Φ : DiskOperators m ⥤ Type := (currySecond (diskTuples m k)).obj ((tailIndex m k).op.obj K)
  have h1 := (isWeakEquivalence_diag_coefficientBarMap (Φ := Φ)
    (forgetEmptyWalls ((headIndex m k).op.obj K)) (isWeakEquivalence_forgetEmptyWalls _)).comp
      (isWeakEquivalence_eval_desc (DiskOperators.degrees m 0) Φ)
  let γ : DiskOperators.degrees m 0 ⋙ Φ ⟶
      (IntN (0 + k)).obj ((zeroAddIndex k).op.obj ((tailIndex m k).op.obj K)) :=
    { app := fun L => TypeCat.ofHom fun (T : DiskTuple m k _ L.unop.len 0) => T.I }
  have hγ : ∀ L, IsIso (γ.app L) := fun L => (isIso_iff_bijective _).2
    ⟨fun (T T' : DiskTuple m k _ L.unop.len 0) h => DiskTuple.ext h (funext fun i => i.elim0),
      fun I => ⟨(⟨(I, fun i => i.elim0), fun i => i.elim0, fun i => i.elim0⟩ :
        DiskTuple m k _ L.unop.len 0), rfl⟩⟩
  have := NatIso.isIso_of_isIso_app γ
  have h2 := (isWeakEquivalence_toUnit_iff (h1.comp (isWeakEquivalence_of_isIso γ))).2
    (IntN.isWeakEquivalence_toUnit (0 + k) _)
  refine IsWeakEquivalence.of_comp_right (IntN.isWeakEquivalence_toUnit (m + k) K) ?_
  rwa [toUnit_unique ((wallPairing m k K).desc ≫ _) (toUnit _)]

end HigherTangle
