import Canon.Lemmas.HigherCat.CoherentHomExchange
import Canon.Lemmas.HigherCat.CoherentReindexEquivalence
import Canon.Lemmas.Tangle.Higher.LittleDisks.GlueTransformation
import Canon.Tangle.Higher.MonoidalFunctors

/-!
# Monoidal functors out of framed tangles and the little disks operad

The little `m`-disks operad acts on the framed tangles in the disk.  It also acts on the `m`-fold
loops in a delooping with its unit: these are the coherent maps from the placements of little disks
between walls.  The monoidal functors out of framed tangles, which are the maps of deloopings with
their units, are the coherent transformations of these two actions.

## Main definitions and results

* `HigherTangle.diskLoops m k G`: the action of the little disks operad on the `m`-fold loops.
* `HigherTangle.Tang.toDiskMaps m k G`: the map from the monoidal functors to the coherent
  transformations of the two actions.
* `HigherTangle.isWeakEquivalence_toDiskMaps_app`: it is a weak equivalence at every level.
-/

open CategoryTheory Opposite Simplicial InfinityCat HigherBord HigherCat

namespace HigherTangle

variable (m k : ℕ)

/-- The `m`-fold loops in a delooping with its unit, with the action of the little disks operad: at
an object of the category of operators they are the coherent maps from the placements of disks. -/
noncomputable def diskLoops (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    DiskOperators m × (Fin k → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  coherentMaps (pointedPlacements m) (joinArrow m k ⋙ G)

/-- The last entries of multi-indices over an arrow. -/
theorem joinArrow_comp_tailIndex :
    joinArrow m k ⋙ CategoryTheory.Prod.snd (Fin 2) _ ⋙ (tailIndex m k).op =
      CategoryTheory.Prod.snd _ _ :=
  congrArg (· ⋙ CategoryTheory.Prod.snd _ _) (joinArrow_comp_splitArrow m k)

/-- Placements of little disks filled with tuples of tangles, over joined multi-indices. -/
noncomputable def joinedGlue :
    bimoduleBar (diskTuples m k) (pointedPlacements m) ⟶
      joinArrow m k ⋙ arrowFunctor (Tang.empty 0 m k) :=
  eqToHom (congrArg (· ⋙ bimoduleBar (diskTuples m k) (pointedPlacements m))
    (joinArrow_comp_splitArrow m k).symm) ≫ Functor.whiskerLeft (joinArrow m k)
      (glueTransformation m k)

/-- They are the framed tangles with their unit, up to weak equivalence. -/
theorem isWeakEquivalence_joinedGlue_app
    (a : (Fin 2 × (Fin m → SimplexCategory)ᵒᵖ) × (Fin k → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((joinedGlue m k).app a) := by
  rw [joinedGlue, NatTrans.comp_app]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_glueTransformation_app m k _)

/-- Monoidal functors out of framed tangles give coherent transformations of the actions of the
little disks operad, from the tangles in the disk to the `m`-fold loops. -/
noncomputable def Tang.toDiskMaps (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    Tang.monoidalFun m k G ⟶
      coherentHom (CategoryTheory.Prod.snd (DiskOperators m) _) (diskTuples m k ⋙ discrete)
        (diskLoops m k G) :=
  coherentHom.map (joinArrow m k) (joinArrow_comp_tailIndex m k) (joinedGlue m k) (𝟙 _) ≫
    coherentHomExchange (diskTuples m k) (pointedPlacements m) (joinArrow m k ⋙ G)

/-- **Monoidal functors out of framed tangles** are the coherent transformations of the actions of
the little disks operad. -/
theorem isWeakEquivalence_toDiskMaps_app
    {G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ a, SSet.KanComplex (G.obj a)) (κ : (Fin k → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Tang.toDiskMaps m k G).app κ) := by
  have := isIso_coherentHomExchange (diskTuples m k) (pointedPlacements m) (joinArrow m k ⋙ G)
  refine (coherentHom.isWeakEquivalence_map_app (joinArrow m k) (splitArrow m k)
    (splitArrow_comp_joinArrow m k) (joinArrow_comp_splitArrow m k) _ _
      (isWeakEquivalence_joinedGlue_app m k) hG κ).comp
        (isWeakEquivalence_of_isIso ((coherentHomExchange _ _ _).app κ))

end HigherTangle
