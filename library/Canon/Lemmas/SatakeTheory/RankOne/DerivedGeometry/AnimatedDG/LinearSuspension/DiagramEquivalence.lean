import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.DiagramStages
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.TowerForms
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.Points
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AnimatedDG.LinearSuspension.CellsEquivalence

/-!
# The simplicial algebra of a diagram and its semifree algebra

For a diagram `p` of polynomial algebras over a `ℚ`-algebra the family `cellPoints p` gives a Moore
equivalence from the simplicial algebra of `p` to the cycles of degree zero of the forms with
coefficients in its semifree algebra: it holds over the empty skeleton, passes to the next skeleton
as cells are adjoined freely on both sides, and passes to the union.

* `DerivedGeometry.isMooreEquivalence_skeletonForms`.
* `DerivedGeometry.isMooreEquivalence_cellPoints`: the equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite
open DerivedGeometry.CellCoordinates

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u}} (p : K ⟶
    nerve (PolynomialAlgebraCat k))

/-- The stages of the algebra of a diagram are equivalent to those of its tower. -/
theorem isMooreEquivalence_skeletonForms (N : ℕ) :
    IsMooreEquivalence (Functor.whiskerRight (skeletonForms p N) (additiveGroupFunctor k)) := by
  induction N with
  | zero =>
    exact isMooreEquivalence_groundAlgebra (bijective_algebraMap_skeletonAlgebra_zero p) _
  | succ N ih =>
    exact IsMooreEquivalence.of_cells
      (z := cellCycle ((diagramTower p).stage N).state)
      (hz := cellCycle_mem ((diagramTower p).stage N).state)
      (hdz := d_cellCycle ((diagramTower p).stage N).state)
      (ι := skeletonStep p N)
      (x := fun q : DiagramCell ((diagramTower p).stage N).state => skeletonVariable q)
      (φ := skeletonForms p N) (φ' := skeletonForms p (N + 1))
      (fun d a => congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app (skeletonForms_step p N) d) a))
      (fun q => ⟨cellFiller ((diagramTower p).stage N).state q,
        cellFiller_mem ((diagramTower p).stage N).state q,
        congrArg Subtype.val (skeletonForms_skeletonVariable p q)⟩)
      (eq_zero_of_neg_diagramTower p N)
      (fun q _ θ hθ => exists_skeletonStep_eq_map q θ hθ)
      (fun d => bijective_skeletonEval p N d) ih

theorem mapForms_embHom_injective (N : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (mapForms (CellTower.embHom (diagramTower p) N) d) :=
  mapForms_injective (i := CellTower.embHom (diagramTower p) N)
    (CellTower.retract (diagramTower p) N).toLinearMap
    (fun a => CellTower.retract_emb (diagramTower p) N a) d

/-- The inclusion of the cycles of a stage. -/
abbrev stageCyclesIncl (N : ℕ) : additiveGroups (cycleAlgebra ((diagramTower p).stage N).R) ⟶
    additiveGroups (cycleAlgebra (cellAlgebra p)) :=
  Functor.whiskerRight (cycleAlgebraMap (CellTower.embHom (diagramTower p) N))
    (additiveGroupFunctor k)

theorem stageCyclesIncl_injective (N : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((stageCyclesIncl p N).app d) :=
  zeroCyclesMap_injective_of_mapForms d (mapForms_embHom_injective p N d)

theorem exists_stageCyclesIncl_eq (d : SimplexCategoryᵒᵖ)
    (z : (additiveGroups (cycleAlgebra (cellAlgebra p))).obj d) :
    ∃ N, ∀ N', N ≤ N' → ∃ z', (stageCyclesIncl p N').app d z' = z := by
  obtain ⟨N, hN⟩ := exists_mapForms_embHom p (show (cycleAlgebra (cellAlgebra p)).obj d from z).1
  exact ⟨N, fun N' h => exists_zeroCyclesMap_eq (mapForms_embHom_injective p N' d) _ (hN N' h)⟩

theorem skeletonForms_stageCyclesIncl (N : ℕ) :
    Functor.whiskerRight (skeletonForms p N) (additiveGroupFunctor k) ≫ stageCyclesIncl p N =
      Functor.whiskerRight (skeletonIncl p N) (additiveGroupFunctor k) ≫
        Functor.whiskerRight (diagramAlgebra.desc p (cellPoints p)) (additiveGroupFunctor k) :=
  ((Functor.whiskerRight_comp _ _ _).symm.trans
    (congrArg (Functor.whiskerRight · (additiveGroupFunctor k)) (skeletonForms_emb p N))).trans
      (Functor.whiskerRight_comp _ _ _)

/-- **The simplicial algebra of a diagram and the cycles of the forms of its semifree algebra are
equivalent.** -/
theorem isMooreEquivalence_cellPoints :
    IsMooreEquivalence (algebraGroupMap (diagramAlgebra.desc p (cellPoints p))) := by
  exact IsMooreEquivalence.of_union
    (fun N : ℕ => Functor.whiskerRight (skeletonForms p N) (additiveGroupFunctor k))
    (fun N => Functor.whiskerRight (skeletonIncl p N) (additiveGroupFunctor k))
    (stageCyclesIncl p) (fun N d => skeletonIncl_injective p N d)
    (stageCyclesIncl_injective p) (skeletonForms_stageCyclesIncl p)
    (fun d a => ⟨d.unop.len + 1, fun N h => skeletonIncl_surjective p (by omega) a⟩)
    (exists_stageCyclesIncl_eq p) (isMooreEquivalence_skeletonForms p)

end SatakeTheory.RankOne.DerivedGeometry

end
