import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerEvaluation
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnderlyingObjects

/-!
# The diagrams of composite algebras

A composite algebra of a symmetric monoidal infinity-category `q : V ⟶ N(Fin)` is a diagram in `V`:
the first power of `q` is evaluated at the identity of `⟨1⟩`.

## Main definitions and results

* `InfinityCat.powerValue q n`: evaluation of the first power.
* `InfinityCat.powerUnderlying q`: its restriction to the underlying infinity-categories, an
  equivalence.
* `Supplements.PointedMorita.diagram`: the diagram of a simplex of the Morita family.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat ComparisonTheorems.TCPresentation

noncomputable section

namespace InfinityCat

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) (n : ℕ)

/-- Evaluation of the first power at the identity of `⟨1⟩`. -/
def powerValue : (deltaPower q n (1 : ℕ) : SSet.{u}) ⟶ V :=
  lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
    MonoidalClosed.uncurry ((deltaPower q n (1 : ℕ)).ι ≫ fst _ _)

variable {q n} (hq : IsCoCartesianFibration q)
include hq

/-- The value lies over the set of cells. -/
@[reassoc]
theorem powerValue_comp : powerValue q n ≫ q = deltaPower.proj q n (1 : ℕ) ≫ NDelta.cut n := by
  obtain ⟨e, he, het, -⟩ := exists_evaluation_deltaPower_one (n := n) hq
    (IsPullback.of_hasPullback q (NDelta.cut n))
  rw [powerValue, ← het, ← he, Category.assoc, Category.assoc, pullback.condition]

/-- The value sees which edges are coCartesian. -/
theorem isCoCartesianEdge_powerValue_iff (x : (deltaPower q n (1 : ℕ) : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge q ((powerValue q n).app _ x) ↔
      IsCoCartesianEdge (deltaPower.proj q n (1 : ℕ)) x := by
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} n)
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one (n := n) hq sq
  rw [powerValue, ← het, ← he, isCoCartesianEdge_comp_iff_of_rlp hr]
  exact Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _

omit hq in
variable (q) in
/-- The underlying infinity-category of the first power maps to that of `q`. -/
theorem exists_powerUnderlying (hq : IsCoCartesianFibration q) :
    ∃ f : (deltaUnderlying 1 (deltaPower.proj q 1 (1 : ℕ)) : SSet.{u}) ⟶ underlying q,
      f ≫ (underlying q).ι = (deltaUnderlying 1 _).ι ≫ powerValue q 1 ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp f := by
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  obtain ⟨e, he, het, hr⟩ := exists_evaluation_deltaPower_one (n := 1) hq sq
  have hv : ((deltaUnderlying 1 (deltaPower.proj q 1 (1 : ℕ))).ι ≫ powerValue q 1) ≫ q =
      SSet.const (NFin.pt 1) := by
    rw [Category.assoc, powerValue_comp hq, ← Category.assoc, fibre_ι_comp, SSet.const_comp,
      cut_corolla]
  refine ⟨SSet.Subcomplex.lift _ (range_le_fibre q _ _ hv), SSet.Subcomplex.lift_ι _ _,
    fun {A B} i hi => ⟨fun {a b} w => ?_⟩⟩
  have hw := congrArg (· ≫ (underlying q).ι) w.w
  simp only [Category.assoc, SSet.Subcomplex.lift_ι] at hw
  have hb : (b ≫ (underlying q).ι) ≫ q =
      SSet.const (NDelta.corolla.{u} 1) ≫ NDelta.cut.{u} 1 := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.const_comp, cut_corolla]
  have w' : CommSq (a ≫ (deltaUnderlying 1 (deltaPower.proj q 1 (1 : ℕ))).ι) i e
      (pullback.lift _ _ hb) := ⟨by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, het, Category.assoc, pullback.lift_fst]
      exact hw
    · rw [Category.assoc, Category.assoc, he, fibre_ι_comp, SSet.comp_const, Category.assoc,
        pullback.lift_snd, SSet.comp_const]⟩
  obtain ⟨⟨l, hl, hl'⟩⟩ := (hr i hi).sq_hasLift w'
  have hlp : l ≫ deltaPower.proj q 1 (1 : ℕ) = SSet.const (NDelta.corolla 1) := by
    rw [← he, reassoc_of% hl', pullback.lift_snd]
  refine ⟨⟨⟨SSet.Subcomplex.lift l (range_le_fibre _ _ _ hlp), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (deltaUnderlying 1 (deltaPower.proj q 1 (1 : ℕ))).ι, Category.assoc,
      SSet.Subcomplex.lift_ι, hl]
  · rw [← cancel_mono (underlying q).ι, Category.assoc, SSet.Subcomplex.lift_ι,
      SSet.Subcomplex.lift_ι_assoc, powerValue, ← het, reassoc_of% hl', pullback.lift_fst]

end InfinityCat

namespace Supplements.PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ} (P : PointedMorita q w n)
  (h : IsPointing q w) (hn : 1 ≤ n)

/-- **The diagram** in `V` of a simplex of the Morita family. -/
def diagram {k : ℕ} (x : lastFamily (P.plain.obj (1 : ℕ)) _⦋k⦌ _⦋0⦌) :
    NDelta.over.{u} ((lastShape n).obj ⦋k⦌) ⟶ V :=
  (homVertexEquiv _ _).symm ((P.familyIso h hn).hom.app (op ⦋k⦌) |>.app _ x).1 ≫ powerValue q n

end Supplements.PointedMorita

end
