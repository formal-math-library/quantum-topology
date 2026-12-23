import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellAcyclic
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsSections
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.TowerSections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.ConnectionSections

/-!
# A point of finite type and its thickenings, with strict models of sections on them

A point `y` of finite type is adjoined as an initial object to the tower of its thickenings, whose
members lie under the tautological point. The resolutions of their algebras form a family of
algebras under that of `y`. On this diagram a coCartesian section of the family of modules in one
position is equivalent to the strict base changes of its module at `y`.

## Main definitions and results

* `DerivedGeometry.exists_eq_tupleVertex_oneTuple`: vertices in one position are one-tuples.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A vertex of the family over an algebra and one position is the tuple of one module. -/
theorem exists_eq_tupleVertex_oneTuple {k : Type u} [CommRing k] [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (v : (moduleFamily k) _⦋0⦌)
    (hv : (moduleFamilyProj k).app _ v = (algebraVertex R, NFin.pt.{u + 1} 1)) :
    ∃ M : SemifreeModule R.1.obj, v = tupleVertex (oneTuple R M) := by
  let x : (moduleCategory R) _⦋0⦌ :=
    ⟨⟨v, (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.fst hv)⟩,
      (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.snd hv)⟩
  exact ⟨moduleOf R x, (CoherentNerve.eq_ofNerve_zero _ : v = tupleVertex (tupleOf v)).trans
    (congrArg tupleVertex (tupleOf_moduleCategoryIncl R x))⟩

namespace DeRhamLine

open _root_.DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k]

variable {k}

/-- A thickening of an algebra of finite type is of finite type. -/
theorem finiteType_thickening {A : Type u} [CommRing A] [Algebra k A] [Algebra (Polynomial k) A]
    [Algebra.FiniteType k A] (m : ℕ) : Algebra.FiniteType k (Thickening k A m) := by
  have h : Algebra.FiniteType A (AdjoinRoot ((Polynomial.X : Polynomial A) ^ m)) := inferInstance
  exact Algebra.FiniteType.trans (A := Thickening k A m) (S := A) inferInstance h

end DeRhamLine

end SatakeTheory.RankOne.DerivedGeometry
