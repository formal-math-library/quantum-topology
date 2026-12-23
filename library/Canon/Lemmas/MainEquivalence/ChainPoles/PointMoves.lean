import Canon.Lemmas.MainEquivalence.ChainPoles.ChainMoves
import Canon.Lemmas.MainEquivalence.Hecke.PointDisc
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.DistinctPoints

/-!
# The disc at one point of a chain

Over a field the points of a chain are equal or disjoint.  So the disc of the chain restricts to
that of each of its points, and the punctured disc to the punctured disc of the point.

## Main results

* `MainEquivalence.exists_toPointDisc`: the maps of discs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.ChainPoint
open LanglandsStatement.FactorisationOperation
open SatakeTheory.MainEquivalence (pointDisc)
open SatakeTheory.PointFibre (allPunctured)

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : ChainPoint.{u, u + 1} X G}

/-- **The disc of a chain over a field restricts to that of each point.** -/
theorem exists_toPointDisc (h : (colour C.operation).isHecke = true) {R : CommAlgCat.{u} k}
    (hR : IsField R) {ψ : C.algebra ⟶ R} {i : Label C.operation} {x : testScheme R ⟶ X}
    (hx : testHom ψ ≫ C.points i = x) :
    (∃ f : ((startNode h).around Set.univ).disc C.points ⟶ pointDisc x, f.map = ψ) ∧
      ∃ f : ((endNode h).offPoints Set.univ).disc C.points ⟶ allPunctured (pointDisc x),
        f.map = ψ := by
  have hi : ∀ q ∈ ({x} : Finset (testScheme R ⟶ X)),
      ∃ p ∈ ChainNode.pointsAt C.points Set.univ, testHom ψ ≫ p = q := fun q hq =>
    ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩, hx.trans (Finset.mem_singleton.1 hq).symm⟩
  refine ⟨⟨⟨ψ, hi, fun p hp => ?_⟩, rfl⟩, ⟨⟨ψ, hi, fun p hp => ?_⟩, rfl⟩⟩
  · obtain ⟨_, hj, -⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact hj.elim
  · refine or_iff_not_imp_left.2 fun h' t q e => SatakeTheory.liesOffGraphs_of_ne hR (x := x)
      (fun e => h' (Finset.mem_singleton.2 e.symm)) t PUnit.unit (e.trans ?_)
    exact congrArg (fun y : testScheme R ⟶ X => _ ≫ _ ≫ y.left) (Finset.mem_singleton.1 q.2)

end MainEquivalence

end
