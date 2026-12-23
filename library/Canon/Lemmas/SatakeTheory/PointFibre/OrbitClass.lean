import Canon.Lemmas.LanglandsTheory.LoopFamilies.Chains
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre
import Canon.Lemmas.SatakeTheory.PointFibre.KPoints
import Canon.Lemmas.SatakeTheory.PointFibre.LoopClass

/-!
# The orbit sets of the fibre are the Schubert cells of the affine Grassmannian

The point of the affine Grassmannian of a rational point of the fibre is the class of a loop, and
the point lies in the orbit set of a dominant cocharacter exactly when that loop lies in the orbit
of the cocharacter under arcs.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 2.1.5.

## Main results

* `SatakeTheory.PointFibre.exists_loop_mem_orbitPoints_iff`: the orbit sets of the fibre are the
  orbits of arcs on the affine Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands LanglandsStatement
open LanglandsTheory.ChainMoves
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.PointFibre

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}
  (ht : IsUniformizerAt (ratPoint x) t)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

/-- A rational point of the fibre is the class of a loop which lies in the orbit of a dominant
cocharacter exactly when the point lies in its orbit set. -/
theorem exists_loop_mem_orbitPoints_iff (a : (grassmannianGerbeAt (H := H) x).obj)
    (e : a.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k) :
    ∃ g : LoopGroup k H k,
      (torsorGrassmannian (hopfGroup k H)).map e.hom (pointClass a.obj.obj ht a.property) =
          loopTorsorClass k H (CommAlgCat.of k k) g ∧
        ∀ l : Λ →+ ℤ, a ∈ pointsOver x (orbitPoints P x l) ↔
          P.IsDominant l ∧ loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l := by
  let A : RootedGrassmannianPoint k H X 0 := a.obj.obj
  have hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x := a.property
  have hA' : ∀ i, A.point.chain.points i =
      constantPoint (ratPoint x) (A.point.chain.algebra : Type u) :=
    fun i => (hA i).trans (testHom_ofId_comp _ x)
  obtain ⟨s, hs⟩ := exists_lastSection ht hA e
  obtain ⟨b, hb, -⟩ := existsUnique_isMove (firstNode_le_offNode A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs
  let := uniquePoint A hA
  refine ⟨LanglandsTheory.ChainMoves.pointMap
      (LanglandsTheory.LoopFamilies.groundCoordinates ht A e hA').toAlgHom b, ?_,
    fun l => mem_pointsOver_orbitPoints.trans <| and_congr_right fun _ =>
      LanglandsTheory.LoopFamilies.hasPosition_iff_of_move P ht A e hA' hb l⟩
  refine (congrArg ((torsorGrassmannian (hopfGroup k H)).map e.hom)
    (pointClass_eq_loopTorsorClass ht hA hb)).trans ((map_loopTorsorClass k H e.hom _).trans ?_)
  rfl

end SatakeTheory.PointFibre

end
