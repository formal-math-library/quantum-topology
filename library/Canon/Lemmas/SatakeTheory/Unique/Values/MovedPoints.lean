import Canon.Lemmas.LanglandsTheory.ChainMoves.Position
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass

/-!
# Points of the Grassmannian with moved trivialisations

An arc moves the trivialisation of a point of the Grassmannian over an affine open of the curve with
a coordinate.  This does not change the chain with roots, it is natural, and the arc multiplies the
loop of the point.

## Main definitions and results

* `SatakeTheory.OpenWindow.movedBy`: the point with its trivialisation moved.
* `SatakeTheory.OpenWindow.exists_openClass_movedBy`: its class.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement
open LanglandsTheory LanglandsTheory.ChainMoves
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.OpenWindow

section Frames

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A B : RootedGrassmannianPoint k H X 0}

variable (A) in
/-- The point with its trivialisation moved by a point of the group on the disc. -/
def movedFrame (a : Disc A.point.chain (firstNode A) ⟶ hopfGroup k H) :
    RootedGrassmannianPoint k H X 0 where
  point := A.point
  operation_eq := A.operation_eq
  frame := lift A.frame a ≫ (A.point.chain.torsor (firstNode A)).act
  frame_proj := act_proj_eq_id (firstNode A) A.frame_proj a

/-- Maps of points are maps of the points with moved trivialisations. -/
def movedFrameHom (φ : A ⟶ B) {a : Disc A.point.chain (firstNode A) ⟶ hopfGroup k H}
    {b : Disc B.point.chain (firstNode B) ⟶ hopfGroup k H}
    (h : functionsTestHom X (pushOn φ) ≫ a = b) : movedFrame A a ⟶ movedFrame B b where
  hom := φ.hom
  operation_eq := φ.operation_eq
  frame_eq := by
    subst h
    exact (lift_act_restricted _ a ⟨B.frame_proj, φ.frame_eq⟩).2

end Frames

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {A B : RootedGrassmannianPoint k H X 0} (hA : IsLabelIn V A) (hB : IsLabelIn V B)

/-- The inverse of an arc as a point of the group on the disc. -/
def discArc (γ : ArcGroup k H A.point.chain.algebra) :
    Disc A.point.chain (firstNode A) ⟶ hopfGroup k H :=
  (testPointsEquiv (openSeries hA.isDiscIn hV hs)).symm γ⁻¹

theorem functionsTestHom_comp_discArc
    (f : A.point.chain.discOn Set.univ ⟶ B.point.chain.discOn Set.univ)
    (γ : ArcGroup k H A.point.chain.algebra) :
    functionsTestHom X f ≫ discArc hV hs hA γ =
      discArc hV hs hB (pointsMap k H (PowerSeries.mapAlgHom f.map.hom) γ) := by
  refine (testPointsEquiv (openSeries hB.isDiscIn hV hs)).injective ?_
  refine (testPointsEquiv_comp (φ := openSeries hA.isDiscIn hV hs)
    (g := PowerSeries.mapAlgHom f.map.hom) (AlgHom.congr_fun
      (openSeries_comp hA.isDiscIn hB.isDiscIn hV hs f)) (discArc hV hs hA γ)).trans ?_
  rw [discArc, discArc, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_inv]

/-- The point with its trivialisation moved by an arc. -/
@[reducible] def movedBy (γ : ArcGroup k H A.point.chain.algebra) :
    RootedGrassmannianPoint k H X 0 :=
  movedFrame A (discArc hV hs hA γ)

/-- The loops of points of the group on the punctured disc. -/
def openLoop : (Disc A.point.chain (PointFibre.offNode A) ⟶ hopfGroup k H) →*
    LoopGroup k H A.point.chain.algebra :=
  ChainMoves.pointMap (openLaurent hA.isDiscIn hV hs).toAlgHom

/-- The loop of the inverse of an arc. -/
theorem openLoop_discArc (γ : ArcGroup k H A.point.chain.algebra) :
    openLoop hV hs hA (discMap (firstNode_le_offNode A) ≫ discArc hV hs hA γ) =
      ArcGroup.toLoopGroup k H _ γ⁻¹ := by
  have e : discMap (firstNode_le_offNode A) =
      testHom (functionsFunctor.map (puncture (A.point.chain.discOn Set.univ))) :=
    ChainPoint.functionsTestHom_congr rfl
  refine (pointMap_toAlgHom _ _).trans ?_
  rw [e]
  refine (testPointsEquiv_comp (φ := openSeries hA.isDiscIn hV hs)
      (openLaurent_puncture hA.isDiscIn hV hs) (discArc hV hs hA γ)).trans ?_
  rw [discArc, MulEquiv.apply_symm_apply]
  rfl

variable [Algebra.FinitePresentation k H]

/-- **An arc multiplies the loop of a point.** -/
theorem exists_openClass_movedBy
    {t : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    (ht : t ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _) :
    ∃ g, openClass hV hs hA = loopTorsorClass k H A.point.chain.algebra g ∧ ∀ γ,
      openClass hV hs (A := movedBy hV hs hA γ) hA =
        loopTorsorClass k H A.point.chain.algebra (ArcGroup.toLoopGroup k H _ γ * g) := by
  obtain ⟨b, hb, -⟩ := existsUnique_isMove (firstNode_le_offNode A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj ht
  refine ⟨openLoop hV hs hA b, openClass_eq_loopTorsorClass hV hs hA hb, fun γ => ?_⟩
  have h : openLoop hV hs hA ((discMap (firstNode_le_offNode A) ≫ discArc hV hs hA γ)⁻¹ * b) =
      ArcGroup.toLoopGroup k H _ γ * openLoop hV hs hA b := by
    rw [map_mul, map_inv, openLoop_discArc, map_inv, inv_inv]
  rw [← h]
  exact openClass_eq_loopTorsorClass (A := movedBy hV hs hA γ) hV hs hA
    (hb.act_left (discArc hV hs hA γ))

end SatakeTheory.OpenWindow

end
