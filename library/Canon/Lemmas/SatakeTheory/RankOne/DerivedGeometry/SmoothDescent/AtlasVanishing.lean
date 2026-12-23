import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.InfinityCat.CechConerveEdge

/-!
# Degrees of the homology of sheaves are read on a smooth atlas

Along a map of dg points the values of a sheaf are base changes.  So connectivity passes along all
maps and vanishing of homology in a degree along flat ones, and the latter descends along flat
maps that together see every prime.  A smooth atlas supplies such maps from each point to points
under its members, flat over the members when the point is smooth.  Hence a sheaf has connective,
or coconnective, pullback to a smooth atlas exactly when it has connective, or coconnective,
values at all smooth dg points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

namespace SatakeTheory.RankOne.InfinityCat

variable {X Z : SSet.{u}} {F : X ⟶ Z}

/-- An edge whose class is an isomorphism is invertible. -/
theorem isInvertibleEdge_of_isIso_class [Quasicategory X] {x y : X _⦋0⦌} (e : SSet.Edge x y)
    (h : IsIso (homMk (V := (truncation 2).obj X) e.toTruncated)) :
    InfinityCat.IsInvertibleEdge e := by
  obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk e h
  exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩

/-- An equivalence meets every vertex up to an invertible edge. -/
theorem IsEquivalence.exists_edge_to_app (hF : IsEquivalence F) (z : Z _⦋0⦌) :
    ∃ (x : X _⦋0⦌) (j : SSet.Edge z (F.app _ x)), InfinityCat.IsInvertibleEdge j := by
  obtain ⟨hX, hZ, -⟩ := id hF
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨⟨⟨x⟩⟩, ⟨m⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (hoFunctor.map F).toFunctor) (Truncated.HomotopyCategory.mk z)
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq (E := Z) (x := z) (y := F.app _ x) m.inv
  refine ⟨x, j, isInvertibleEdge_of_isIso_class j ?_⟩
  rw [hj]
  exact m.isIso_inv

/-- An equivalence is full on edges. -/
theorem IsEquivalence.exists_edge_lift (hF : IsEquivalence F) {x x' : X _⦋0⦌} {z : Z _⦋0⦌}
    (f : SSet.Edge (F.app _ x) z) (j : SSet.Edge z (F.app _ x')) :
    ∃ e : SSet.Edge x x', Nonempty (SSet.Edge.CompStruct f j (e.map F)) := by
  obtain ⟨hX, hZ, -⟩ := id hF
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨m, hm⟩ := (hoFunctor.map F).toFunctor.map_surjective
    (homMk (V := (truncation 2).obj Z) f.toTruncated ≫ homMk j.toTruncated :
      (hoFunctor.map F).toFunctor.obj (Truncated.HomotopyCategory.mk x) ⟶
        (hoFunctor.map F).toFunctor.obj (Truncated.HomotopyCategory.mk x'))
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := X) m
  exact ⟨e, (TwoCells.nonempty_compStruct_iff _ _ _).2
    (hm.symm.trans (hoFunctor_map_homMk F e))⟩

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

namespace Prestack

open _root_.DerivedGeometry.Prestack

variable {Y : Prestack k}

/-- A map of dg points is that of a map of semifree algebras. -/
theorem exists_algebraEdge_of_edge {w z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge w z) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ w = algebraVertex R) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge ∧
      Y.proj.app _ (e.map (dgPoints.point Y)).edge =
        ((algebraEdge φ).map (toAnimated k)).edge := by
  obtain ⟨S, hS⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ z)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((e.map (dgPoints.algebra Y)).ofEq hR hS.symm)
  exact ⟨S, φ, hφ.symm, e.edge.2.trans (congrArg ((toAnimated k).app _) hφ.symm)⟩

variable (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

/-- Every point has an invertible edge to a dg point. -/
theorem exists_dgPoint_model (y : Y.points _⦋0⦌) :
    ∃ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (j : SSet.Edge y ((dgPoints.point Y).app _ w)), InfinityCat.IsInvertibleEdge j :=
  (isEquivalence_dgPoints_fst hT Y).exists_edge_to_app y

end Prestack

end SatakeTheory.RankOne.DerivedGeometry
