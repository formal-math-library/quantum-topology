/-
Isotopies of coloured ribbon diagrams over the square: 3-balls and diagrams with the same
figure.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.Parameters
import Canon.Lemmas.RibbonGraph.Diagrams
import Mathlib.Analysis.Convex.GaugeRescale

open CategoryTheory MonoidalCategory Set FurtherNotions.CouponTurn
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

/-- Every compact convex set of space with an interior point is a 3-ball. -/
theorem isThreeBall_of_convex {K : Set (ℝ × ℝ × ℝ)} (hK : Convex ℝ K) (hc : IsCompact K)
    (hne : (interior K).Nonempty) : IsThreeBall K := by
  let φ : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 : Convex ℝ (φ '' K) := hK.linear_image φ.toLinearMap
  have h2 : (interior (φ '' K)).Nonempty := by
    have := φ.toHomeomorph.image_interior K
    rw [← show φ.toHomeomorph '' interior K = interior (φ '' K) from this]
    exact hne.image _
  have h3 : Bornology.IsBounded (φ '' K) := (hc.image φ.continuous).isBounded
  obtain ⟨e, -, he, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall h1 h2 h3
  have h4 : IsClosed (φ '' K) := (hc.image φ.continuous).isClosed
  rw [h4.closure_eq] at he
  exact ⟨(φ.toHomeomorph.image K).trans ((e.image (φ '' K)).trans (Homeomorph.setCongr he))⟩

/-- The cube `[0, 1]³` as a product of three intervals. -/
theorem cube_eq_prod :
    Icc (0 : ℝ × ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  ext ⟨x, y, z⟩
  simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
    mem_prod]
  tauto

/-- The cube is a 3-ball. -/
theorem isThreeBall_cube : IsThreeBall (Icc (0 : ℝ × ℝ × ℝ) 1) := by
  rw [cube_eq_prod]
  refine isThreeBall_of_convex ((convex_Icc 0 1).prod ((convex_Icc 0 1).prod (convex_Icc 0 1)))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) ?_
  rw [interior_prod_eq, interior_prod_eq, interior_Icc]
  exact ⟨(1 / 2, 1 / 2, 1 / 2), by norm_num⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The deformation that does not move is an isotopy from a diagram to every diagram whose figure
differs by the parameters of the coupons only. -/
theorem Diagram.isIsotopy_id_of_forgetParameters_eq {D D' : Diagram A B}
    (h : forgetParameters D'.figure = forgetParameters D.figure) : D.IsIsotopy (fun _ p => p) D' :=
  ⟨contDiff_snd, fun _ => rfl, ⟨Icc 0 1, isThreeBall_cube, subset_rfl, fun _ _ _ => rfl⟩,
    fun _ _ => ⟨injOn_id _, D, (Figure.map_id _).symm⟩,
    h.trans (congrArg _ (Figure.map_id _).symm)⟩

/-- The deformation that does not move is an isotopy from a diagram to every diagram with the
same figure. -/
theorem Diagram.isIsotopy_id {D D' : Diagram A B} (h : D'.figure = D.figure) :
    D.IsIsotopy (fun _ p => p) D' :=
  isIsotopy_id_of_forgetParameters_eq (congrArg _ h)

/-- Two diagrams with the same figure are isotopic, by the isotopy that does not move. So a
diagram is isotopic to every diagram obtained from it by renumbering its ribbons and coupons or
by changing the parametrisation of its ribbons. -/
theorem Diagram.isotopic_of_figure_eq {D D' : Diagram A B} (h : D'.figure = D.figure) :
    D.IsotopicB D' :=
  Or.inl ⟨fun _ p => p, Diagram.isIsotopy_id h⟩

end RibbonGraphB
