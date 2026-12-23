/-
The space of a framed flow category and the realisation of a spatial refinement.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.CellQuotient
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Comparison
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Realization
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.CellEquivalence
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Cells
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Comparison
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.ConeBoundary

/-!
# The space of a framed flow category and the realisation of a spatial refinement

Let the old coordinates of a framed flow category come from a framing of the cube flow category.
The new coordinates give little boxes, and these a spatial refinement.  Its homotopy colimit and the
space of the framed flow category are built from cells for the same objects, and the map from the
second to the first is an equivalence on every cell.

## Main results

* `StatementNotions.KhovanovFlow.exists_stablyEquivalent_hocolim`: the two spaces are stably
  equivalent.
-/

universe u

open CategoryTheory Bicategory Burnside Topology BoxMap HomotopyCoherentDiagram

namespace StatementNotions.KhovanovFlow

attribute [local instance] SpatialRefinement.compactSpace_wedge

/-- The numbers of the cells matter only by their order. -/
theorem IsCellular.of_lt {ι : Type*} {K : ι → Type*} [∀ x, TopologicalSpace (K x)] {g g' : ι → ℕ}
    {B : ∀ x, Set (K x)} {X : Type*} [TopologicalSpace X] {pt : X} {q : ∀ x, K x → X}
    (h : IsCellular g B pt q) (hg : ∀ x y, g x < g y → g' x < g' y) : IsCellular g' B pt q :=
  { h with
    boundary := fun x a ha => (h.boundary x a ha).imp id fun ⟨y, hy, h⟩ => ⟨y, hg _ _ hy, h⟩ }

variable {n N b : ℕ} {d e : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- The maps of the cells of the homotopy colimit of a spatial refinement. -/
noncomputable def refinementMap {k : ℕ} (R : SpatialRefinement F k) (u : Cube n)
    (y : WedgeData F k u) : (Hocolim (CubePlus.extend R.diagram)).right :=
  coneCell (CubePlus.extend R.diagram) u y

/-- The homotopy colimit of a spatial refinement is built from the cells. -/
theorem isCellular_cellValue (R : SpatialRefinement F (sphereDimension b d e)) :
    IsCellular (FlowCategory.level b)
      (fun x : FlowCategory F => coneBoundary x.vertex {t | ∃ j, t j = 0 ∨ t j = 1})
      (Hocolim (CubePlus.extend R.diagram)).pt (cellValue (refinementMap R)) :=
  (isCellular_hocolim R).of_lt fun _ _ h => Nat.add_lt_add_left h b

variable {J : FlowFraming (CubeFlowCategory n) (FlowCategory.level b) d}
  {κ : Shift (FlowCategory F) (FlowCategory.level b) e}
  (T : ((J.pullback F).extend κ).Thickening) (T' : J.Thickening) (hr : T'.radius = T.radius)
  (hb : T'.bound = T.bound)

/-- The maps of the cells of the homotopy colimit fit together. -/
theorem isCellMap_refinementMap {R : SpatialRefinement F (sphereDimension b d e)}
    (hR : ∀ ⦃v w : Cube n⦄ (p : Quiver.Path v w), NoIdentity p → 0 < p.length →
      ∀ t : ℕ → unitInterval, R.boxes p (fun j => t j) =
        boxes T (composePath p) ⟨chainPoint p t, chainPoint_mem_permutohedron p t⟩) :
    IsCellMap T (refinementMap R) where
  continuous _ := (coneCell (CubePlus.extend R.diagram) _).continuous
  base _ _ _ := coneCell_pt (CubePlus.extend R.diagram) _ _ _
  one _ _ _ _ h := coneCell_one (CubePlus.extend R.diagram) _ h
  glue _ _ f hw p _ _ hc _ _ hs z := coneCell_glue_induced hR f hw p hc hs z

include hr hb in
/-- **The space of a framed flow category** whose old coordinates come from the cube flow category
is the homotopy colimit of a spatial refinement, up to stable equivalence. -/
theorem exists_stablyEquivalent_hocolim (hJ : IsTransverseFamily fun _ => J) :
    ∃ R : SpatialRefinement F (sphereDimension b d e), ∀ m : ℤ,
      FormalSuspension.StablyEquivalent ⟨T.realization, m⟩
        ⟨Hocolim (CubePlus.extend R.diagram), m⟩ := by
  obtain ⟨R, hR⟩ := exists_spatialRefinement T
  obtain ⟨f, hf⟩ := exists_comparison T T' hr hb (isCellMap_refinementMap T hR)
  have hY := isCellular_cellValue R
  have hB := fun x : FlowCategory F => cofibred_coneBoundary x.vertex
    (cofibred_cubeBoundary (sphereDimension b d e))
  have : T2Space (Hocolim (CubePlus.extend R.diagram)).right :=
    Hocolim.t2Space (CubePlus.extend R.diagram) CubePlus.eq_of_hom
  -- on the quotients of the cells by their boundaries the map is an equivalence
  choose P c hP hc using fun x : FlowCategory F =>
    exists_isCellQuotient.{0, u} (cofibred_cellBoundary T x).isClosed
  choose P' c' hP' hc' using fun x => exists_isCellQuotient.{0, u} (hB x).isClosed
  choose φ hφ hφ' using fun x =>
    exists_basedHomotopyEquiv_cellPoint T T' hr hb hJ x (hc x) (hc' x)
  refine ⟨R, IsCellular.stablyEquivalent (isCellular_realization T) hY (cofibred_cellBoundary T) hB
    hc hc' φ f (fun x a ha => ?_) fun x a k hk ha => ?_⟩
  · by_cases haE : a ∈ Set.range (cellPoint T T' hr hb x)
    · obtain ⟨k, rfl⟩ := haE
      rw [hφ] at ha
      rw [(hf x).1]
      exact mem_part_iff.2 ((hY.boundary x k (((hc' x).eq_iff k).1 ha)).imp id
        fun ⟨y, hy, b, hb⟩ => ⟨y, hy, b, hb⟩)
    · rw [(hf x).2 a haE]
      exact pt_mem_part _ _ _
  · by_cases haE : a ∈ Set.range (cellPoint T T' hr hb x)
    · obtain ⟨k', rfl⟩ := haE
      rw [hφ] at ha
      rw [(hf x).1, (hc' x).eq_of_eq k hk k' ha.symm]
    · rw [hφ' x a haE] at ha
      exact absurd (((hc' x).eq_iff k).1 ha.symm) hk

end StatementNotions.KhovanovFlow
