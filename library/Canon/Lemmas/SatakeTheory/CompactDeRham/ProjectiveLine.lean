import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Canon.Lemmas.LanglandsStatement.Satake.FrameChartPoints
import Canon.Lemmas.SatakeTheory.CompactDeRham.Cell

/-!
# Compactly supported cohomology of the projective line

The projective line is the union of a chart, an affine line, and a point. In the structure module
the affine line has compactly supported cohomology in degree one only, the point in degree minus
one only, each time a line, and the projective line has both.

## Main results

* `SatakeTheory.ProjectiveLine.finrank_compactDeRham_affineLine`
* `SatakeTheory.ProjectiveLine.finrank_compactDeRham_point`
* `SatakeTheory.ProjectiveLine.finrank_compactDeRham_univ`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  MvPolynomial

noncomputable section

namespace SatakeTheory.ProjectiveLine

section Strata

variable {X : TopCat.{u}} {U : Set X} (hU : IsOpen U)

/-- An open subset and its complement as strata. -/
def openStrata : Strata X (Fin 2) where
  stratum := ![Uᶜ, U]
  isLocallyClosed := Fin.forall_fin_two.2 ⟨hU.isClosed_compl.isLocallyClosed, hU.isLocallyClosed⟩
  disjoint := by
    simp [_root_.Pairwise, Fin.forall_fin_two, Function.onFun, disjoint_compl_left,
      disjoint_compl_right]
  isClosed C := by
    by_cases h1 : (1 : Fin 2) ∈ C
    · have h0 : (0 : Fin 2) ∈ C := C.lower (Fin.zero_le 1) h1
      rw [show (⋃ a ∈ C, ![Uᶜ, U] a) = Set.univ from Set.ext fun x => by
        simp [Fin.exists_fin_two, h0, h1, em']]
      exact isClosed_univ
    · by_cases h0 : (0 : Fin 2) ∈ C
      · rw [show (⋃ a ∈ C, ![Uᶜ, U] a) = Uᶜ from Set.ext fun x => by
          simp [Fin.exists_fin_two, h0, h1]]
        exact hU.isClosed_compl
      · rw [show (⋃ a ∈ C, ![Uᶜ, U] a) = ∅ from Set.ext fun x => by
          simp [Fin.exists_fin_two, h0, h1]]
        exact isClosed_empty

theorem closedUnion_openStrata_top : (openStrata hU).closedUnion ⊤ = Set.univ :=
  Set.eq_univ_of_forall fun x => (openStrata hU).mem_closedUnion.2 <| by
    simp [openStrata, Fin.exists_fin_two, em']

end Strata

section Charts

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [CommRing k] (i : Fin 2)

/-- A chart of the projective line is the locus of a coordinate. -/
theorem opensRange_chart :
    (projectiveLine.chart k i).opensRange = Proj.basicOpen (grading 1 k) (X i) := by
  change (Spec.map (projectiveLine.chartEquiv k i).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading 1 k) (X i) (coordinate_mem 1 k i) one_pos).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

/-- The coordinate of a chart is the quotient of the two homogeneous coordinates. -/
theorem chartEquiv_symm_coordinateFraction :
    (projectiveLine.chartEquiv k (i + 1)).symm (coordinateFraction 1 k (i + 1) i) = X 0 := by
  rw [RingEquiv.symm_apply_eq]
  refine Eq.trans ?_ (eval₂Hom_X' _ _ _).symm
  rw [add_assoc, show (1 + 1 : Fin 2) = 0 from rfl, add_zero]

/-- A point of a chart lies in the other chart where the coordinate is not zero. -/
theorem chart_mem_opensRange_chart_iff (z : Spec (.of (MvPolynomial (Fin 1) k))) :
    projectiveLine.chart k (i + 1) z ∈ (projectiveLine.chart k i).opensRange ↔
      X 0 ∉ z.asIdeal := by
  have h := Proj.awayι_preimage_basicOpen (grading 1 k) (coordinate_mem 1 k (i + 1)) one_pos
    (coordinate_mem 1 k i) one_pos
  rw [opensRange_chart, ← chartEquiv_symm_coordinateFraction k i]
  exact (SetLike.ext_iff.1 h (Spec.map
    (projectiveLine.chartEquiv k (i + 1)).symm.toCommRingCatIso.hom z))

/-- A point outside a chart lies in the other. -/
theorem exists_chart_eq {x : (projectiveLine k).left}
    (hx : x ∉ (projectiveLine.chart k i).opensRange) :
    ∃ z, projectiveLine.chart k (i + 1) z = x := by
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((projectiveLine.iSup_opensRange_chart k).ge (TopologicalSpace.Opens.mem_top x))
  obtain rfl : j = i + 1 := by
    have : j ≠ i := fun h => hx (h ▸ hj)
    omega
  exact hj

end Charts

attribute [local instance] sectionsAlgebra

variable (k : Type u) [Field k] (i : Fin 2)

/-- A chart of the projective line is a cell of codimension zero. -/
theorem isCellChart_chart :
    IsCellChart (projectiveLine k) (projectiveLine.chart k i).opensRange 0 :=
  ⟨_, isAffineOpen_opensRange _, 1, .ofMvPolynomial
    (chartSectionsAlgEquiv (projectiveLine.chart k i) (projectiveLine.chart_hom k i)),
    CoordinateSystem.bijective_aeval_ofMvPolynomial _, ⟨Fin.elim0, fun a => a.elim0⟩, by simp⟩

/-- The point outside a chart of the projective line is a cell of codimension one. -/
theorem isCellChart_compl_chart :
    IsCellChart (projectiveLine k) ((projectiveLine.chart k i).opensRange : Set _)ᶜ 1 := by
  refine ⟨_, isAffineOpen_opensRange _, 1, .ofMvPolynomial (chartSectionsAlgEquiv
    (projectiveLine.chart k (i + 1)) (projectiveLine.chart_hom k (i + 1))),
    CoordinateSystem.bijective_aeval_ofMvPolynomial _, .refl _, Set.ext fun x => ?_⟩
  have key : ∀ z, projectiveLine.chart k (i + 1) z ∈ (projectiveLine.chart k i).opensRange ↔
      projectiveLine.chart k (i + 1) z ∈ (projectiveLine k).left.basicOpen
        ((CoordinateSystem.ofMvPolynomial (chartSectionsAlgEquiv (projectiveLine.chart k (i + 1))
          (projectiveLine.chart_hom k (i + 1)))).coord 0) := fun z => by
    rw [CoordinateSystem.ofMvPolynomial_coord, chartSectionsAlgEquiv_apply,
      mem_basicOpen_chartSections_iff, chart_mem_opensRange_chart_iff]
  simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_sdiff, Set.mem_iUnion, not_exists,
    Fin.forall_fin_one]
  refine ⟨fun hx => ?_, fun ⟨hx, h⟩ => ?_⟩
  · obtain ⟨z, rfl⟩ := exists_chart_eq k i hx
    exact ⟨⟨z, rfl⟩, (key z).not.1 hx⟩
  · obtain ⟨z, rfl⟩ := hx
    exact (key z).not.2 h

variable [CharZero k] [IsAlgClosed k] (j : ℤ)

/-- **The compactly supported cohomology of the affine line** in the structure module is a line in
degree one and zero in all others. -/
theorem finrank_compactDeRham_affineLine :
    FiniteDimensional k ((compactDeRham (projectiveLine k)
      (projectiveLine.chart k i).opensRange.isOpen.isLocallyClosed j).obj
        (structureModule (projectiveLine k))) ∧
    Module.finrank k ((compactDeRham (projectiveLine k)
      (projectiveLine.chart k i).opensRange.isOpen.isLocallyClosed j).obj
        (structureModule (projectiveLine k))) = if j = 1 then 1 else 0 := by
  simpa using (isCellChart_chart k i).finrank_compactDeRham
    (projectiveLine.chart k i).opensRange.isOpen.isLocallyClosed (n := 1)
    (by simp [dimensionLocus_eq_top_of_smoothOfRelativeDimension]) j

/-- **The compactly supported cohomology of a point of the projective line** in the structure
module is a line in degree minus one and zero in all others. -/
theorem finrank_compactDeRham_point :
    FiniteDimensional k ((compactDeRham (projectiveLine k)
      (projectiveLine.chart k i).opensRange.isOpen.isClosed_compl.isLocallyClosed j).obj
        (structureModule (projectiveLine k))) ∧
    Module.finrank k ((compactDeRham (projectiveLine k)
      (projectiveLine.chart k i).opensRange.isOpen.isClosed_compl.isLocallyClosed j).obj
        (structureModule (projectiveLine k))) = if j = -1 then 1 else 0 := by
  simpa using (isCellChart_compl_chart k i).finrank_compactDeRham
    (projectiveLine.chart k i).opensRange.isOpen.isClosed_compl.isLocallyClosed (n := 1)
    (by simp [dimensionLocus_eq_top_of_smoothOfRelativeDimension]) j

/-- **The cohomology of the projective line** in the structure module is a line in the degrees one
and minus one and zero in all others. -/
theorem finrank_compactDeRham_univ :
    FiniteDimensional k ((compactDeRham (projectiveLine k)
      (isClosed_univ (X := (projectiveLine k).left)).isLocallyClosed j).obj
        (structureModule (projectiveLine k))) ∧
    Module.finrank k ((compactDeRham (projectiveLine k)
      (isClosed_univ (X := (projectiveLine k).left)).isLocallyClosed j).obj
        (structureModule (projectiveLine k))) = if j = 1 ∨ j = -1 then 1 else 0 := by
  classical
  have hU := (projectiveLine.chart k 0).opensRange.isOpen
  have key : ∀ {Z : Set (projectiveLine k).left} (hZ : IsLocallyClosed Z),
      Z = (openStrata hU).closedUnion ⊤ →
      FiniteDimensional k ((compactDeRham (projectiveLine k) hZ j).obj
        (structureModule (projectiveLine k))) ∧
      Module.finrank k ((compactDeRham (projectiveLine k) hZ j).obj
        (structureModule (projectiveLine k))) = Nat.card {a : Fin 2 //
          a ∈ (⊤ : LowerSet (Fin 2)) ∧ j = (1 : ℕ) - 2 * (![1, 0] : Fin 2 → ℕ) a} := by
    rintro _ hZ rfl
    exact finrank_compactDeRham_cells (openStrata hU) (m := ![1, 0])
      (Fin.forall_fin_two.2 ⟨isCellChart_compl_chart k 0, isCellChart_chart k 0⟩) ⊤
      (by simp [dimensionLocus_eq_top_of_smoothOfRelativeDimension]) j
  refine (key _ (closedUnion_openStrata_top hU).symm).imp_right fun h => h.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  simp only [LowerSet.mem_top, true_and, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  split_ifs <;> omega

end SatakeTheory.ProjectiveLine

end
