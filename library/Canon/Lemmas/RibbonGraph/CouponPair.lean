/-
An explicit ribbon diagram without ribbons: two coupons in two parallel planes.
-/
import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# Two coupons without ribbons

The diagram `RibbonGraphB.Diagram.couponPair` has two flat coupons and no ribbon: the same square
in two parallel planes.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The ribbon graph with two coupons and no ribbon. -/
abbrev couponPairGraph : RibbonGraphB where
  ribbons := 0
  coupons := 2
  dir := fun r => r.elim0
  annular := fun r => r.elim0
  legs := fun _ _ => []
  legs_nodup := fun _ _ => List.nodup_nil
  legs_disjoint := fun _ _ _ _ _ => List.disjoint_nil_left _
  annular_not_leg := fun r => r.elim0

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The square of side `1 / 5` in the plane of first coordinate `x`, between the second
coordinates `2 / 5` and `3 / 5` and between the heights `2 / 5` and `3 / 5`. -/
def smallPlaque (x : ℝ) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  flatPlaque (x, 2 / 5, 2 / 5) (1 / 5) (1 / 5)

theorem smallPlaque_apply (x : ℝ) (q : ℝ × ℝ) :
    smallPlaque x q = (x, 2 / 5 + 1 / 5 * q.1, 2 / 5 + 1 / 5 * q.2) :=
  rfl

/-- Two coupons without ribbons, coloured by endomorphisms `f₀` and `f₁` of the unit object,
between two boundaries without points: the squares `smallPlaque x₀` and `smallPlaque x₁` in two
different planes. -/
def couponPair {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (x₀ x₁ : ℝ)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1) (hne : x₀ ≠ x₁)
    (f₀ f₁ : 𝟙_ C ⟶ 𝟙_ C) : Diagram A B where
  graph := couponPairGraph
  colouring := ⟨fun r => r.elim0, fun c => if c = 0 then f₀ else f₁⟩
  strand := fun r => r.elim0
  framing := fun r => r.elim0
  plaque := fun c => smallPlaque (if c = 0 then x₀ else x₁)
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := by
    intro _ q _
    rw [smallPlaque, fderiv_flatPlaque]
    norm_num
  strand_contDiff := fun r => r.elim0
  framing_contDiff := fun r => r.elim0
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := fun r => r.elim0
  plaque_immersion := fun _ q _ => fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic := fun r => r.elim0
  strand_injective := fun r => r.elim0
  plaque_injective := by
    intro c c' q q' _ _ h
    have h1 : (if c = 0 then x₀ else x₁) = if c' = 0 then x₀ else x₁ := congrArg Prod.fst h
    have hc : c = c' := by
      fin_cases c <;> fin_cases c'
      · rfl
      · exact absurd (by simpa using h1) hne
      · exact absurd (by simpa using h1.symm) hne
      · rfl
    subst hc
    exact ⟨rfl, flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  strand_plaque := fun r => r.elim0
  legs_attached := fun _ _ =>
    ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, by simp⟩
  strand_mem_openCube := fun r => r.elim0
  plaque_mem_openCube := by
    intro c q hq
    refine flatPlaque_mem_openCube ?_ ?_ hq
    · fin_cases c <;>
        simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] <;>
        norm_num <;> first | exact hx₀ | exact hx₁
    · fin_cases c <;>
        simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] <;>
        norm_num <;> first | exact hx₀ | exact hx₁
  free_end := fun b => b.1.elim0

/-- The figure of the pair of coupons: no point of a ribbon, and the two coloured squares. -/
theorem couponPair_figure {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (x₀ x₁ : ℝ)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1) (hne : x₀ ≠ x₁)
    (f₀ f₁ : 𝟙_ C ⟶ 𝟙_ C) :
    (couponPair hA hB x₀ x₁ hx₀ hx₁ hne f₀ f₁ : Diagram A B).figure =
      (∅, {(unitSquare.domRestrict (smallPlaque x₀), Arrow.mk f₀),
        (unitSquare.domRestrict (smallPlaque x₁), Arrow.mk f₁)}) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, strandFigure, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨r, -⟩
    exact r.elim0
  · show range (fun c : Fin 2 => (unitSquare.domRestrict (smallPlaque (if c = 0 then x₀ else x₁)),
      Arrow.mk (if c = 0 then f₀ else f₁))) = _
    ext w
    simp only [mem_range, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff]
    simp [eq_comm]

end Diagram

end RibbonGraphB

end
