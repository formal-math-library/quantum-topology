/-
Decorated examples: the marked sphere and the book in space.
-/
import Canon.AlgebraicTopology.TQFT.Defect.GrayCategory
import Canon.Lemmas.TQFT.Defect.BookSpace
import Canon.Lemmas.TQFT.Defect.DefectSphereStrata

/-!
# Strata and defect data of the examples

The strata of the cylinder over the sphere with two points and two edges and of the book in
space as elements of their sets of strata, with defect data that decorate them.
-/

noncomputable section

namespace OrientedStratified.Sanity

open Set Filter Topology TopologicalSpace SignedModel
open scoped OnePoint

open Stratification DefectSphere

/-- The hemispheres are different bulk strata. -/
theorem bulk_true_ne_false : bulk true ≠ bulk false := fun h => by
  have h1 : (((Complex.I : ℂ) : OnePoint ℂ), (0 : unitInterval)) ∈ bulk true :=
    ⟨⟨Complex.I, by simp, rfl⟩, trivial⟩
  rw [h] at h1
  obtain ⟨⟨z, hz, hzI⟩, -⟩ := h1
  obtain rfl := OnePoint.coe_injective hzI
  simp at hz
  linarith

/-- The two walls are different surface strata. -/
theorem wall_true_ne_false : wall true ≠ wall false := fun h => by
  have h1 : (((1 : ℂ) : OnePoint ℂ), (0 : unitInterval)) ∈ wall true :=
    ⟨⟨1, by simp, rfl⟩, trivial⟩
  rw [h] at h1
  obtain ⟨⟨z, hz, hz1⟩, -⟩ := h1
  obtain rfl := OnePoint.coe_injective hz1
  simp at hz
  linarith

/-- The surface with two points and two edges. -/
def marked : Closed.{0} 2 := sphere 1 (-1) 1 1

/-- The wall over an edge as an element of the set of surface strata. -/
def wallStratum (k : Bool) : (Bord.cylinder marked).strat.strataOfDim 2 :=
  ⟨wall k, by
    show _ ∈ (Bord.cylinder (sphere 1 (-1) 1 1)).strat.strataOfDim 2
    rw [strataOfDim_cylinder_two]
    cases k
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

/-- The bulk stratum over a hemisphere as an element of the set of bulk strata. -/
def bulkStratum (k : Bool) : (Bord.cylinder marked).strat.strataOfDim 3 :=
  ⟨bulk k, by
    show _ ∈ (Bord.cylinder (sphere 1 (-1) 1 1)).strat.strataOfDim 3
    rw [strataOfDim_cylinder_three]
    cases k
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

/-- The line over a point as an element of the set of line strata. -/
def lineStratum (k : Bool) : (Bord.cylinder marked).strat.strataOfDim 1 :=
  ⟨line k, by
    show _ ∈ (Bord.cylinder (sphere 1 (-1) 1 1)).strat.strataOfDim 1
    rw [strataOfDim_cylinder_one]
    cases k
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

theorem isAdmissible_marked : (Bord.cylinder marked).strat.IsAdmissible :=
  DefectSphere.isAdmissible_cylinder 1 (-1) 1 1

theorem surface_cases (T : (Bord.cylinder marked).strat.strataOfDim 2) :
    ∃ k, T = wallStratum k := by
  have h : T.1 ∈ (Bord.cylinder (sphere 1 (-1) 1 1)).strat.strataOfDim 2 := T.2
  rw [strataOfDim_cylinder_two] at h
  exact h.elim (fun h => ⟨true, Subtype.ext h⟩) fun h => ⟨false, Subtype.ext h⟩

theorem line_cases (s : (Bord.cylinder marked).strat.strataOfDim 1) :
    ∃ k, s = lineStratum k := by
  have h : s.1 ∈ (Bord.cylinder (sphere 1 (-1) 1 1)).strat.strataOfDim 1 := s.2
  rw [strataOfDim_cylinder_one] at h
  exact h.elim (fun h => ⟨true, Subtype.ext h⟩) fun h => ⟨false, Subtype.ext h⟩

/-- Two bulk labels, two surface labels from `true` to `false`, and lines between one surface of
each label, each line label in two copies. -/
def twoPhases : DefectData₃.{0} where
  D3 := Bool
  D2 := Bool
  D1 := Bool × Bool
  source _ := true
  target _ := false
  fold _ := .inr (Cycle.ofList [(true, -1), (false, 1)])
  fold_chain x c hc := by
    obtain rfl := Sum.inr_injective hc
    refine ⟨fun h => by simpa using congrArg Cycle.length h, ?_⟩
    rw [Cycle.chain_coe_cons]
    simp [DefectData₃.signedEnd]

/-- Page `α` of the book in space as a surface stratum. -/
def bookPage {p : ℕ} (ε : Fin p → ℤˣ) (η : ℤˣ) (α : Fin p) :
    (BookSpace.strat ε η).toHalf.strataOfDim 2 :=
  ⟨BookSpace.page α, BookSpace.page_eq_component ε η α⟩

/-- The spine of the book in space as a line stratum. -/
def bookSpine {p : ℕ} (ε : Fin p → ℤˣ) (η : ℤˣ) :
    (BookSpace.strat ε η).toHalf.strataOfDim 1 :=
  ⟨BookSpace.axis, 0, BookSpace.mem_stratum_one.2 ⟨rfl, rfl⟩, by
    refine Subset.antisymm ((Convex.isPreconnected ?_).subset_connectedComponentIn ⟨rfl, rfl⟩
      fun z hz => BookSpace.mem_stratum_one.2 hz) fun z hz =>
      BookSpace.mem_stratum_one.1 (connectedComponentIn_subset _ _ hz)
    rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b _ _ _
    exact ⟨by simp [hx0, hy0], by simp [hx1, hy1]⟩⟩

theorem bookPage_injective {p : ℕ} (ε : Fin p → ℤˣ) (η : ℤˣ) :
    Function.Injective (bookPage ε η) := fun α β h =>
  BookSpace.page_injective (BookSpace.point_mem_page α one_pos 0)
    ((congrArg Subtype.val h : BookSpace.page α = BookSpace.page β).subset
      (BookSpace.point_mem_page α one_pos 0))

/-- The sphere with two points and two edges of signs such that a loop around either point
meets both walls with sign `-`. -/
def twisted : Closed.{0} 2 := sphere 1 (-1) 1 (-1)

/-- One bulk label, two surface labels and one line label between them. -/
def oneBulk : DefectData₃.{0} where
  D3 := Unit
  D2 := Bool
  D1 := Unit
  source _ := ()
  target _ := ()
  fold _ := .inr (Cycle.ofList [(true, -1), (false, -1)])
  fold_chain x c hc := by
    obtain rfl := Sum.inr_injective hc
    exact ⟨fun h => by simpa using congrArg Cycle.length h,
      Cycle.chain_of_pairwise fun _ _ _ _ => Subsingleton.elim (α := Unit) _ _⟩

/-- Three pages of sign `+`. -/
def threePositive : Fin 3 → ℤˣ := fun _ => 1

/-- The word of those pages against the loop around an upward spine. -/
def threePagesReversed :
    Cycle ((BookSpace.strat threePositive 1).toHalf.strataOfDim 2 × ℤˣ) :=
  Cycle.ofList [(bookPage threePositive 1 2, -1), (bookPage threePositive 1 1, -1),
    (bookPage threePositive 1 0, -1)]

end OrientedStratified.Sanity

end
