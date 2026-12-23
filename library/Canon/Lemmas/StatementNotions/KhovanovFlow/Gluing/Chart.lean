/-
The interiors of the cells of a framed flow category are open cubes.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.ConeInterior
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Realization

/-!
# The interiors of the cells of a framed flow category

The cell of an object of a framed flow category is a cube, so its interior is an open cube.

## Main definitions

* `StatementNotions.KhovanovFlow.boxChart T m`: the map of the open cube to the cell.

## Main results

* `StatementNotions.KhovanovFlow.isOpenEmbedding_boxChart`,
  `StatementNotions.KhovanovFlow.range_boxChart`: it is an open embedding onto the interior.
-/

universe v u

open CategoryTheory Set Topology

namespace StatementNotions.KhovanovFlow

variable {N : ℕ} {d : Fin N → ℕ}

/-- The open unit cube. -/
def openCube (A : Type*) : Set (A → ℝ) :=
  {v | ∀ i, 0 < v i ∧ v i < 1}

/-- The open unit cube is open. -/
theorem isOpen_openCube (A : Type*) [Finite A] : IsOpen (openCube A) := by
  have h : openCube A = ⋂ i, {v | 0 < v i ∧ v i < 1} := by
    ext v
    simp [openCube]
  rw [h]
  exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

/-- The open unit cube is convex. -/
theorem convex_openCube (A : Type*) : Convex ℝ (openCube A) :=
  fun _ hv _ hw _ _ ha hb hab i => convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1 (hv i) (hw i) ha hb hab

/-- The coordinates in the unit cube of a point of a cell of level `m`. -/
noncomputable def unitCoordinates (R ε : ℝ) (m : ℕ) (a : FlowSpace d) : BoxCoordinate d m → ℝ :=
  Sum.elim (fun i => a (.inl i.1) / R)
    fun k => (a (.inr k) / (if (k.1 : ℕ) < m then R else ε) + 1) / 2

/-- The coordinates are continuous. -/
theorem continuous_unitCoordinates (R ε : ℝ) (m : ℕ) :
    Continuous (unitCoordinates (d := d) R ε m) := by
  refine continuous_pi fun κ => ?_
  rcases κ with i | k
  · exact (PiLp.continuous_apply 2 (fun _ => ℝ) _).div_const R
  · exact (((PiLp.continuous_apply 2 (fun _ => ℝ) _).div_const _).add_const 1).div_const 2

/-- The coordinates are the inverse of the parametrisation of the cell. -/
theorem unitCoordinates_boxPoint {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (m : ℕ)
    (s : BoxCoordinate d m → unitInterval) :
    unitCoordinates R ε m (boxPoint R ε m s) = fun κ => (s κ : ℝ) := by
  funext κ
  rcases κ with ⟨i, hi⟩ | k
  · change boxPoint R ε m s (.inl i) / R = _
    rw [boxPoint_inl, dif_pos hi, mul_div_cancel_left₀ _ hR.ne']
  · change (boxPoint R ε m s (.inr k) / _ + 1) / 2 = _
    rw [boxPoint_inr, mul_div_cancel_left₀ _ (size_pos hR hε m k.1).ne']
    ring

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ}
  {J : FlowFraming C g d} (T : J.Thickening)

/-- The map of the open unit cube to a cell. -/
noncomputable def boxChart (m : ℕ) (v : openCube (BoxCoordinate d m)) : T.cell m :=
  cellHomeomorph T m fun κ => ⟨v.1 κ, (v.2 κ).1.le, (v.2 κ).2.le⟩

/-- The coordinates of the points of a cell determine them. -/
theorem injective_unitCoordinates (m : ℕ) :
    Function.Injective fun a : T.cell m => unitCoordinates T.bound T.radius m a.1 := by
  intro a a' h
  obtain ⟨s, rfl⟩ := (cellHomeomorph T m).surjective a
  obtain ⟨s', rfl⟩ := (cellHomeomorph T m).surjective a'
  refine congrArg _ (funext fun κ => Subtype.ext ?_)
  have h1 := fun s => unitCoordinates_boxPoint (d := d) T.bound_pos T.radius_pos m s
  exact congrFun ((h1 s).symm.trans (h.trans (h1 s'))) κ

theorem unitCoordinates_boxChart (m : ℕ) (v : openCube (BoxCoordinate d m)) :
    unitCoordinates T.bound T.radius m (boxChart T m v).1 = v :=
  unitCoordinates_boxPoint T.bound_pos T.radius_pos m fun κ => ⟨v.1 κ, (v.2 κ).1.le, (v.2 κ).2.le⟩

private theorem isOpenEmbedding_and_range_boxChart (m : ℕ) :
    IsOpenEmbedding (boxChart T m) ∧ range (boxChart T m) =
      (fun a : T.cell m => unitCoordinates T.bound T.radius m a.1) ⁻¹' openCube _ := by
  refine isOpenEmbedding_of_inverse (isOpen_openCube _)
    ((continuous_unitCoordinates _ _ m).comp continuous_subtype_val) (injective_unitCoordinates T m)
    ((cellHomeomorph T m).continuous.comp ?_) (unitCoordinates_boxChart T m)
  exact continuous_pi fun κ => ((continuous_apply κ).comp continuous_subtype_val).subtype_mk _

/-- The map of the open cube is an open embedding. -/
theorem isOpenEmbedding_boxChart (m : ℕ) : IsOpenEmbedding (boxChart T m) :=
  (isOpenEmbedding_and_range_boxChart T m).1

/-- A point lies in the interior of a cell if its coordinates lie in the open cube. -/
theorem unitCoordinates_mem_openCube_iff (m : ℕ) (a : T.cell m) :
    unitCoordinates T.bound T.radius m a.1 ∈ openCube _ ↔ a.1 ∈ T.interior m := by
  obtain ⟨s, rfl⟩ := (cellHomeomorph T m).surjective a
  change unitCoordinates T.bound T.radius m (boxPoint T.bound T.radius m s) ∈ openCube _ ↔
    boxPoint T.bound T.radius m s ∈ _
  rw [unitCoordinates_boxPoint T.bound_pos T.radius_pos, boxPoint_mem_interior_iff T.bound_pos
    T.radius_pos]
  refine forall_congr' fun κ => ?_
  rw [unitInterval.coe_pos, unitInterval.coe_lt_one, unitInterval.pos_iff_ne_zero,
    unitInterval.lt_one_iff_ne_one]

/-- The image of the open cube is the interior of the cell. -/
theorem range_boxChart (x : C) : range (boxChart T (g x)) = (cellBoundary T x)ᶜ := by
  rw [(isOpenEmbedding_and_range_boxChart T (g x)).2]
  ext a
  exact (unitCoordinates_mem_openCube_iff T (g x) a).trans not_not.symm

end StatementNotions.KhovanovFlow
