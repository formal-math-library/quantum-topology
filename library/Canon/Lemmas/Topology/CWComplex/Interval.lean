/-
A CW structure on the interval `[-1, 1]` of the real line.
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The interval `[-1, 1]` as a CW complex

The interval `[-1, 1]` of the real line is a CW complex with two cells of dimension `0`, the
endpoints, and one cell of dimension `1`, the open interval `(-1, 1)`, whose characteristic map is
the coordinate `y ↦ y 0` on the unit ball of `Fin 1 → ℝ`.

* `Topology.CWComplex.iccNegOneOne`: the CW structure, a definition to be made a local instance.
* `Topology.CWComplex.openCell_Icc_zero`: its cells of dimension `0` are the endpoints.
* `Topology.CWComplex.openCell_Icc_one`: its cell of dimension `1` is the open interval.
* `Topology.CWComplex.closedCell_Icc_one`: the closed cell of dimension `1` is the whole interval.
* `Topology.CWComplex.not_isClosed_Ioo_neg_one_one`: the open interval is not closed.
* `Topology.CWComplex.exists_iUnion_openCell_Icc_eq_Ioo`: the open interval is a union of cells.
-/

namespace Topology.CWComplex

open Set Metric RelCWComplex

/-- The norm of a point of `Fin 1 → ℝ` is the absolute value of its coordinate. -/
theorem norm_fin_one (y : Fin 1 → ℝ) : ‖y‖ = |y 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) ?_
  · rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm y 0

/-- The cells of the interval: two of dimension `0`, one of dimension `1`. -/
def IntervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The endpoints of the interval: `true` is `1` and `false` is `-1`. -/
def intervalVertex (b : Bool) : ℝ := if b then 1 else -1

/-- The characteristic map of the cell of dimension `1`: the coordinate `y ↦ y 0`, a bijection
from the open unit ball of `Fin 1 → ℝ` to the open interval `(-1, 1)`. -/
def intervalEdge : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun y := y 0
  invFun x := fun _ => x
  source := ball 0 1
  target := Ioo (-1) 1
  map_source' y hy := by
    rw [mem_ball_zero_iff, norm_fin_one] at hy
    exact abs_lt.1 hy
  map_target' x hx := by
    rw [mem_ball_zero_iff, norm_fin_one]
    exact abs_lt.2 hx
  left_inv' y _ := funext fun i => by rw [Fin.fin_one_eq_zero i]
  right_inv' _ _ := rfl

/-- The characteristic maps of the interval. -/
def intervalMap : (n : ℕ) → IntervalCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, b => PartialEquiv.single ![] (intervalVertex b)
  | 1, _ => intervalEdge
  | _ + 2, i => PEmpty.elim i

/-- The image of the closed unit ball under the coordinate is the closed interval. -/
theorem image_closedBall_intervalEdge :
    intervalEdge '' closedBall (0 : Fin 1 → ℝ) 1 = Icc (-1) 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, norm_fin_one] at hy
    exact abs_le.1 hy
  · intro hx
    refine ⟨fun _ => x, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_fin_one]
    exact abs_le.2 hx

/-- The CW structure on the interval `[-1, 1]`: the endpoints and the open interval. -/
@[instance_reducible]
noncomputable def iccNegOneOne : CWComplex (Icc (-1 : ℝ) 1) :=
  CWComplex.mkFinite (Icc (-1 : ℝ) 1) IntervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n => match n with
      | 0 => (inferInstance : _root_.Finite Bool)
      | 1 => (inferInstance : _root_.Finite Unit)
      | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1}))
    (source_eq := fun n i => match n, i with
      | 0, _ => by simp [intervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_apply 0).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ => continuous_id).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      have hv : ∀ b, |intervalVertex b| = 1 := fun b => by cases b <;> simp [intervalVertex]
      have hvne : ∀ b c, intervalVertex b = intervalVertex c → b = c := fun b c h => by
        cases b <;> cases c <;> simp [intervalVertex] at h ⊢ <;> linarith
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun, Set.disjoint_left]
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rintro _ ⟨a, -, rfl⟩ ⟨b, -, hba⟩
        have h : intervalVertex j = intervalVertex i := hba
        exact hne (by rw [hvne j i h])
      · rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h1 : intervalEdge b ∈ Ioo (-1 : ℝ) 1 := intervalEdge.map_source hb
        have h2 : intervalEdge b = intervalVertex i := hba
        rw [h2] at h1
        exact absurd (abs_lt.2 h1) (hv i).not_lt
      · exact PEmpty.elim j
      · rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h1 : intervalEdge b ∈ Ioo (-1 : ℝ) 1 := intervalEdge.map_source hb
        have h2 : intervalVertex j = intervalEdge b := hab
        rw [← h2] at h1
        exact absurd (abs_lt.2 h1) (hv j).not_lt
      · exact absurd rfl hne
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i => match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro y hy
        rw [mem_sphere_zero_iff_norm, norm_fin_one] at hy
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show IntervalCell 0 from decide (0 < y 0)), ![], by simp, ?_⟩
        show intervalVertex (decide (0 < y 0)) = y 0
        rcases (abs_eq (zero_le_one' ℝ)).1 hy with h | h <;> simp [intervalVertex, h]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      apply Subset.antisymm
      · refine iUnion_subset fun n => iUnion_subset fun i => ?_
        match n, i with
        | 0, b =>
          rintro _ ⟨y, -, rfl⟩
          show intervalVertex b ∈ Icc (-1 : ℝ) 1
          cases b <;> simp [intervalVertex]
        | 1, _ => exact image_closedBall_intervalEdge.subset
        | _ + 2, i => exact PEmpty.elim i
      · intro x hx
        simp only [mem_iUnion]
        exact ⟨1, (show IntervalCell 1 from ()), image_closedBall_intervalEdge.superset hx⟩)

attribute [local instance] iccNegOneOne

/-- The cells of dimension `0` of the interval are its endpoints. -/
theorem openCell_Icc_zero (b : cell (Icc (-1 : ℝ) 1) 0) :
    openCell (C := Icc (-1 : ℝ) 1) 0 b = {intervalVertex b} := by
  rw [openCell_zero_eq_singleton]
  rfl

/-- The interval has no cells of dimension `2` or more. -/
theorem isEmpty_cell_Icc (n : ℕ) : IsEmpty (cell (Icc (-1 : ℝ) 1) (n + 2)) :=
  (inferInstance : IsEmpty PEmpty.{1})

/-- The cell of dimension `1` of the interval is the open interval `(-1, 1)`. -/
theorem openCell_Icc_one (i : cell (Icc (-1 : ℝ) 1) 1) :
    openCell (C := Icc (-1 : ℝ) 1) 1 i = Ioo (-1) 1 := by
  show intervalEdge '' ball (0 : Fin 1 → ℝ) 1 = Ioo (-1) 1
  exact intervalEdge.image_source_eq_target

/-- The closed cell of dimension `1` of the interval is the whole interval. -/
theorem closedCell_Icc_one (i : cell (Icc (-1 : ℝ) 1) 1) :
    closedCell (C := Icc (-1 : ℝ) 1) 1 i = Icc (-1) 1 :=
  image_closedBall_intervalEdge

/-- The open interval `(-1, 1)` is not closed in the real line. -/
theorem not_isClosed_Ioo_neg_one_one : ¬ IsClosed (Ioo (-1 : ℝ) 1) := by
  intro h
  have h1 : (1 : ℝ) ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  rw [h.closure_eq] at h1
  exact lt_irrefl 1 h1.2

/-- The open interval `(-1, 1)` is a union of cells of the interval: it is the cell of dimension
`1`. -/
theorem exists_iUnion_openCell_Icc_eq_Ioo :
    ∃ I : ∀ n, Set (cell (Icc (-1 : ℝ) 1) n),
      Ioo (-1 : ℝ) 1 = ⋃ (n : ℕ) (i : I n), openCell (C := Icc (-1 : ℝ) 1) n i := by
  refine ⟨fun n => Set.ofPred fun _ => n = 1, ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    exact ⟨1, ⟨(show IntervalCell 1 from ()), rfl⟩, (openCell_Icc_one _).symm ▸ hx⟩
  · rintro ⟨n, ⟨i, hn⟩, hx⟩
    have hn' : n = 1 := hn
    subst hn'
    exact openCell_Icc_one i ▸ hx

end Topology.CWComplex
