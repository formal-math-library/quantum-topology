/-
Regular cells and the barycentric coordinates of their flags.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Regular cells

A family of regular cells of a space is a finite family of injective images of closed cubes such
that the open cells partition the space and the image of the boundary of a cell is a union of
open cells of smaller dimension.  Every point has coordinates in the flags of cells: the centre of
a cell is a vertex, and a cell is the cone from its centre on its boundary.

* `Topology.RegularCells`: the cells; `Topology.RegularCells.Below`: the order of the cells.
* `Topology.RegularCells.bary`: the coordinates in the flags, with
  `Topology.RegularCells.continuous_bary`, `Topology.RegularCells.injective_bary` and
  `Topology.RegularCells.exists_bary_eq`.
* `Topology.RegularCells.boundary`: the cells of the boundary sphere of a cell.
-/

open Metric Set

noncomputable section

namespace Topology

/-- Regular cells of a space: injective images of closed cubes whose open parts partition the
space, the boundary of each cell consisting of open cells of smaller dimension. -/
structure RegularCells (X : Type*) [TopologicalSpace X] (C : Type*) where
  /-- The dimension of a cell. -/
  dim : C → ℕ
  /-- The characteristic map of a cell. -/
  cell : ∀ c, (Fin (dim c) → ℝ) → X
  continuousOn_cell : ∀ c, ContinuousOn (cell c) (closedBall 0 1)
  injOn_cell : ∀ c, InjOn (cell c) (closedBall 0 1)
  existsUnique_open : ∀ x, ∃! c, x ∈ cell c '' ball 0 1
  exists_of_mem_sphere : ∀ c, ∀ v ∈ sphere (0 : Fin (dim c) → ℝ) 1,
    ∃ f, dim f < dim c ∧ cell c v ∈ cell f '' ball 0 1 ∧
      cell f '' ball 0 1 ⊆ cell c '' sphere 0 1

namespace RegularCells

variable {X : Type*} [TopologicalSpace X] {C : Type*} (R : RegularCells X C)

/-- The cell `f` lies in the boundary of the cell `c`. -/
def Below (f c : C) : Prop := R.cell f '' ball 0 1 ⊆ R.cell c '' sphere 0 1

/-- The cell whose open part contains a point. -/
def carrier (x : X) : C := (R.existsUnique_open x).exists.choose

/-- A point is in the open part of its carrier. -/
theorem mem_carrier (x : X) : x ∈ R.cell (R.carrier x) '' ball 0 1 :=
  (R.existsUnique_open x).exists.choose_spec

/-- The carrier is the only cell with the point in its open part. -/
theorem carrier_eq {x : X} {c : C} (h : x ∈ R.cell c '' ball 0 1) : R.carrier x = c :=
  (R.existsUnique_open x).unique (R.mem_carrier x) h

/-- The carrier of a point in the open part of a cell. -/
theorem carrier_cell {c : C} {v : Fin (R.dim c) → ℝ} (hv : v ∈ ball (0 : Fin (R.dim c) → ℝ) 1) :
    R.carrier (R.cell c v) = c :=
  R.carrier_eq ⟨v, hv, rfl⟩

/-- The coordinates of a point in its carrier. -/
def coord (x : X) : Fin (R.dim (R.carrier x)) → ℝ := (R.mem_carrier x).choose

/-- The coordinates are in the open cube. -/
theorem coord_mem (x : X) : R.coord x ∈ ball (0 : Fin (R.dim (R.carrier x)) → ℝ) 1 :=
  (R.mem_carrier x).choose_spec.1

/-- The coordinates give the point. -/
theorem cell_coord (x : X) : R.cell (R.carrier x) (R.coord x) = x :=
  (R.mem_carrier x).choose_spec.2

/-- A point on the boundary of a cell has a carrier of smaller dimension in this boundary. -/
theorem carrier_sphere {c : C} {v : Fin (R.dim c) → ℝ}
    (hv : v ∈ sphere (0 : Fin (R.dim c) → ℝ) 1) :
    R.dim (R.carrier (R.cell c v)) < R.dim c ∧ R.Below (R.carrier (R.cell c v)) c := by
  obtain ⟨f, hf, hfv, hfc⟩ := R.exists_of_mem_sphere c v hv
  rw [R.carrier_eq hfv]
  exact ⟨hf, hfc⟩

variable {R}

/-- A cell below another has smaller dimension. -/
theorem Below.dim_lt {f c : C} (h : R.Below f c) : R.dim f < R.dim c := by
  obtain ⟨v, hv, hvf⟩ := h ⟨0, mem_ball_self one_pos, rfl⟩
  have := (R.carrier_sphere hv).1
  rwa [hvf, R.carrier_cell (mem_ball_self one_pos)] at this

/-- No cell is below itself. -/
theorem Below.ne {f c : C} (h : R.Below f c) : f ≠ c := fun e => (e ▸ h.dim_lt).false

variable [T2Space X]

/-- A closed cell is closed. -/
theorem isClosed_image_closedBall (c : C) : IsClosed (R.cell c '' closedBall 0 1) :=
  ((isCompact_closedBall 0 1).image_of_continuousOn (R.continuousOn_cell c)).isClosed

/-- A closed cell below another lies in its boundary. -/
theorem Below.image_closedBall_subset {f c : C} (h : R.Below f c) :
    R.cell f '' closedBall 0 1 ⊆ R.cell c '' sphere 0 1 := by
  have hc : IsClosed (R.cell c '' sphere 0 1) :=
    ((isCompact_sphere 0 1).image_of_continuousOn
      ((R.continuousOn_cell c).mono sphere_subset_closedBall)).isClosed
  rw [← closure_ball (0 : Fin (R.dim f) → ℝ) one_ne_zero]
  refine subset_trans ?_ (hc.closure_subset_iff.2 h)
  exact (R.continuousOn_cell f).mono (closure_minimal ball_subset_closedBall isClosed_closedBall)
    |>.image_closure

/-- The order of the cells is transitive. -/
theorem Below.trans {e f c : C} (h : R.Below e f) (h' : R.Below f c) : R.Below e c :=
  subset_trans h ((image_mono sphere_subset_closedBall).trans h'.image_closedBall_subset)

variable (R)

/-- A set of cells is a flag when any two of its cells are comparable. -/
def IsFlag (s : Finset C) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R.Below a b ∨ R.Below b a

variable {R}

omit [T2Space X] in
/-- A flag has a top cell. -/
theorem IsFlag.exists_top {s : Finset C} (hs : R.IsFlag s) :
    ∃ m ∈ s, ∀ a ∈ s, a ≠ m → R.Below a m := by
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image R.dim hs.1
  refine ⟨m, hm, fun a ha hne => (hs.2 a ha m hm hne).resolve_right fun h => ?_⟩
  exact absurd h.dim_lt (not_lt.2 (hmax a ha))

omit [T2Space X] in
/-- A non-empty part of a flag is a flag. -/
theorem IsFlag.mono {s t : Finset C} (hs : R.IsFlag s) (hts : t ⊆ s) (ht : t.Nonempty) :
    R.IsFlag t :=
  ⟨ht, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩

variable (R) [DecidableEq C]

/-- The coordinates of a point in the flags, by recursion on the dimension. -/
def baryAux : ℕ → X → C → ℝ
  | 0, x => Pi.single (R.carrier x) 1
  | k + 1, x => Pi.single (R.carrier x) (1 - ‖R.coord x‖) +
      ‖R.coord x‖ • baryAux k (R.cell (R.carrier x) (‖R.coord x‖⁻¹ • R.coord x))

omit [T2Space X] in
/-- The recursion is stationary from the dimension of the carrier on. -/
theorem baryAux_eq : ∀ (k : ℕ) (x : X), R.dim (R.carrier x) ≤ k →
    R.baryAux (k + 1) x = R.baryAux k x
  | 0, x, h => by
    have : IsEmpty (Fin (R.dim (R.carrier x))) := by
      rw [Nat.le_zero.1 h]
      infer_instance
    have h0 : R.coord x = 0 := Subsingleton.elim _ _
    simp [baryAux, h0]
  | k + 1, x, h => by
    rw [baryAux, baryAux]
    congr 1
    by_cases h0 : ‖R.coord x‖ = 0
    · rw [h0, zero_smul, zero_smul]
    · congr 1
      refine baryAux_eq k _ ?_
      have hv : ‖R.coord x‖⁻¹ • R.coord x ∈ sphere (0 : Fin (R.dim (R.carrier x)) → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
      have := (R.carrier_sphere hv).1
      omega

/-- The coordinates of a point in the flags of cells. -/
def bary (x : X) : C → ℝ := R.baryAux (R.dim (R.carrier x)) x

omit [T2Space X] in
/-- The recursion computes the coordinates at every higher step. -/
theorem baryAux_of_le {k : ℕ} {x : X} (h : R.dim (R.carrier x) ≤ k) :
    R.baryAux k x = R.bary x := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [R.baryAux_eq k x hk, ih]

omit [T2Space X] in
/-- The coordinates in the open part of a cell. -/
theorem bary_cell {c : C} {v : Fin (R.dim c) → ℝ}
    (hv : v ∈ closedBall (0 : Fin (R.dim c) → ℝ) 1) :
    R.bary (R.cell c v) =
      Pi.single c (1 - ‖v‖) + ‖v‖ • R.bary (R.cell c (‖v‖⁻¹ • v)) := by
  rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
  · obtain ⟨x, hx⟩ : ∃ x, x = R.cell c v := ⟨_, rfl⟩
    have hc : R.carrier x = c := hx ▸ R.carrier_cell (mem_ball_zero_iff.2 hlt)
    rw [← hx]
    subst hc
    have hu : v = R.coord x :=
      R.injOn_cell _ hv (ball_subset_closedBall (R.coord_mem x))
          (hx.symm.trans (R.cell_coord x).symm)
    subst hu
    rw [← R.baryAux_of_le (Nat.le_succ (R.dim (R.carrier x))), baryAux]
    congr 1
    by_cases h0 : ‖R.coord x‖ = 0
    · rw [h0, zero_smul, zero_smul]
    · congr 1
      refine R.baryAux_of_le ?_
      have hv : ‖R.coord x‖⁻¹ • R.coord x ∈ sphere (0 : Fin (R.dim (R.carrier x)) → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
      exact (R.carrier_sphere hv).1.le
  · simp [heq]

omit [T2Space X] in
/-- The coordinates of the centre of a cell. -/
theorem bary_centre (c : C) : R.bary (R.cell c 0) = Pi.single c 1 := by
  rw [R.bary_cell (mem_closedBall_self zero_le_one)]
  simp

omit [T2Space X] in
/-- The coordinates of a point as a cone on the boundary of its carrier. -/
theorem bary_eq (x : X) : R.bary x = Pi.single (R.carrier x) (1 - ‖R.coord x‖) +
    ‖R.coord x‖ • R.bary (R.cell (R.carrier x) (‖R.coord x‖⁻¹ • R.coord x)) := by
  conv_lhs => rw [← R.cell_coord x, R.bary_cell (ball_subset_closedBall (R.coord_mem x))]

omit [T2Space X] [DecidableEq C] in
/-- The point of a cell on its boundary sphere in the direction of the coordinates. -/
theorem smul_coord_mem_sphere {x : X} (h0 : ‖R.coord x‖ ≠ 0) :
    ‖R.coord x‖⁻¹ • R.coord x ∈ sphere (0 : Fin (R.dim (R.carrier x)) → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]

omit [T2Space X] in
/-- The coordinates are non-negative and the carrier has positive weight. -/
theorem bary_nonneg_pos (x : X) : (∀ a, 0 ≤ R.bary x a) ∧ 0 < R.bary x (R.carrier x) := by
  induction h : R.dim (R.carrier x) using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    have hlt : ‖R.coord x‖ < 1 := mem_ball_zero_iff.1 (R.coord_mem x)
    rw [R.bary_eq x]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_pos]
    by_cases h0 : ‖R.coord x‖ = 0
    · simp only [h0, zero_mul, add_zero, sub_zero]
      exact ⟨fun a => by split_ifs <;> norm_num, one_pos⟩
    obtain ⟨hd, -⟩ := R.carrier_sphere (R.smul_coord_mem_sphere h0)
    have h1 := fun a => mul_nonneg (norm_nonneg (R.coord x))
        ((ih _ (lt_of_lt_of_eq hd h) _ rfl).1 a)
    refine ⟨fun a => ?_, ?_⟩
    · split_ifs <;> linarith [h1 a]
    · linarith [h1 (R.carrier x)]

/-- The cells of positive weight form a flag with the carrier as top. -/
theorem bary_flag (x : X) :
    (∀ a, R.bary x a ≠ 0 → a ≠ R.carrier x → R.Below a (R.carrier x)) ∧
      ∀ a b, R.bary x a ≠ 0 → R.bary x b ≠ 0 → a ≠ b → R.Below a b ∨ R.Below b a := by
  induction h : R.dim (R.carrier x) using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    set c := R.carrier x
    by_cases h0 : ‖R.coord x‖ = 0
    · have hz : ∀ a, R.bary x a ≠ 0 → a = c := by
        intro a ha
        by_contra hne
        rw [R.bary_eq x, h0] at ha
        exact ha (by simp [c, hne])
      exact ⟨fun a ha hne => absurd (hz a ha) hne,
        fun a b ha hb hne => absurd ((hz a ha).trans (hz b hb).symm) hne⟩
    obtain ⟨hd, hbelow⟩ := R.carrier_sphere (R.smul_coord_mem_sphere h0)
    obtain ⟨h1, h2⟩ := ih _ (lt_of_lt_of_eq hd h) _ rfl
    have hy : ∀ a, R.bary x a ≠ 0 → a ≠ c →
        R.bary (R.cell c (‖R.coord x‖⁻¹ • R.coord x)) a ≠ 0 := by
      intro a ha hne
      rw [R.bary_eq x, Pi.add_apply, Pi.single_eq_of_ne hne, zero_add, Pi.smul_apply,
        smul_eq_mul, mul_ne_zero_iff] at ha
      exact ha.2
    have hb : ∀ a, R.bary x a ≠ 0 → a ≠ c → R.Below a c := by
      intro a ha hne
      by_cases hc : a = R.carrier (R.cell c (‖R.coord x‖⁻¹ • R.coord x))
      · rw [hc]; exact hbelow
      · exact (h1 a (hy a ha hne) hc).trans hbelow
    refine ⟨hb, fun a b ha hb' hne => ?_⟩
    by_cases hac : a = c
    · subst hac
      exact Or.inr (hb b hb' hne.symm)
    by_cases hbc : b = c
    · rw [hbc]; exact Or.inl (hb a ha hac)
    exact h2 a b (hy a ha hac) (hy b hb' hbc) hne

variable [Fintype C]

omit [T2Space X] in
/-- The coordinates have sum `1`. -/
theorem sum_bary (x : X) : ∑ a, R.bary x a = 1 := by
  induction h : R.dim (R.carrier x) using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    rw [R.bary_eq x]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_pi_single', Finset.mem_univ, if_true, ← Finset.mul_sum]
    by_cases h0 : ‖R.coord x‖ = 0
    · simp [h0]
    rw [ih _ (h ▸ (R.carrier_sphere (R.smul_coord_mem_sphere h0)).1) _ rfl]
    ring

omit [T2Space X] in
/-- The coordinates are at most `1`. -/
theorem bary_le_one (x : X) (a : C) : R.bary x a ≤ 1 :=
  (R.sum_bary x).le.trans' (Finset.single_le_sum (fun b _ => (R.bary_nonneg_pos x).1 b)
    (Finset.mem_univ a))

/-- The coordinates are continuous. -/
theorem continuous_bary : Continuous R.bary := by
  have hS : ∀ k, ∀ c : {c // R.dim c < k}, IsClosed (R.cell c.1 '' closedBall 0 1) :=
    fun k c => R.isClosed_image_closedBall c.1
  have key : ∀ k,
      ContinuousOn R.bary (⋃ c : {c // R.dim c < k}, R.cell c.1 '' closedBall 0 1) := by
    intro k
    induction k with
    | zero => simp [ContinuousOn]
    | succ k ih =>
      refine (locallyFinite_of_finite _).continuousOn_iUnion (hS _) fun ⟨c, hc⟩ => ?_
      have hsph : MapsTo (R.cell c) (sphere 0 1)
          (⋃ f : {f // R.dim f < k}, R.cell f.1 '' closedBall 0 1) := by
        intro v hv
        obtain ⟨f, hf, hfv, -⟩ := R.exists_of_mem_sphere c v hv
        exact mem_iUnion.2 ⟨⟨f, by omega⟩, image_mono ball_subset_closedBall hfv⟩
      have hcomp : ContinuousOn (fun v => R.bary (R.cell c v)) (closedBall 0 1) := by
        refine ContinuousOn.congr (f := fun v => Pi.single c (1 - ‖v‖) +
          ‖v‖ • R.bary (R.cell c (‖v‖⁻¹ • v))) ?_ fun v hv => R.bary_cell hv
        refine ContinuousOn.add ((continuous_single c).comp
          (continuous_const.sub continuous_norm)).continuousOn fun v hv => ?_
        by_cases h0 : v = 0
        · subst h0
          refine continuousWithinAt_pi.2 fun a => ?_
          simp only [ContinuousWithinAt, norm_zero, zero_smul, Pi.zero_apply]
          refine squeeze_zero_norm (fun w => ?_)
            ((continuous_norm.tendsto' 0 0 norm_zero).mono_left nhdsWithin_le_nhds)
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_norm]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_
          rw [Real.norm_of_nonneg ((R.bary_nonneg_pos _).1 a)]
          exact R.bary_le_one _ a
        · refine continuous_norm.continuousWithinAt.smul ?_
          have h1 : ContinuousWithinAt (fun w : Fin (R.dim c) → ℝ => ‖w‖⁻¹ • w)
              (closedBall 0 1 \ {0}) v :=
            ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h0)).smul
              continuousAt_id).continuousWithinAt
          have h2 : MapsTo (fun w : Fin (R.dim c) → ℝ => ‖w‖⁻¹ • w) (closedBall 0 1 \ {0})
              (sphere 0 1) := fun w hw => by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.2 hw.2)]
          have h3 : ContinuousOn (fun w => R.bary (R.cell c w)) (sphere 0 1) :=
            ih.comp ((R.continuousOn_cell c).mono sphere_subset_closedBall) hsph
          exact (ContinuousWithinAt.comp (g := fun w => R.bary (R.cell c w))
            (f := fun w : Fin (R.dim c) → ℝ => ‖w‖⁻¹ • w) (h3 _ (h2 ⟨hv, h0⟩)) h1
            h2).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (isOpen_ne.mem_nhds h0))
      rw [continuousOn_iff_isClosed]
      intro t ht
      refine ⟨R.cell c '' (closedBall 0 1 ∩ (fun v => R.bary (R.cell c v)) ⁻¹' t), ?_, ?_⟩
      · obtain ⟨u, hu, hue⟩ := continuousOn_iff_isClosed.1 hcomp t ht
        have : IsCompact (closedBall 0 1 ∩ (fun v => R.bary (R.cell c v)) ⁻¹' t) := by
          rw [inter_comm, hue, inter_comm]
          exact (isCompact_closedBall 0 1).inter_right hu
        exact (this.image_of_continuousOn
          ((R.continuousOn_cell c).mono inter_subset_left)).isClosed
      · ext x
        constructor
        · rintro ⟨hx, v, hv, rfl⟩
          exact ⟨⟨v, ⟨hv, hx⟩, rfl⟩, v, hv, rfl⟩
        · rintro ⟨⟨v, ⟨hv, hx⟩, rfl⟩, hy⟩
          exact ⟨hx, hy⟩
  rw [← continuousOn_univ]
  refine (key (∑ c, R.dim c + 1)).mono fun x _ => mem_iUnion.2 ⟨⟨R.carrier x, ?_⟩,
    image_mono ball_subset_closedBall (R.mem_carrier x)⟩
  exact Nat.lt_succ_of_le (Finset.single_le_sum (fun c _ => Nat.zero_le (R.dim c))
    (Finset.mem_univ _))

omit [Fintype C] in
/-- The carrier is the top of the cells of positive weight. -/
theorem carrier_eq_of_top {x : X} {m : C} (hm : R.bary x m ≠ 0)
    (h : ∀ a, R.bary x a ≠ 0 → a ≠ m → R.Below a m) : R.carrier x = m := by
  by_contra hne
  have h1 := (h _ (R.bary_nonneg_pos x).2.ne' hne).dim_lt
  have h2 := ((R.bary_flag x).1 m hm (Ne.symm hne)).dim_lt
  omega

omit [Fintype C] in
/-- A point on the boundary sphere of a cell has no weight at the cell. -/
theorem bary_sphere_self {c : C} {v : Fin (R.dim c) → ℝ}
    (hv : v ∈ sphere (0 : Fin (R.dim c) → ℝ) 1) : R.bary (R.cell c v) c = 0 := by
  obtain ⟨hd, -⟩ := R.carrier_sphere hv
  by_contra h
  by_cases hc : c = R.carrier (R.cell c v)
  · exact hd.ne (congrArg R.dim hc.symm)
  · have := ((R.bary_flag _).1 c h hc).dim_lt
    omega

omit [Fintype C] in
/-- The coordinates determine the point. -/
theorem injective_bary : Function.Injective R.bary := by
  intro x y hxy
  induction h : R.dim (R.carrier x) using Nat.strong_induction_on generalizing x y with
  | _ k ih =>
    have hc : R.carrier y = R.carrier x := by
      refine R.carrier_eq_of_top ?_ fun a ha hne => (R.bary_flag x).1 a (by rwa [hxy]) hne
      rw [← hxy]
      exact (R.bary_nonneg_pos x).2.ne'
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ ball (0 : Fin (R.dim (R.carrier x)) → ℝ) 1,
        R.cell (R.carrier x) u = y := hc ▸ R.mem_carrier y
    obtain ⟨v, hv, hvx⟩ := R.mem_carrier x
    generalize hc0 : R.carrier x = c at *
    subst hvx
    rw [R.bary_cell (ball_subset_closedBall hv), R.bary_cell (ball_subset_closedBall hu)] at hxy
    have hz : ∀ w : Fin (R.dim c) → ℝ, ‖w‖ * R.bary (R.cell c (‖w‖⁻¹ • w)) c = 0 := by
      intro w
      by_cases h0 : ‖w‖ = 0
      · rw [h0, zero_mul]
      · rw [R.bary_sphere_self (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ h0]), mul_zero]
    have hn : ‖v‖ = ‖u‖ := by
      have := congrFun hxy c
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, hz] at this
      linarith
    by_cases h0 : ‖u‖ = 0
    · rw [norm_eq_zero.1 h0, norm_eq_zero.1 (hn.trans h0)]
    rw [hn] at hxy
    have hs : ∀ w : Fin (R.dim c) → ℝ, ‖w‖ = ‖u‖ → ‖u‖⁻¹ • w ∈ sphere (0 : Fin _ → ℝ) 1 := by
      intro w hw
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, hw, inv_mul_cancel₀ h0]
    have h1 := ih _ (h ▸ (R.carrier_sphere (hs v hn)).1) (smul_right_injective _ h0
      (add_left_cancel hxy)) rfl
    have h2 := R.injOn_cell c (sphere_subset_closedBall (hs v hn))
      (sphere_subset_closedBall (hs u rfl)) h1
    rw [smul_right_injective _ (inv_ne_zero h0) h2]

omit [T2Space X] in
/-- Every weight of a flag is the coordinates of a point. -/
theorem exists_bary_eq {s : Finset C} (hs : R.IsFlag s) {w : C → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a, w a = 1) (hsupp : ∀ a, a ∉ s → w a = 0) : ∃ x, R.bary x = w := by
  induction h : (Finset.univ.filter fun a => w a ≠ 0).card using Nat.strong_induction_on
    generalizing s w with
  | _ k ih =>
    set S := Finset.univ.filter fun a => w a ≠ 0 with hSdef
    have hSne : S.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty, hSdef, Finset.filter_eq_empty_iff] at h0
      rw [Finset.sum_eq_zero fun a _ => not_not.1 (h0 (Finset.mem_univ a))] at hsum
      exact zero_ne_one hsum
    have hSs : S ⊆ s := fun a ha => by
      by_contra hn
      exact (Finset.mem_filter.1 ha).2 (hsupp a hn)
    obtain ⟨m, hm, htop⟩ := (hs.mono hSs hSne).exists_top
    have hwm : 0 < w m := lt_of_le_of_ne (hw m) (Ne.symm (Finset.mem_filter.1 hm).2)
    have hle : w m ≤ 1 := hsum.le.trans' (Finset.single_le_sum (fun a _ => hw a)
      (Finset.mem_univ m))
    by_cases h1 : w m = 1
    · refine ⟨R.cell m 0, ?_⟩
      rw [R.bary_centre]
      funext a
      rcases eq_or_ne a m with rfl | hne
      · rw [Pi.single_eq_same, h1]
      · rw [Pi.single_eq_of_ne hne]
        have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ m)
        rw [hsum, h1, add_eq_left,
          Finset.sum_eq_zero_iff_of_nonneg fun b _ => hw b] at this
        exact (this a (Finset.mem_erase.2 ⟨hne, Finset.mem_univ a⟩)).symm
    have ht : 0 < 1 - w m := sub_pos.2 (lt_of_le_of_ne hle h1)
    set w' : C → ℝ := fun a => if a = m then 0 else (1 - w m)⁻¹ * w a
    have hsum' : ∑ a, w' a = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp only [w', if_pos, zero_add]
      rw [Finset.sum_congr rfl fun a ha => if_neg (Finset.ne_of_mem_erase ha), ← Finset.mul_sum,
        Finset.sum_erase_eq_sub (Finset.mem_univ m), hsum, inv_mul_cancel₀ ht.ne']
    have hS' : (Finset.univ.filter fun a => w' a ≠ 0) = S.erase m := by
      ext a
      rcases eq_or_ne a m with rfl | hne <;> simp [w', S, ht.ne', *]
    obtain ⟨y, hy⟩ := ih _ (by rw [hS']; exact h ▸ Finset.card_erase_lt_of_mem hm) hs
      (fun a => by simp only [w']; split_ifs <;>
          [exact le_rfl; exact mul_nonneg (by positivity) (hw a)])
      hsum' (fun a ha => by simp [w', hsupp a ha]) rfl
    have hb : R.Below (R.carrier y) m := by
      have hpos := (R.bary_nonneg_pos y).2.ne'
      rw [hy] at hpos
      have : R.carrier y ∈ S.erase m := by
        rw [← hS']
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩
      exact htop _ (Finset.mem_of_mem_erase this) (Finset.ne_of_mem_erase this)
    obtain ⟨v, hv, hvy⟩ := hb (R.mem_carrier y)
    have hn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    refine ⟨R.cell m ((1 - w m) • v), ?_⟩
    have hnv : ‖(1 - w m) • v‖ = 1 - w m := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg ht.le]
    rw [R.bary_cell (by rw [mem_closedBall_zero_iff, hnv]; linarith), hnv, inv_smul_smul₀ ht.ne',
      hvy, hy]
    funext a
    rcases eq_or_ne a m with rfl | hne <;> simp [w', ht.ne', *]

omit [DecidableEq C] [Fintype C] [T2Space X] in
/-- The cells below a cell cover its boundary. -/
theorem exists_below_of_mem_sphere {c : C} {x : X} (hx : x ∈ R.cell c '' sphere 0 1) :
    R.Below (R.carrier x) c := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact (R.carrier_sphere hv).2

end RegularCells

end Topology
