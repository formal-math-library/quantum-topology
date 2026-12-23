/-
Further coordinates for a framed flow category suspend its realisation.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Extend
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.CellQuotient
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Comparison
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Realization
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Suspension

/-!
# Further coordinates suspend the realisation

If the space in which the morphisms of a framed flow category are immersed is enlarged by `n`
further coordinates, which are zero for all morphisms, then the realisation is stably homotopy
equivalent to its `n`-fold suspension.

## Main results

* `StatementNotions.KhovanovFlow.stablyEquivalent_extend`: the realisation with further coordinates.
-/

universe v u

open CategoryTheory Set Topology ContinuousMap
open Topology.FormalSuspension
open scoped unitInterval

namespace StatementNotions.KhovanovFlow

variable {N : ℕ} {d e : Fin N → ℕ}

/-- The old coordinates of a point of the larger space. -/
noncomputable def oldPart (v : FlowSpace fun i => d i + e i) : FlowSpace d :=
  WithLp.toLp 2 (Sum.elim (fun i => v (.inl i)) (old fun k => v (.inr k)))

/-- The new coordinates of a point of the larger space. -/
def newPoint (v : FlowSpace fun i => d i + e i) : (Σ i : Fin N, Fin (e i)) → ℝ :=
  new fun k => v (.inr k)

/-- A point of the larger space is given by its old and new coordinates. -/
theorem join_oldPart (v : FlowSpace fun i => d i + e i) : join (oldPart v) (newPoint v) = v :=
  ext_coordinates (fun _ => rfl) (fun _ _ => join_castAdd _ _ _ _) fun _ _ => join_natAdd _ _ _ _

/-- The old coordinates of a point with given old and new coordinates. -/
theorem oldPart_join (v : FlowSpace d) (w : (Σ i : Fin N, Fin (e i)) → ℝ) :
    oldPart (join v w) = v := by
  ext κ
  rcases κ with i | ⟨i, j⟩
  · rfl
  · exact join_castAdd v w i j

/-- The new coordinates of a point with given old and new coordinates. -/
theorem newPoint_join (v : FlowSpace d) (w : (Σ i : Fin N, Fin (e i)) → ℝ) :
    newPoint (join v w) = w :=
  funext fun k => join_natAdd v w k.1 k.2

/-- The points of the cells of the larger space. -/
theorem join_mem_cell_iff {ε R : ℝ} {m : ℕ} {v : FlowSpace d} {w : (Σ i : Fin N, Fin (e i)) → ℝ} :
    join v w ∈ FlowSpace.cell (fun i => d i + e i) ε R m ↔
      v ∈ FlowSpace.cell d ε R m ∧ ∀ k, |w k| ≤ if (k.1 : ℕ) < m then R else ε := by
  constructor
  · intro h
    refine ⟨fun i => ⟨(h i).1, fun j => ?_⟩, fun k => ?_⟩
    · have h1 := (h i).2 (Fin.castAdd _ j)
      rwa [join_castAdd] at h1
    · have h1 := (h k.1).2 (Fin.natAdd _ k.2)
      rwa [join_natAdd] at h1
  · refine fun h i => ⟨(h.1 i).1, fun j => ?_⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [join_castAdd]
      exact (h.1 i).2 j
    · rw [join_natAdd]
      exact h.2 ⟨i, j⟩

/-- The interior points of the cells of the larger space. -/
theorem join_mem_interior_iff {ε R : ℝ} {m : ℕ} {v : FlowSpace d}
    {w : (Σ i : Fin N, Fin (e i)) → ℝ} :
    join v w ∈ FlowSpace.interior (fun i => d i + e i) ε R m ↔
      v ∈ FlowSpace.interior d ε R m ∧ ∀ k, |w k| < if (k.1 : ℕ) < m then R else ε := by
  constructor
  · intro h
    refine ⟨fun i => ⟨(h i).1, fun j => ?_⟩, fun k => ?_⟩
    · have h1 := (h i).2 (Fin.castAdd _ j)
      rwa [join_castAdd] at h1
    · have h1 := (h k.1).2 (Fin.natAdd _ k.2)
      rwa [join_natAdd] at h1
  · refine fun h i => ⟨(h.1 i).1, fun j => ?_⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [join_castAdd]
      exact (h.1 i).2 j
    · rw [join_natAdd]
      exact h.2 ⟨i, j⟩

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ}
  {J : FlowFraming C g d} {κ : Shift C g e}

/-- With further coordinates that are zero for all morphisms, points are glued if and only if their
old coordinates are and their new coordinates are equal. -/
theorem glues_extend_iff (hκ : ∀ ⦃x y : C⦄ (f : x ⟶ y), κ.shift f = 0) {T : J.Thickening}
    {T' : (J.extend κ).Thickening} {x y : C} {a' : T'.cell (g x)} {b' : T'.cell (g y)}
    {a : T.cell (g x)} {b : T.cell (g y)} {w w' : (Σ i : Fin N, Fin (e i)) → ℝ}
    (ha : a'.1 = join a.1 w) (hb : b'.1 = join b.1 w') :
    T'.Glues a' b' ↔ T.Glues a b ∧ w = w' := by
  obtain ⟨a', ha'⟩ := a'
  obtain ⟨b', hb'⟩ := b'
  obtain ⟨a, ha₀⟩ := a
  obtain ⟨b, hb₀⟩ := b
  obtain rfl : a' = join a w := ha
  obtain rfl : b' = join b w' := hb
  have h1 : (old fun k => join b w' (.inr k)) = fun k => b (.inr k) :=
    funext fun k => join_castAdd b w' k.1 k.2
  have h2 : (new fun k => join b w' (.inr k)) = w' := newPoint_join b w'
  have h3 : ∀ f : x ⟶ y, (J.extend κ).tube f (fun k => join b w' (.inr k)) =
      join (J.tube f fun k => b (.inr k)) fun k => if g y ≤ k.1 ∧ k.1 < g x then w' k else 0 := by
    intro f
    rw [J.tube_extend κ, h1, h2, hκ]
    simp only [Pi.zero_apply, zero_add]
  have h5 : ∀ k : Σ i : Fin N, Fin (e i), (if g y ≤ k.1 ∧ k.1 < g x then
      if g y ≤ k.1 ∧ k.1 < g x then w' k else 0 else w' k) = w' k := by
    intro k
    split_ifs <;> rfl
  constructor
  · rintro ⟨hyx, f, hf⟩
    refine ⟨⟨hyx, f, ?_⟩, ?_⟩
    · rintro (i | ⟨i, j⟩)
      · have h4 := hf (.inl i)
        rwa [h3] at h4
      · have h4 := hf (.inr ⟨i, Fin.castAdd _ j⟩)
        rwa [h3, join_castAdd, join_castAdd, join_castAdd] at h4
    · funext ⟨i, j⟩
      have h4 := hf (.inr ⟨i, Fin.natAdd _ j⟩)
      rw [h3, join_natAdd, join_natAdd, join_natAdd] at h4
      exact h4.trans (h5 ⟨i, j⟩)
  · rintro ⟨⟨hyx, f, hf⟩, rfl⟩
    refine ⟨hyx, f, ?_⟩
    rw [h3]
    rintro (i | ⟨i, j⟩)
    · exact hf (.inl i)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · rw [join_castAdd, join_castAdd, join_castAdd]
        exact hf (.inr ⟨i, j⟩)
      · rw [join_natAdd, join_natAdd, join_natAdd]
        exact (h5 ⟨i, j⟩).symm

/-- The position of a number in the interval from `-c` to `c`; the numbers outside the interval have
the position of the nearest end. -/
noncomputable def position (c w : ℝ) : I :=
  projIcc 0 1 zero_le_one ((w / c + 1) / 2)

/-- The ends of the interval, and the numbers outside. -/
theorem position_eq {c w : ℝ} (hc : 0 < c) (h : c ≤ |w|) : position c w = 0 ∨ position c w = 1 := by
  rcases le_abs.1 h with h1 | h1
  · refine Or.inr (projIcc_of_right_le _ ?_)
    have h2 := (one_le_div hc).2 h1
    linarith
  · refine Or.inl (projIcc_of_le_left _ ?_)
    have h2 := (one_le_div hc).2 h1
    rw [neg_div] at h2
    linarith

/-- The number with a given position. -/
theorem position_mul {c : ℝ} (hc : 0 < c) (s : I) : position c (c * (2 * s - 1)) = s := by
  rw [position, mul_div_cancel_left₀ _ hc.ne', sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero,
    projIcc_val]

/-- A number in the interval is determined by its position. -/
theorem mul_position {c w : ℝ} (hc : 0 < c) (h : |w| ≤ c) : c * (2 * position c w - 1) = w := by
  have h1 : |w / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hc]
    exact (div_le_one hc).2 h
  rw [abs_le] at h1
  rw [position, projIcc_of_mem _ ⟨by linarith [h1.1], by linarith [h1.2]⟩]
  field_simp
  ring

variable {T : J.Thickening} {T' : (J.extend κ).Thickening} {m : ℕ}

variable (T) in
/-- The size of the cell of an object of level `m` in the direction of a new coordinate. -/
def newSize (m : ℕ) (k : Σ i : Fin N, Fin (e i)) : ℝ :=
  if (k.1 : ℕ) < m then T.bound else T.radius

/-- The sizes are positive. -/
theorem newSize_pos (m : ℕ) (k : Σ i : Fin N, Fin (e i)) : 0 < newSize T m k :=
  size_pos T.bound_pos T.radius_pos m k.1

/-- The points of the cells of the larger space. -/
theorem join_mem_cell (hr : T'.radius = T.radius) (hb : T'.bound = T.bound) {v : FlowSpace d}
    {w : (Σ i : Fin N, Fin (e i)) → ℝ} :
    join v w ∈ T'.cell m ↔ v ∈ T.cell m ∧ ∀ k, |w k| ≤ newSize T m k := by
  rw [FlowFraming.Thickening.cell, hr, hb]
  exact join_mem_cell_iff

/-- The interior points of the cells of the larger space. -/
theorem join_mem_interior (hr : T'.radius = T.radius) (hb : T'.bound = T.bound) {v : FlowSpace d}
    {w : (Σ i : Fin N, Fin (e i)) → ℝ} :
    join v w ∈ T'.interior m ↔ v ∈ T.interior m ∧ ∀ k, |w k| < newSize T m k := by
  rw [FlowFraming.Thickening.interior, hr, hb]
  exact join_mem_interior_iff

/-- The point of the product of a cell and a cube given by a point of the cell of the larger space:
the new coordinates are replaced by their positions in the intervals with the sizes `c`. -/
noncomputable def prismPoint (hr : T'.radius = T.radius) (hb : T'.bound = T.bound)
    (c : (Σ i : Fin N, Fin (e i)) → ℝ) (v : T'.cell m) : T.cell m × (Fin (∑ i, e i) → I) :=
  (⟨oldPart v.1, ((join_mem_cell hr hb).1 ((join_oldPart v.1).symm ▸ v.2)).1⟩, fun j =>
    position (c (finSigmaFinEquiv.symm j)) (newPoint v.1 (finSigmaFinEquiv.symm j)))

/-- The point of the cell of the larger space with given old coordinates and given positions of the
new coordinates. -/
noncomputable def stableCellPoint (hr : T'.radius = T.radius) (hb : T'.bound = T.bound)
    (z : T.cell m × (Fin (∑ i, e i) → I)) : T'.cell m :=
  ⟨join z.1.1 fun k => newSize T m k * (2 * z.2 (finSigmaFinEquiv k) - 1), by
    refine (join_mem_cell hr hb).2 ⟨z.1.2, fun k => ?_⟩
    rw [abs_mul, abs_of_pos (newSize_pos m k)]
    refine mul_le_of_le_one_right (newSize_pos m k).le (abs_le.2 ⟨?_, ?_⟩)
    · linarith [(z.2 (finSigmaFinEquiv k)).2.1]
    · linarith [(z.2 (finSigmaFinEquiv k)).2.2]⟩

section Prism

variable (hr : T'.radius = T.radius) (hb : T'.bound = T.bound)

/-- The coordinates of the points of the cell of the larger space. -/
theorem coe_stableCellPoint (z : T.cell m × (Fin (∑ i, e i) → I)) : (stableCellPoint hr hb z).1 =
    join z.1.1 fun k => newSize T m k * (2 * z.2 (finSigmaFinEquiv k) - 1) :=
  rfl

/-- The positions in the intervals with the sizes of the cell. -/
theorem prismPoint_stableCellPoint (z : T.cell m × (Fin (∑ i, e i) → I)) :
    prismPoint hr hb (newSize T m) (stableCellPoint hr hb z) = z := by
  refine Prod.ext (Subtype.ext ?_) (funext fun j => ?_)
  · change oldPart (stableCellPoint hr hb z).1 = z.1.1
    rw [coe_stableCellPoint, oldPart_join]
  · change position _ (newPoint (stableCellPoint hr hb z).1 _) = _
    rw [coe_stableCellPoint, newPoint_join, position_mul (newSize_pos m _), Equiv.apply_symm_apply]

/-- A point of the cell of the larger space is determined by the positions. -/
theorem stableCellPoint_prismPoint (v : T'.cell m) :
    stableCellPoint hr hb (prismPoint hr hb (newSize T m) v) = v := by
  have h : (fun k => newSize T m k *
      (2 * ((prismPoint hr hb (newSize T m) v).2 (finSigmaFinEquiv k) : ℝ) - 1)) =
        newPoint v.1 := by
    funext k
    change _ * (2 * (position (newSize T m (finSigmaFinEquiv.symm (finSigmaFinEquiv k)))
      (newPoint v.1 (finSigmaFinEquiv.symm (finSigmaFinEquiv k))) : ℝ) - 1) = _
    rw [Equiv.symm_apply_apply]
    exact mul_position (newSize_pos m k)
      (((join_mem_cell hr hb).1 ((join_oldPart v.1).symm ▸ v.2)).2 k)
  refine Subtype.ext ?_
  rw [coe_stableCellPoint, h]
  exact join_oldPart v.1

/-- The positions depend continuously on the sizes of the intervals and the point. -/
theorem continuous_prismPoint {A : Type*} [TopologicalSpace A]
    {c : A → (Σ i : Fin N, Fin (e i)) → ℝ} (hc : Continuous c) (hc0 : ∀ a k, 0 < c a k) :
    Continuous fun z : A × T'.cell m => prismPoint hr hb (c z.1) z.2 := by
  have h : ∀ κ, Continuous fun z : A × T'.cell m => z.2.1 κ := fun κ =>
    (PiLp.continuous_apply 2 _ κ).comp (continuous_subtype_val.comp continuous_snd)
  refine .prodMk (.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun κ => ?_)) _)
    (continuous_pi fun j => continuous_projIcc.comp ((Continuous.add (.div (h _) ?_ ?_)
      continuous_const).div_const 2))
  · rcases κ with i | ⟨i, j⟩
    · exact h _
    · exact h _
  · exact (continuous_apply _).comp (hc.comp continuous_fst)
  · exact fun z => (hc0 _ _).ne'

/-- The map from the product of a cell and a cube is continuous. -/
theorem continuous_stableCellPoint :
    Continuous (stableCellPoint hr hb : T.cell m × (Fin (∑ i, e i) → I) → T'.cell m) := by
  refine .subtype_mk (continuous_join (by fun_prop) (continuous_pi fun k => ?_)) _
  fun_prop

/-- Points of the boundary have positions in the boundary, if the sizes of the intervals are at most
those of the cell. -/
theorem prismPoint_mem_boundary {c : (Σ i : Fin N, Fin (e i)) → ℝ} (hc0 : ∀ k, 0 < c k)
    (hc : ∀ k, c k ≤ newSize T m k) {v : T'.cell m} (hv : v.1 ∉ T'.interior m) :
    prismPoint hr hb c v ∈ prismBoundary {a : T.cell m | a.1 ∉ T.interior m} (∑ i, e i) := by
  rw [← join_oldPart v.1, join_mem_interior hr hb, not_and_or, not_forall] at hv
  rcases hv with hv | ⟨k, hk⟩
  · exact Or.inl hv
  · refine Or.inr ⟨finSigmaFinEquiv k, ?_⟩
    change position (c (finSigmaFinEquiv.symm (finSigmaFinEquiv k))) _ = _ ∨
      position (c (finSigmaFinEquiv.symm (finSigmaFinEquiv k))) _ = _
    rw [Equiv.symm_apply_apply]
    exact position_eq (hc0 k) ((hc k).trans (not_lt.1 hk))

/-- Points over the boundary are sent to the boundary. -/
theorem stableCellPoint_mem_boundary {z : T.cell m × (Fin (∑ i, e i) → I)}
    (hz : z ∈ prismBoundary {a : T.cell m | a.1 ∉ T.interior m} (∑ i, e i)) :
    (stableCellPoint hr hb z : T'.cell m).1 ∉ T'.interior m := by
  intro h
  rw [coe_stableCellPoint] at h
  obtain ⟨h1, h2⟩ := (join_mem_interior hr hb).1 h
  rcases hz with hz | ⟨j, hj⟩
  · exact hz h1
  · have h3 := h2 (finSigmaFinEquiv.symm j)
    rw [Equiv.apply_symm_apply, abs_mul, abs_of_pos (newSize_pos m _),
      mul_lt_iff_lt_one_right (newSize_pos m _)] at h3
    rcases hj with hj | hj <;> norm_num [hj] at h3

/-- The point of the suspension of the realisation given by a point of the cell of the larger space:
all new coordinates outside a small interval are sent to the ends of the unit interval. -/
noncomputable def collapsePoint (x : C) (a : T'.cell (g x)) :
    ((PointedTopCat.iteratedSuspension (∑ i, e i)).obj T.realization).right :=
  suspensionPoint T.realization _
    ((prismPoint hr hb (fun _ => min T.radius T.bound) a).map (T.point x) id)

/-- Points that are glued give the same point of the suspension. -/
theorem collapsePoint_eq (hκ : ∀ ⦃x y : C⦄ (f : x ⟶ y), κ.shift f = 0) {x y : C}
    {a : T'.cell (g x)} {b : T'.cell (g y)} (h : T'.Glues a b) :
    collapsePoint hr hb x a = collapsePoint hr hb y b := by
  obtain ⟨h1, h2⟩ := (glues_extend_iff hκ
    (a := (prismPoint hr hb (fun _ => min T.radius T.bound) a).1)
    (b := (prismPoint hr hb (fun _ => min T.radius T.bound) b).1)
    (join_oldPart a.1).symm (join_oldPart b.1).symm).1 h
  refine congrArg (suspensionPoint T.realization _) (Prod.ext h1.point_eq (funext fun j => ?_))
  exact congrArg (position _) (congrFun h2 _)

/-- A point of the boundary of a cell that is glued to nothing gives the base point. -/
theorem collapsePoint_eq_pt (hκ : ∀ ⦃x y : C⦄ (f : x ⟶ y), κ.shift f = 0) {x : C}
    {a : T'.cell (g x)} (ha : a.1 ∉ T'.interior (g x))
    (hn : ∀ (y : C) (b : T'.cell (g y)), ¬ T'.Glues a b) : collapsePoint hr hb x a =
      ((PointedTopCat.iteratedSuspension (∑ i, e i)).obj T.realization).pt := by
  refine ((isCellQuotient_suspensionPoint T.realization _).eq_iff _).2 ?_
  by_contra h
  have hδ : 0 < min T.radius T.bound := lt_min T.radius_pos T.bound_pos
  have hs : ∀ m k, min T.radius T.bound ≤ newSize (e := e) T m k := fun m k => by
    rw [newSize]
    split_ifs
    exacts [min_le_right _ _, min_le_left _ _]
  -- the new coordinates are small
  have h1 : ∀ k, |newPoint a.1 k| < min T.radius T.bound := by
    intro k
    by_contra hk
    refine h (Or.inr ⟨finSigmaFinEquiv k, ?_⟩)
    change position _ (newPoint a.1 (finSigmaFinEquiv.symm (finSigmaFinEquiv k))) = _ ∨
      position _ (newPoint a.1 (finSigmaFinEquiv.symm (finSigmaFinEquiv k))) = _
    rw [Equiv.symm_apply_apply]
    exact position_eq hδ (not_lt.1 hk)
  refine h (Or.inl (T.point_eq_pt ?_ fun y b hab => ?_))
  · intro h2
    refine ha ?_
    rw [← join_oldPart a.1]
    exact (join_mem_interior hr hb).2 ⟨h2, fun k => (h1 k).trans_le (hs _ k)⟩
  · refine hn y ⟨join b.1 (newPoint a.1), (join_mem_cell hr hb).2 ⟨b.2, fun k =>
      ((h1 k).trans_le (hs _ k)).le⟩⟩ ((glues_extend_iff hκ (join_oldPart a.1).symm rfl).2
        ⟨hab, rfl⟩)

/-- The positions with respect to small intervals form a homotopy equivalence of the cell of the
larger space and the product of the cell and a cube, together with the boundaries. -/
theorem exists_homotopicOfPairs (x : C) :
    ∃ (i : C(T'.cell (g x), T.cell (g x) × (Fin (∑ i, e i) → I)))
      (r : C(T.cell (g x) × (Fin (∑ i, e i) → I), T'.cell (g x))),
      (∀ a, i a = prismPoint hr hb (fun _ => min T.radius T.bound) a) ∧
        MapsTo i (cellBoundary T' x) (prismBoundary (cellBoundary T x) (∑ i, e i)) ∧
          MapsTo r (prismBoundary (cellBoundary T x) (∑ i, e i)) (cellBoundary T' x) ∧
            HomotopicOfPairs (r.comp i) (.id _) (cellBoundary T' x) (cellBoundary T' x) ∧
              HomotopicOfPairs (i.comp r) (.id _) (prismBoundary (cellBoundary T x) (∑ i, e i))
                (prismBoundary (cellBoundary T x) (∑ i, e i)) := by
  have hδ : 0 < min T.radius T.bound := lt_min T.radius_pos T.bound_pos
  have hs : ∀ k, min T.radius T.bound ≤ newSize (e := e) T (g x) k := fun k => by
    rw [newSize]
    split_ifs
    exacts [min_le_right _ _, min_le_left _ _]
  -- the sizes of the intervals grow to those of the cell
  let c : I → (Σ i : Fin N, Fin (e i)) → ℝ := fun t k =>
    (1 - t) * min T.radius T.bound + t * newSize T (g x) k
  have hc : Continuous c := by fun_prop
  have hc0 : ∀ t k, 0 < c t k := fun t k => by
    have h1 := mul_nonneg t.2.1 (sub_nonneg.2 (hs k))
    change 0 < (1 - (t : ℝ)) * min T.radius T.bound + t * newSize T (g x) k
    linarith
  have hc1 : ∀ t k, c t k ≤ newSize T (g x) k := fun t k => by
    have h1 := mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 (hs k))
    change (1 - (t : ℝ)) * min T.radius T.bound + t * newSize T (g x) k ≤ _
    linarith
  have hc2 : c 0 = fun _ => min T.radius T.bound := funext fun k => by simp [c]
  have hc3 : c 1 = newSize T (g x) := funext fun k => by simp [c]
  have hH : Continuous fun z : I × T'.cell (g x) => prismPoint hr hb (c z.1) z.2 :=
    continuous_prismPoint hr hb hc hc0
  let i : I → C(T'.cell (g x), T.cell (g x) × (Fin (∑ i, e i) → I)) := fun t =>
    ⟨fun a => prismPoint hr hb (c t) a, hH.comp (Continuous.prodMk_right t)⟩
  let r : C(T.cell (g x) × (Fin (∑ i, e i) → I), T'.cell (g x)) :=
    ⟨stableCellPoint hr hb, continuous_stableCellPoint hr hb⟩
  have hi : HomotopicOfPairs (i 0) (i 1) (cellBoundary T' x)
      (prismBoundary (cellBoundary T x) (∑ i, e i)) :=
    homotopicOfPairs_of_map ⟨_, hH⟩ (fun _ => rfl) (fun _ => rfl) fun t a ha =>
      prismPoint_mem_boundary hr hb (hc0 t) (hc1 t) ha
  have hr' : MapsTo r (prismBoundary (cellBoundary T x) (∑ i, e i)) (cellBoundary T' x) :=
    fun z hz => stableCellPoint_mem_boundary hr hb hz
  have h1 : r.comp (i 1) = .id _ := by
    ext1 a
    change stableCellPoint hr hb (prismPoint hr hb (c 1) a) = a
    rw [hc3, stableCellPoint_prismPoint]
  have h2 : (i 1).comp r = .id _ := by
    ext1 z
    change prismPoint hr hb (c 1) (stableCellPoint hr hb z) = z
    rw [hc3, prismPoint_stableCellPoint]
  refine ⟨i 0, r, fun a => ?_, fun a ha => prismPoint_mem_boundary hr hb (hc0 0) (hc1 0) ha, hr',
    h1 ▸ homotopicOfPairs_comp_left r hr' hi, h2 ▸ homotopicOfPairs_comp_right r hr' hi⟩
  change prismPoint hr hb (c 0) a = _
  rw [hc2]

end Prism

/-- **Further coordinates suspend the realisation.**  If the space in which the morphisms of a
framed flow category are immersed is enlarged by further coordinates, which are zero for all
morphisms, then the realisation is stably homotopy equivalent to an iterated suspension: the degree
grows by the number of further coordinates. -/
theorem stablyEquivalent_extend (hκ : ∀ ⦃x y : C⦄ (f : x ⟶ y), κ.shift f = 0)
    (hr : T'.radius = T.radius) (hb : T'.bound = T.bound) (m : ℤ) :
    StablyEquivalent ⟨T'.realization, m⟩ ⟨T.realization, m + ∑ i, (e i : ℤ)⟩ := by
  have := J.finite
  have hX := isCellular_realization T'
  have hX' := (isCellular_realization T).iteratedSuspension (∑ i, e i)
  have hT : CompactSpace T.realization.right := inferInstanceAs (CompactSpace (Quot _))
  have hT' := (t2Space_iteratedSuspension T.realization (∑ i, e i)).2
  have hB : ∀ x, Cofibred (prismBoundary (cellBoundary T x) (∑ i, e i)) :=
    fun x => cofibred_prismBoundary (cofibred_cellBoundary T x) _
  choose P c hP hc using fun x =>
    exists_isCellQuotient.{0, u} (cofibred_cellBoundary T' x).isClosed
  choose P' c' hP' hc' using fun x => exists_isCellQuotient.{0, u} (hB x).isClosed
  choose i r hi hiB hrB h h' using fun x => exists_homotopicOfPairs hr hb x
  choose q hq using fun x => (hc x).exists_basedHomotopyEquiv (hc' x) (i x) (hiB x) (r x) (hrB x)
    (h x) (h' x)
  -- the map to the suspension
  let F : T'.Cells → ((PointedTopCat.iteratedSuspension (∑ i, e i)).obj T.realization).right :=
    Sum.elim (fun _ => PointedTopCat.pt _) fun z => collapsePoint hr hb z.1 z.2
  have hF : ∀ x a, collapsePoint hr hb x a =
      suspensionPoint T.realization _ ((i x a).map (T.point x) id) :=
    fun x a => by rw [hi]; rfl
  have hFc : Continuous F := by
    refine continuous_const.sumElim (continuous_sigma fun x => ?_)
    simp only [hF]
    exact (hX'.continuous x).comp (i x).continuous
  let f : T'.realization ⟶ (PointedTopCat.iteratedSuspension (∑ i, e i)).obj T.realization :=
    Under.homMk (TopCat.ofHom ⟨Quot.lift F (by
      rintro _ _ (⟨x, y, a, b, hab, rfl, rfl⟩ | ⟨x, a, ha, hn, rfl, rfl⟩)
      · exact collapsePoint_eq hr hb hκ hab
      · exact collapsePoint_eq_pt hr hb hκ ha hn), continuous_quot_lift _ hFc⟩) (by
      ext ⟨⟩
      rfl)
  refine (IsCellular.stablyEquivalent hX hX' (cofibred_cellBoundary T') hB hc hc' q f
    (fun x a ha => ?_) (fun x a b hb' hab => ?_) m).trans ?_
  · rw [hq] at ha
    refine mem_part_iff.2 ?_
    change collapsePoint hr hb x a = _ ∨ ∃ y, g y < g x ∧ ∃ b, _ = collapsePoint hr hb x a
    rw [hF]
    exact hX'.boundary x _ (((hc' x).eq_iff _).1 ha)
  · rw [hq] at hab
    rw [(hc' x).eq_of_eq b hb' _ hab.symm]
    exact hF x a
  · have h1 := stablyEquivalent_iteratedSuspension T.realization (∑ i, e i) m
    rwa [Nat.cast_sum] at h1

end StatementNotions.KhovanovFlow
