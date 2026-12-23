import Canon.Lemmas.Topology.CWComplex.Sphere

/-!
# The wedge of the spheres of all dimensions

The wedge of one sphere of every positive dimension carries the weak topology, in which a set is
closed when it meets every sphere in a closed set.  It has a CW structure with exactly one cell of
every dimension, so that it is a CW complex of infinite dimension.  Its vertex lies in all closed
cells, so that the complex is not locally finite.

## Main results

* `Topology.SphereWedge`: the wedge of the spheres.
* `Topology.SphereWedge.cwComplex`: its CW structure.
* `Topology.SphereWedge.exists_cwComplex`: a Hausdorff space with a CW structure that has one cell
  of every dimension and a point in all closed cells.
-/

open Metric Set Topology
open scoped OnePoint

namespace Topology

/-- The wedge of one sphere of every positive dimension: the spheres are the one-point
compactifications of the spaces `ℝⁿ⁺¹`, joined at their points at infinity. -/
def SphereWedge : Type := OnePoint (Σ n : ℕ, Fin (n + 1) → ℝ)

namespace SphereWedge

/-- The common point of the spheres. -/
def vertex : SphereWedge := (∞ : OnePoint (Σ n : ℕ, Fin (n + 1) → ℝ))

/-- The inclusion of the sphere of dimension `n + 1` in the wedge. -/
def incl (n : ℕ) : OnePoint (Fin (n + 1) → ℝ) → SphereWedge :=
  OnePoint.map (Sigma.mk (β := fun n : ℕ => Fin (n + 1) → ℝ) n)

/-- The map of the wedge to the sphere of dimension `n + 1` that contracts the other spheres. -/
def proj (n : ℕ) : SphereWedge → OnePoint (Fin (n + 1) → ℝ)
  | none => ∞
  | some ⟨m, x⟩ => if h : m = n then ((h ▸ x : Fin (n + 1) → ℝ) : OnePoint _) else ∞

/-- The weak topology on the wedge. -/
instance : TopologicalSpace SphereWedge :=
  ⨆ n, TopologicalSpace.coinduced (incl n) inferInstance

theorem isClosed_iff (A : Set SphereWedge) : IsClosed A ↔ ∀ n, IsClosed (incl n ⁻¹' A) := by
  rw [isClosed_iSup_iff]
  exact forall_congr' fun n => isClosed_coinduced

theorem continuous_incl (n : ℕ) : Continuous (incl n) :=
  continuous_iSup_rng (i := n) continuous_coinduced_rng

theorem incl_infty (n : ℕ) : incl n ∞ = vertex := rfl

theorem proj_incl (n : ℕ) (p : OnePoint (Fin (n + 1) → ℝ)) : proj n (incl n p) = p := by
  cases p with
  | infty => rfl
  | coe x => exact dif_pos rfl

theorem proj_incl_of_ne {m n : ℕ} (h : m ≠ n) (p : OnePoint (Fin (m + 1) → ℝ)) :
    proj n (incl m p) = ∞ := by
  cases p with
  | infty => rfl
  | coe x => exact dif_neg h

theorem exists_incl (x : SphereWedge) : ∃ n p, incl n p = x := by
  match x with
  | none => exact ⟨0, ∞, rfl⟩
  | some ⟨n, y⟩ => exact ⟨n, y, rfl⟩

theorem continuous_proj (n : ℕ) : Continuous (proj n) := by
  refine continuous_iSup_dom.2 fun m => continuous_coinduced_dom.2 ?_
  by_cases h : m = n
  · subst h
    exact continuous_id.congr fun p => (proj_incl m p).symm
  · exact (continuous_const (y := ∞)).congr fun p => (proj_incl_of_ne h p).symm

/-- The wedge is Hausdorff: its points are separated by the maps to the spheres. -/
instance : T2Space SphereWedge := by
  refine T2Space.of_injective_continuous (f := fun x n => proj n x) ?_
    (continuous_pi continuous_proj)
  intro x y h
  obtain ⟨n, p, rfl⟩ := exists_incl x
  obtain ⟨m, q, rfl⟩ := exists_incl y
  by_cases hnm : n = m
  · subst hnm
    have h1 := congrFun h n
    simp only [proj_incl] at h1
    rw [h1]
  · have h1 := congrFun h n
    have h2 := congrFun h m
    simp only [proj_incl, proj_incl_of_ne hnm, proj_incl_of_ne (Ne.symm hnm)] at h1 h2
    rw [h1, ← h2]
    rfl

/-- The characteristic maps of the cells of the wedge: the vertex, and for every `n` the open cell
of the sphere of dimension `n + 1`. -/
noncomputable def cellMap : ∀ n : ℕ, PartialEquiv (Fin n → ℝ) SphereWedge
  | 0 => PartialEquiv.single ![] vertex
  | n + 1 =>
    { toFun := fun v => incl n (OnePoint.radialCell (n + 1) v)
      invFun := fun x => (OnePoint.radialCell (n + 1)).symm (proj n x)
      source := ball 0 1
      target := incl n '' (OnePoint.radialCell (n + 1)).target
      map_source' := fun v hv => ⟨_, (OnePoint.radialCell (n + 1)).map_source hv, rfl⟩
      map_target' := by
        rintro _ ⟨p, hp, rfl⟩
        rw [proj_incl]
        exact (OnePoint.radialCell (n + 1)).map_target hp
      left_inv' := fun v hv => by
        rw [proj_incl]
        exact (OnePoint.radialCell (n + 1)).left_inv hv
      right_inv' := by
        rintro _ ⟨p, hp, rfl⟩
        rw [proj_incl, (OnePoint.radialCell (n + 1)).right_inv hp] }

theorem cellMap_succ (n : ℕ) (v : Fin (n + 1) → ℝ) :
    cellMap (n + 1) v = incl n (OnePoint.radialCell (n + 1) v) := rfl

/-- The closed cell of dimension `n + 1` is the whole sphere. -/
theorem image_closedBall (n : ℕ) : cellMap (n + 1) '' closedBall 0 1 = range (incl n) := by
  refine Subset.antisymm (by rintro _ ⟨v, -, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨p, rfl⟩
  induction p using OnePoint.rec with
  | infty =>
    refine ⟨1, ?_, ?_⟩
    · simp
    · rw [cellMap_succ, OnePoint.radialCell_apply_of_le (by simp)]
  | coe x =>
    exact ⟨(OnePoint.radialCell (n + 1)).symm x, ball_subset_closedBall
      ((OnePoint.radialCell (n + 1)).map_target (OnePoint.coe_ne_infty x)),
      congrArg (incl n) ((OnePoint.radialCell (n + 1)).right_inv (OnePoint.coe_ne_infty x))⟩

/-- The vertex lies in every closed cell. -/
theorem vertex_mem (n : ℕ) : vertex ∈ cellMap n '' closedBall 0 1 := by
  cases n with
  | zero => exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  | succ n => exact image_closedBall n ▸ ⟨∞, incl_infty n⟩

/-- A point of an open cell of positive dimension is seen by the map to its sphere only. -/
theorem proj_ne_infty_iff {n m : ℕ} {x : SphereWedge} (hx : x ∈ cellMap (n + 1) '' ball 0 1) :
    proj m x ≠ ∞ ↔ m = n := by
  obtain ⟨v, hv, rfl⟩ := hx
  rw [cellMap_succ]
  refine ⟨fun h => of_not_not fun hm => h (proj_incl_of_ne (Ne.symm hm) _), ?_⟩
  rintro rfl
  rw [proj_incl]
  exact (OnePoint.radialCell (m + 1)).map_source hv

/-- The open cells are disjoint. -/
theorem dim_eq {n m : ℕ} {x : SphereWedge} (hn : x ∈ cellMap n '' ball 0 1)
    (hm : x ∈ cellMap m '' ball 0 1) : n = m := by
  have h0 : ∀ k, vertex ∉ cellMap (k + 1) '' ball 0 1 := fun k hk =>
    (proj_ne_infty_iff hk).2 rfl rfl
  cases n with
  | zero =>
    obtain ⟨v, -, rfl⟩ := hn
    cases m with
    | zero => rfl
    | succ m => exact absurd hm (h0 m)
  | succ n =>
    cases m with
    | zero =>
      obtain ⟨v, -, rfl⟩ := hm
      exact absurd hn (h0 n)
    | succ m => exact congrArg (· + 1) ((proj_ne_infty_iff hm).1 ((proj_ne_infty_iff hn).2 rfl))

/-- **The wedge of the spheres is a CW complex**, with one cell of every dimension. -/
@[instance_reducible]
noncomputable def cwComplex : CWComplex (univ : Set SphereWedge) where
  cell _ := Unit
  map n _ := cellMap n
  source_eq n _ := by
    cases n with
    | zero => simp [cellMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
    | succ n => rfl
  continuousOn n _ := by
    cases n with
    | zero => exact continuousOn_const
    | succ n => exact (continuous_incl n).comp_continuousOn (OnePoint.continuousOn_radialCell _)
  continuousOn_symm n _ := by
    cases n with
    | zero => exact continuousOn_const
    | succ n =>
      refine (OnePoint.continuousOn_radialCell_symm (n + 1)).comp
        (continuous_proj n).continuousOn ?_
      rintro _ ⟨p, hp, rfl⟩
      rwa [proj_incl]
  pairwiseDisjoint' := by
    rintro ⟨n, j⟩ - ⟨m, k⟩ - h
    refine disjoint_left.2 fun x hx hx' => h ?_
    obtain rfl : n = m := dim_eq hx hx'
    rfl
  mapsTo' n _ := by
    refine ⟨fun _ => Finset.univ, fun v hv => ?_⟩
    cases n with
    | zero => simp [sphere_eq_empty_of_subsingleton] at hv
    | succ n =>
      refine mem_iUnion₂.2 ⟨0, n.succ_pos, mem_iUnion₂.2 ⟨(), Finset.mem_univ _, ?_⟩⟩
      rw [cellMap_succ, OnePoint.radialCell_apply_of_le (mem_sphere_zero_iff_norm.1 hv).ge]
      exact vertex_mem 0
  closed' A _ hA := by
    refine (isClosed_iff A).2 fun n => ?_
    have h := (hA (n + 1) ()).preimage (continuous_incl n)
    rwa [image_closedBall, preimage_inter, preimage_range, inter_univ] at h
  union' := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, p, rfl⟩ := exists_incl x
    refine mem_iUnion₂.2 ⟨n + 1, (), ?_⟩
    rw [image_closedBall]
    exact mem_range_self p

/-- There is a Hausdorff space with a CW structure that has exactly one cell of every dimension,
so that it is a CW complex of infinite dimension, and with a point that lies in all closed cells, so
that it is not locally finite. -/
theorem exists_cwComplex : ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
    (c : CWComplex (univ : Set X)), (∀ n, Nonempty (Unique (c.cell n))) ∧
      ∃ x : X, ∀ n (j : c.cell n), x ∈ c.map n j '' closedBall 0 1 :=
  ⟨SphereWedge, inferInstance, inferInstance, cwComplex, fun _ => ⟨inferInstanceAs (Unique Unit)⟩,
    vertex, fun n _ => vertex_mem n⟩

end SphereWedge

end Topology
