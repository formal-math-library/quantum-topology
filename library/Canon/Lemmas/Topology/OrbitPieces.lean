/-
Compact sets that are locally orbit pieces of a flow: finitely many arcs and closed orbits.
-/
import Mathlib.Dynamics.Flow
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compact sets that are locally orbit pieces of a flow

Let `ϕ` be a flow of the real line on a Hausdorff space, and let `Γ` be a compact set with a
set `B` of end points such that near every point `p` of `Γ` off `B` the set `Γ` is an open
segment of the orbit of `p`, near every point `p` of `B` it is a half-open segment of the orbit
that starts at `p`, and the orbits of the points of `Γ` are injective near time `0`
(`Flow.IsLocallyOrbit`).  Then `Γ` is a compact one-dimensional manifold with boundary `B`, and
this file proves its classification without manifolds:

* `Flow.IsLocallyOrbit.exists_arc`: the component of an end point is an injective orbit segment
  that ends at another end point and has no end point in between;
* `Flow.IsLocallyOrbit.exists_period`: a component without end points is a periodic orbit, and
  the times at which the orbit returns to a point are the multiples of one period.

The proofs follow the orbit of a point `q` for as long as it stays in `Γ`
(`Flow.stayTimes`, `Flow.orbitPiece`).  The pieces so obtained are connected, pairwise equal or
disjoint, and relatively open in `Γ`, so they are the components.  An orbit that stays in `Γ`
for all positive times accumulates at a point of `Γ`, passes twice through the orbit box of that
point, and is therefore periodic; an end point cannot lie on such an orbit.
-/

open Set Filter Topology

namespace Flow

variable {X : Type*} [TopologicalSpace X] {ϕ : Flow ℝ X} {Γ B : Set X} {q : X}

/-- The set `Γ` is compact and is locally a piece of an orbit of the flow `ϕ`, with end points
`B`: near a point `p` of `Γ` off `B` the set `Γ` is an open orbit segment through `p`, and near a
point `p` of `B` it is a half-open orbit segment that starts at `p` and runs forwards (`σ = 1`)
or backwards (`σ = -1`) in time; in both cases the orbit of `p` is injective near time `0`. -/
structure IsLocallyOrbit (ϕ : Flow ℝ X) (Γ B : Set X) : Prop where
  isCompact : IsCompact Γ
  interior : ∀ p ∈ Γ \ B, ∃ ε > 0, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
    Γ ∩ U = (fun t => ϕ t p) '' Ioo (-ε) ε ∧ InjOn (fun t => ϕ t p) (Ioo (-ε) ε)
  edge : ∀ p ∈ B, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ ε > 0, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
    Γ ∩ U = (fun t => ϕ (σ * t) p) '' Ico 0 ε ∧ InjOn (fun t => ϕ t p) (Ioo (-ε) ε)

/-- The times `t` such that the orbit of `q` under the flow `ϕ` stays in `Γ` between the times
`0` and `t`. -/
def stayTimes (ϕ : Flow ℝ X) (Γ : Set X) (q : X) : Set ℝ :=
  {t | ∀ r ∈ Icc (0 : ℝ) 1, ϕ (r * t) q ∈ Γ}

/-- The orbit of `q` is in `Γ` at a time up to which it stays in `Γ`. -/
theorem apply_mem_of_mem_stayTimes {t : ℝ} (ht : t ∈ stayTimes ϕ Γ q) : ϕ t q ∈ Γ := by
  simpa using ht 1 ⟨zero_le_one, le_rfl⟩

/-- The orbit of `q` stays in `Γ` up to the time `t` exactly if it is in `Γ` at all times
between `0` and `t`. -/
theorem mem_stayTimes_iff {t : ℝ} : t ∈ stayTimes ϕ Γ q ↔ ∀ s ∈ uIcc 0 t, ϕ s q ∈ Γ := by
  constructor
  · intro h s hs
    rw [← segment_eq_uIcc, segment_eq_image] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    simpa using h r hr
  · intro h r hr
    refine h _ ?_
    rw [← segment_eq_uIcc, segment_eq_image]
    exact ⟨r, hr, by simp⟩

/-- The orbit of `q` stays in `Γ` up to the time `0` exactly if `q` is in `Γ`. -/
theorem zero_mem_stayTimes_iff : (0 : ℝ) ∈ stayTimes ϕ Γ q ↔ q ∈ Γ := by
  constructor
  · intro h
    simpa using apply_mem_of_mem_stayTimes h
  · intro h r _
    simpa using h

/-- The times up to which an orbit stays in a closed set form a closed set. -/
theorem isClosed_stayTimes (hΓ : IsClosed Γ) : IsClosed (stayTimes ϕ Γ q) := by
  have h : stayTimes ϕ Γ q = ⋂ r ∈ Icc (0 : ℝ) 1, (fun t => ϕ (r * t) q) ⁻¹' Γ := by
    ext t
    simp [stayTimes]
  rw [h]
  exact isClosed_biInter fun r _ =>
    hΓ.preimage (ϕ.continuous (continuous_const.mul continuous_id) continuous_const)

/-- The times up to which an orbit stays in a set form an interval. -/
theorem ordConnected_stayTimes : (stayTimes ϕ Γ q).OrdConnected := by
  refine ⟨fun a ha b hb x hx => ?_⟩
  rw [mem_stayTimes_iff] at ha hb ⊢
  intro s hs
  rcases le_or_gt 0 s with h0 | h0
  · rcases mem_uIcc.1 hs with h | h
    · exact hb s (mem_uIcc.2 (Or.inl ⟨h0, h.2.trans hx.2⟩))
    · have : s = 0 := le_antisymm h.2 h0
      exact hb s (this ▸ left_mem_uIcc)
  · rcases mem_uIcc.1 hs with h | h
    · exact absurd h.1 (not_le.2 h0)
    · exact ha s (mem_uIcc.2 (Or.inr ⟨hx.1.trans h.1, h0.le⟩))

/-- If the orbit of `q` stays in `Γ` up to the time `t₀`, it stays in `Γ` up to the time
`t₀ + s` exactly if the orbit of the point reached at the time `t₀` stays in `Γ` up to the
time `s`. -/
theorem add_mem_stayTimes_iff {t₀ s : ℝ} (ht₀ : t₀ ∈ stayTimes ϕ Γ q) :
    t₀ + s ∈ stayTimes ϕ Γ q ↔ s ∈ stayTimes ϕ Γ (ϕ t₀ q) := by
  constructor
  · intro h
    rw [mem_stayTimes_iff]
    intro r hr
    have h1 : t₀ + r ∈ uIcc t₀ (t₀ + s) := by
      rcases mem_uIcc.1 hr with h2 | h2
      · exact mem_uIcc.2 (Or.inl ⟨by linarith [h2.1], by linarith [h2.2]⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    have h2 := apply_mem_of_mem_stayTimes (ordConnected_stayTimes.uIcc_subset ht₀ h h1)
    rwa [add_comm, ϕ.map_add] at h2
  · intro h
    rw [mem_stayTimes_iff] at ht₀ h ⊢
    intro r hr
    rcases uIcc_subset_uIcc_union_uIcc (b := t₀) hr with h1 | h1
    · exact ht₀ r h1
    · have h2 : r - t₀ ∈ uIcc 0 s := by
        rcases mem_uIcc.1 h1 with h2 | h2
        · exact mem_uIcc.2 (Or.inl ⟨by linarith [h2.1], by linarith [h2.2]⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by linarith [h2.1], by linarith [h2.2]⟩)
      have h3 := h _ h2
      rwa [← ϕ.map_add, sub_add_cancel] at h3

/-- The piece of the orbit of `q` that is reached from `q` without leaving `Γ`. -/
def orbitPiece (ϕ : Flow ℝ X) (Γ : Set X) (q : X) : Set X :=
  (fun t => ϕ t q) '' stayTimes ϕ Γ q

/-- The piece of an orbit inside `Γ` is contained in `Γ`. -/
theorem orbitPiece_subset : orbitPiece ϕ Γ q ⊆ Γ := by
  rintro _ ⟨t, ht, rfl⟩
  exact apply_mem_of_mem_stayTimes ht

/-- A point of `Γ` belongs to the piece of its orbit inside `Γ`. -/
theorem mem_orbitPiece_self (hq : q ∈ Γ) : q ∈ orbitPiece ϕ Γ q :=
  ⟨0, zero_mem_stayTimes_iff.2 hq, ϕ.map_zero_apply q⟩

/-- The piece of an orbit inside `Γ` is connected. -/
theorem isPreconnected_orbitPiece : IsPreconnected (orbitPiece ϕ Γ q) :=
  ordConnected_stayTimes.isPreconnected.image _
    (ϕ.continuous continuous_id continuous_const).continuousOn

/-- The pieces of orbits inside `Γ` are equal or disjoint: the piece of a point of the piece of
`q` is the piece of `q`. -/
theorem orbitPiece_eq_of_mem {x : X} (hx : x ∈ orbitPiece ϕ Γ q) :
    orbitPiece ϕ Γ x = orbitPiece ϕ Γ q := by
  obtain ⟨t₀, ht₀, rfl⟩ := hx
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨t₀ + s, (add_mem_stayTimes_iff ht₀).2 hs, ?_⟩
    show ϕ (t₀ + s) q = ϕ s (ϕ t₀ q)
    rw [add_comm, ϕ.map_add]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - t₀, (add_mem_stayTimes_iff ht₀).1 (by rwa [add_sub_cancel]), ?_⟩
    show ϕ (t - t₀) (ϕ t₀ q) = ϕ t q
    rw [← ϕ.map_add, sub_add_cancel]

/-- Every point of a set that is locally an orbit piece has an open neighbourhood whose part in
the set lies in the piece of the orbit of the point. -/
theorem IsLocallyOrbit.exists_isOpen_inter_subset_orbitPiece (h : IsLocallyOrbit ϕ Γ B) {x : X}
    (hx : x ∈ Γ) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Γ ∩ U ⊆ orbitPiece ϕ Γ x := by
  by_cases hxB : x ∈ B
  · obtain ⟨σ, -, ε, hε, U, hU, hxU, hΓU, -⟩ := h.edge x hxB
    refine ⟨U, hU, hxU, fun y hy => ?_⟩
    rw [hΓU] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    refine ⟨σ * t, fun r hr => ?_, rfl⟩
    have h1 : ϕ (σ * (r * t)) x ∈ Γ ∩ U := by
      rw [hΓU]
      exact ⟨r * t, ⟨mul_nonneg hr.1 ht.1,
        lt_of_le_of_lt (mul_le_of_le_one_left ht.1 hr.2) ht.2⟩, rfl⟩
    have h2 : r * (σ * t) = σ * (r * t) := by ring
    rw [h2]
    exact h1.1
  · obtain ⟨ε, hε, U, hU, hxU, hΓU, -⟩ := h.interior x ⟨hx, hxB⟩
    refine ⟨U, hU, hxU, fun y hy => ?_⟩
    rw [hΓU] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    refine ⟨t, fun r hr => ?_, rfl⟩
    have h1 : ϕ (r * t) x ∈ Γ ∩ U := by
      rw [hΓU]
      refine ⟨r * t, ⟨?_, ?_⟩, rfl⟩
      · nlinarith [hr.1, hr.2, ht.1, ht.2]
      · nlinarith [hr.1, hr.2, ht.1, ht.2]
    exact h1.1

/-- In a set that is locally an orbit piece, the piece of the orbit of a point inside the set is
the connected component of the point in the set. -/
theorem IsLocallyOrbit.orbitPiece_eq_connectedComponentIn (h : IsLocallyOrbit ϕ Γ B)
    (hq : q ∈ Γ) : orbitPiece ϕ Γ q = connectedComponentIn Γ q := by
  refine Subset.antisymm (isPreconnected_orbitPiece.subset_connectedComponentIn
    (mem_orbitPiece_self hq) orbitPiece_subset) ?_
  choose! U hUo hxU hUsub using fun x (hx : x ∈ Γ) =>
    h.exists_isOpen_inter_subset_orbitPiece hx
  by_contra hsub
  obtain ⟨y, hyS, hyO⟩ := not_subset.1 hsub
  have hyΓ : y ∈ Γ := connectedComponentIn_subset Γ q hyS
  have hu : IsOpen (⋃ x ∈ orbitPiece ϕ Γ q, U x) :=
    isOpen_biUnion fun x hx => hUo x (orbitPiece_subset hx)
  have hv : IsOpen (⋃ x ∈ Γ \ orbitPiece ϕ Γ q, U x) := isOpen_biUnion fun x hx => hUo x hx.1
  have hcover : connectedComponentIn Γ q ⊆
      (⋃ x ∈ orbitPiece ϕ Γ q, U x) ∪ ⋃ x ∈ Γ \ orbitPiece ϕ Γ q, U x := by
    intro z hz
    have hzΓ : z ∈ Γ := connectedComponentIn_subset Γ q hz
    by_cases hzO : z ∈ orbitPiece ϕ Γ q
    · exact Or.inl (mem_biUnion hzO (hxU z hzΓ))
    · exact Or.inr (mem_biUnion (⟨hzΓ, hzO⟩ : z ∈ Γ \ orbitPiece ϕ Γ q) (hxU z hzΓ))
  obtain ⟨z, hzS, hzu, hzv⟩ := isPreconnected_connectedComponentIn _ _ hu hv hcover
    ⟨q, mem_connectedComponentIn hq, mem_biUnion (mem_orbitPiece_self hq) (hxU q hq)⟩
    ⟨y, hyS, mem_biUnion (⟨hyΓ, hyO⟩ : y ∈ Γ \ orbitPiece ϕ Γ q) (hxU y hyΓ)⟩
  have hzΓ : z ∈ Γ := connectedComponentIn_subset Γ q hzS
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzu
  obtain ⟨x', hx', hzx'⟩ := mem_iUnion₂.1 hzv
  have h1 : z ∈ orbitPiece ϕ Γ q := by
    rw [← orbitPiece_eq_of_mem hx]
    exact hUsub x (orbitPiece_subset hx) ⟨hzΓ, hzx⟩
  have h2 : z ∈ orbitPiece ϕ Γ x' := hUsub x' hx'.1 ⟨hzΓ, hzx'⟩
  have h3 : orbitPiece ϕ Γ x' = orbitPiece ϕ Γ q := by
    rw [← orbitPiece_eq_of_mem h2, orbitPiece_eq_of_mem h1]
  exact hx'.2 (h3 ▸ mem_orbitPiece_self hx'.1)

/-- The end points of a set that is locally an orbit piece belong to the set. -/
theorem IsLocallyOrbit.subset (h : IsLocallyOrbit ϕ Γ B) : B ⊆ Γ := by
  intro p hp
  obtain ⟨σ, -, ε, hε, U, -, -, hΓU, -⟩ := h.edge p hp
  have h1 : ϕ (σ * 0) p ∈ Γ ∩ U := by
    rw [hΓU]
    exact ⟨0, ⟨le_rfl, hε⟩, rfl⟩
  simpa using h1.1

/-- The orbit of an end point of a set that is locally an orbit piece leaves the set at
arbitrarily small times. -/
theorem IsLocallyOrbit.exists_notMem_of_mem_edge (h : IsLocallyOrbit ϕ Γ B) {b : X} (hb : b ∈ B)
    {δ : ℝ} (hδ : 0 < δ) : ∃ t ∈ Ioo (-δ) δ, ϕ t b ∉ Γ := by
  obtain ⟨σ, hσ, ε, hε, U, hU, hbU, hΓU, hinj⟩ := h.edge b hb
  have hcont : Continuous fun t : ℝ => ϕ t b := ϕ.continuous continuous_id continuous_const
  have hmem : (fun t : ℝ => ϕ t b) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hbU)
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hmem
  set τ : ℝ := min δ (min ε η) / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτδ : τ < δ := by
    have := min_le_left δ (min ε η)
    linarith
  have hτε : τ < ε := by
    have := (min_le_right δ (min ε η)).trans (min_le_left ε η)
    linarith
  have hτη : τ < η := by
    have := (min_le_right δ (min ε η)).trans (min_le_right ε η)
    linarith
  have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : |-(σ * τ)| = τ := by rw [abs_neg, abs_mul, habs, one_mul, abs_of_pos hτ0]
  refine ⟨-(σ * τ), abs_lt.1 (by rw [h1]; exact hτδ), fun hΓ => ?_⟩
  have h2 : ϕ (-(σ * τ)) b ∈ Γ ∩ U :=
    ⟨hΓ, hηU (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, h1]; exact hτη)⟩
  rw [hΓU] at h2
  obtain ⟨s, hs, hs'⟩ := h2
  have h3 : σ * s ∈ Ioo (-ε) ε := by
    refine abs_lt.1 ?_
    rw [abs_mul, habs, one_mul, abs_of_nonneg hs.1]
    exact hs.2
  have h4 : -(σ * τ) ∈ Ioo (-ε) ε := abs_lt.1 (by rw [h1]; exact hτε)
  have h5 : σ * s = -(σ * τ) := hinj h3 h4 hs'
  have h6 : s = -τ := by
    apply mul_left_cancel₀ hσ0
    rw [h5]
    ring
  linarith [hs.1]

/-- The periods of the point `q` under the flow `ϕ`: the times that bring `q` back to itself. -/
def periods (ϕ : Flow ℝ X) (q : X) : AddSubgroup ℝ where
  carrier := {t | ϕ t q = q}
  zero_mem' := ϕ.map_zero_apply q
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq] at ha hb ⊢
    rw [ϕ.map_add, hb, ha]
  neg_mem' := by
    intro a ha
    simp only [mem_ofPred_eq] at ha ⊢
    nth_rewrite 1 [← ha]
    rw [← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]

/-- A time is a period of `q` exactly if the flow brings `q` back to itself at that time. -/
theorem mem_periods {t : ℝ} : t ∈ periods ϕ q ↔ ϕ t q = q := Iff.rfl

/-- Two times at which the orbit of `q` passes through the same point differ by a period. -/
theorem sub_mem_periods {s t : ℝ} (h : ϕ s q = ϕ t q) : s - t ∈ periods ϕ q := by
  rw [mem_periods, sub_eq_neg_add, ϕ.map_add, h, ← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]

/-- The orbit of `q` does not change when a period is added to the time. -/
theorem apply_add_of_mem_periods {P : ℝ} (hP : P ∈ periods ϕ q) (t : ℝ) :
    ϕ (t + P) q = ϕ t q := by
  rw [ϕ.map_add, mem_periods.1 hP]

/-- Every point of an orbit with the positive period `P` is reached at a time in `[0, P)`. -/
theorem exists_mem_Ico_of_mem_periods {P : ℝ} (hP0 : 0 < P) (hP : P ∈ periods ϕ q) (t : ℝ) :
    ∃ r ∈ Ico 0 P, ϕ t q = ϕ r q := by
  refine ⟨toIcoMod hP0 0 t, by simpa using toIcoMod_mem_Ico hP0 0 t, ?_⟩
  have h1 : t = toIcoMod hP0 0 t + toIcoDiv hP0 0 t • P :=
    (toIcoMod_add_toIcoDiv_zsmul hP0 0 t).symm
  have h2 : toIcoDiv hP0 0 t • P ∈ periods ϕ q := (periods ϕ q).zsmul_mem hP _
  nth_rewrite 1 [h1]
  exact apply_add_of_mem_periods h2 _

/-- If the orbit of `q` stays in `Γ` up to a period `P`, it stays in `Γ` up to the time `-P`. -/
theorem neg_mem_stayTimes_of_mem_periods {P : ℝ} (hP : P ∈ periods ϕ q)
    (hS : P ∈ stayTimes ϕ Γ q) : -P ∈ stayTimes ϕ Γ q := by
  intro r hr
  have h1 : ϕ (r * -P) q = ϕ ((1 - r) * P) q := by
    rw [← apply_add_of_mem_periods hP (r * -P)]
    congr 1
    ring
  rw [h1]
  exact hS (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- In a set that is locally an orbit piece, every point has an open neighbourhood whose part in
the set is reached from the point along its orbit in less than a fixed time. -/
theorem IsLocallyOrbit.exists_isOpen_forall_exists_abs_lt (h : IsLocallyOrbit ϕ Γ B) {x : X}
    (hx : x ∈ Γ) : ∃ ε > 0, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ Γ ∩ U, ∃ s : ℝ, |s| < ε ∧ ϕ s x = y := by
  by_cases hxB : x ∈ B
  · obtain ⟨σ, hσ, ε, hε, U, hU, hxU, hΓU, -⟩ := h.edge x hxB
    refine ⟨ε, hε, U, hU, hxU, fun y hy => ?_⟩
    rw [hΓU] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    exact ⟨σ * t, by rw [abs_mul, habs, one_mul, abs_of_nonneg ht.1]; exact ht.2, rfl⟩
  · obtain ⟨ε, hε, U, hU, hxU, hΓU, -⟩ := h.interior x ⟨hx, hxB⟩
    refine ⟨ε, hε, U, hU, hxU, fun y hy => ?_⟩
    rw [hΓU] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨t, abs_lt.2 ht, rfl⟩

/-- In a set `Γ` that is locally an orbit piece, an orbit that stays in `Γ` at all positive
times is periodic. -/
theorem IsLocallyOrbit.exists_pos_mem_periods (h : IsLocallyOrbit ϕ Γ B)
    (hq : ∀ t : ℝ, 0 ≤ t → ϕ t q ∈ Γ) : ∃ P > 0, P ∈ periods ϕ q := by
  obtain ⟨x, hxΓ, hx⟩ := h.isCompact.exists_mapClusterPt_of_frequently (l := atTop)
    (f := fun t : ℝ => ϕ t q) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hq t ht).frequently
  obtain ⟨ε, hε, U, hU, hxU, hbox⟩ := h.exists_isOpen_forall_exists_abs_lt hxΓ
  have hfreq := frequently_atTop.1 (mapClusterPt_iff_frequently.1 hx U (hU.mem_nhds hxU))
  obtain ⟨t₁, ht₁, ht₁U⟩ := hfreq 0
  obtain ⟨t₂, ht₂, ht₂U⟩ := hfreq (t₁ + 2 * ε)
  obtain ⟨s₁, hs₁, hs₁'⟩ := hbox _ ⟨hq t₁ ht₁, ht₁U⟩
  obtain ⟨s₂, hs₂, hs₂'⟩ := hbox _ ⟨hq t₂ (by linarith), ht₂U⟩
  have key : ∀ t s : ℝ, ϕ s x = ϕ t q → ϕ (t - s) q = x := by
    intro t s hts
    rw [sub_eq_neg_add, ϕ.map_add, ← hts, ← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]
  have h1 := key t₁ s₁ hs₁'
  have h2 := key t₂ s₂ hs₂'
  refine ⟨(t₂ - s₂) - (t₁ - s₁), ?_, sub_mem_periods (h2.trans h1.symm)⟩
  have := abs_lt.1 hs₁
  have := abs_lt.1 hs₂
  linarith

/-- In a set `Γ` that is locally an orbit piece, if the orbit of `q` stays in `Γ` up to the
time `t` and is not at an end point then, it stays in `Γ` up to a later time. -/
theorem IsLocallyOrbit.exists_gt_mem_stayTimes (h : IsLocallyOrbit ϕ Γ B) {t : ℝ}
    (ht : t ∈ stayTimes ϕ Γ q) (hB : ϕ t q ∉ B) : ∃ t' > t, t' ∈ stayTimes ϕ Γ q := by
  obtain ⟨ε, hε, U, -, -, hΓU, -⟩ := h.interior (ϕ t q) ⟨apply_mem_of_mem_stayTimes ht, hB⟩
  refine ⟨t + ε / 2, by linarith, (add_mem_stayTimes_iff ht).2 fun r hr => ?_⟩
  have h1 : ϕ (r * (ε / 2)) (ϕ t q) ∈ Γ ∩ U := by
    rw [hΓU]
    refine ⟨r * (ε / 2), ⟨?_, ?_⟩, rfl⟩
    · nlinarith [hr.1, hr.2]
    · nlinarith [hr.1, hr.2]
  exact h1.1

/-- A set that is locally an orbit piece of a flow is locally an orbit piece of the reversed
flow, with the same end points. -/
theorem IsLocallyOrbit.reverse (h : IsLocallyOrbit ϕ Γ B) : IsLocallyOrbit ϕ.reverse Γ B := by
  refine ⟨h.isCompact, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨ε, hε, U, hU, hpU, hΓU, hinj⟩ := h.interior p hp
    refine ⟨ε, hε, U, hU, hpU, ?_, ?_⟩
    · rw [hΓU]
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [reverse_apply]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [reverse_apply]⟩
    · intro s hs t ht hst
      simp only [reverse_apply] at hst
      have := hinj (x₁ := -s) (x₂ := -t) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ hst
      linarith
  · obtain ⟨σ, hσ, ε, hε, U, hU, hpU, hΓU, hinj⟩ := h.edge p hp
    refine ⟨-σ, by rcases hσ with rfl | rfl <;> simp, ε, hε, U, hU, hpU, ?_, ?_⟩
    · rw [hΓU]
      refine image_congr fun t _ => ?_
      simp [reverse_apply]
    · intro s hs t ht hst
      simp only [reverse_apply] at hst
      have := hinj (x₁ := -s) (x₂ := -t) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ hst
      linarith

variable [T2Space X]

/-- The arc of an end point whose orbit enters the set forwards in time: the component of the
end point `q` is an injective orbit segment from `q` to another end point, with no end point in
between. -/
theorem IsLocallyOrbit.exists_arc_of_forward (h : IsLocallyOrbit ϕ Γ B) {ε : ℝ} (hε : 0 < ε)
    {U : Set X} (hU : IsOpen U) (hqU : q ∈ U)
    (hΓU : Γ ∩ U = (fun t => ϕ t q) '' Ico 0 ε) (hinj : InjOn (fun t => ϕ t q) (Ioo (-ε) ε)) :
    ∃ T > 0, ϕ T q ∈ B ∧ InjOn (fun t => ϕ t q) (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, ϕ t q ∉ B) ∧
      (fun t => ϕ t q) '' Icc 0 T = connectedComponentIn Γ q := by
  have hΓcl : IsClosed Γ := h.isCompact.isClosed
  have hcont : Continuous fun t : ℝ => ϕ t q := ϕ.continuous continuous_id continuous_const
  -- the orbit is in the set for the times in `[0, ε)`
  have hfwd : ∀ s ∈ Ico 0 ε, s ∈ stayTimes ϕ Γ q := by
    intro s hs r hr
    have h1 : ϕ (r * s) q ∈ Γ ∩ U := by
      rw [hΓU]
      exact ⟨r * s, ⟨mul_nonneg hr.1 hs.1,
        lt_of_le_of_lt (mul_le_of_le_one_left hs.1 hr.2) hs.2⟩, rfl⟩
    exact h1.1
  have h0 : (0 : ℝ) ∈ stayTimes ϕ Γ q := hfwd 0 ⟨le_rfl, hε⟩
  -- the orbit leaves the set at once backwards in time
  have hneg : ∀ t ∈ stayTimes ϕ Γ q, 0 ≤ t := by
    intro t ht
    by_contra htneg
    rw [not_le] at htneg
    have hmem : (fun t : ℝ => ϕ t q) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hqU)
    obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hmem
    set τ : ℝ := min (-t) (min ε η) / 2 with hτ
    have hτ0 : 0 < τ := by
      have : 0 < -t := by linarith
      positivity
    have hτt : τ < -t := by
      have := min_le_left (-t) (min ε η)
      linarith
    have hτε : τ < ε := by
      have := (min_le_right (-t) (min ε η)).trans (min_le_left ε η)
      linarith
    have hτη : τ < η := by
      have := (min_le_right (-t) (min ε η)).trans (min_le_right ε η)
      linarith
    have h1 : ϕ (-τ) q ∈ Γ :=
      mem_stayTimes_iff.1 ht (-τ) (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
    have h2 : ϕ (-τ) q ∈ Γ ∩ U :=
      ⟨h1, hηU (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hτ0]
                   exact hτη)⟩
    rw [hΓU] at h2
    obtain ⟨s, hs, hs'⟩ := h2
    have h3 : s = -τ := hinj ⟨by linarith [hs.1], hs.2⟩ ⟨by linarith, by linarith⟩ hs'
    linarith [hs.1]
  -- so the orbit stays in the set up to a last time `T` only
  have hbdd : BddAbove (stayTimes ϕ Γ q) := by
    by_contra hnb
    have hall : ∀ t : ℝ, 0 ≤ t → t ∈ stayTimes ϕ Γ q := by
      intro t ht
      obtain ⟨t', ht', htt'⟩ := not_bddAbove_iff.1 hnb t
      exact ordConnected_stayTimes.out h0 ht' ⟨ht, htt'.le⟩
    obtain ⟨P, hP0, hP⟩ := h.exists_pos_mem_periods
      fun t ht => apply_mem_of_mem_stayTimes (hall t ht)
    have := hneg _ (neg_mem_stayTimes_of_mem_periods hP (hall P hP0.le))
    linarith
  have hne : (stayTimes ϕ Γ q).Nonempty := ⟨0, h0⟩
  set T : ℝ := sSup (stayTimes ϕ Γ q) with hT
  have hTmem : T ∈ stayTimes ϕ Γ q := (isClosed_stayTimes hΓcl).csSup_mem hne hbdd
  have hTpos : 0 < T := by
    have := le_csSup hbdd (hfwd (ε / 2) ⟨by linarith, by linarith⟩)
    linarith
  have hS : stayTimes ϕ Γ q = Icc 0 T :=
    Subset.antisymm (fun t ht => ⟨hneg t ht, le_csSup hbdd ht⟩)
      (fun t ht => ordConnected_stayTimes.out h0 hTmem ht)
  have hqΓ : q ∈ Γ := zero_mem_stayTimes_iff.1 h0
  refine ⟨T, hTpos, ?_, ?_, ?_, ?_⟩
  · by_contra hTB
    obtain ⟨t', ht', ht'S⟩ := h.exists_gt_mem_stayTimes hTmem hTB
    have := le_csSup hbdd ht'S
    linarith
  · have key : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ϕ s q ≠ ϕ t q := by
      intro s hs t ht hst heq
      have hP : t - s ∈ periods ϕ q := sub_mem_periods heq.symm
      have hPS : t - s ∈ stayTimes ϕ Γ q := by
        rw [hS]
        exact ⟨by linarith, by linarith [hs.1, ht.2]⟩
      have := hneg _ (neg_mem_stayTimes_of_mem_periods hP hPS)
      linarith
    intro s hs t ht heq
    rcases lt_trichotomy s t with hlt | heq' | hlt
    · exact absurd heq (key s hs t ht hlt)
    · exact heq'
    · exact absurd heq.symm (key t ht s hs hlt)
  · intro t ht htB
    obtain ⟨s, hs, hsΓ⟩ := h.exists_notMem_of_mem_edge htB
      (δ := min t (T - t)) (lt_min ht.1 (by linarith [ht.2]))
    apply hsΓ
    rw [← ϕ.map_add]
    apply apply_mem_of_mem_stayTimes
    rw [hS]
    have h1 := min_le_left t (T - t)
    have h2 := min_le_right t (T - t)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [← h.orbitPiece_eq_connectedComponentIn hqΓ, orbitPiece, hS]

/-- **The arcs of a set that is locally an orbit piece.**  The connected component of an end
point `q` is an injective orbit segment that starts at `q`, runs forwards (`σ = 1`) or backwards
(`σ = -1`) in time, and ends at another end point, with no end point in between. -/
theorem IsLocallyOrbit.exists_arc (h : IsLocallyOrbit ϕ Γ B) (hq : q ∈ B) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ T > 0, ϕ (σ * T) q ∈ B ∧
      InjOn (fun t => ϕ (σ * t) q) (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, ϕ (σ * t) q ∉ B) ∧
      (fun t => ϕ (σ * t) q) '' Icc 0 T = connectedComponentIn Γ q := by
  obtain ⟨σ, hσ, ε, hε, U, hU, hqU, hΓU, hinj⟩ := h.edge q hq
  refine ⟨σ, hσ, ?_⟩
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hΓU ⊢
    exact h.exists_arc_of_forward hε hU hqU hΓU hinj
  · have hΓU' : Γ ∩ U = (fun t => ϕ.reverse t q) '' Ico 0 ε := by
      rw [hΓU]
      exact image_congr fun t _ => by simp [reverse_apply]
    have hinj' : InjOn (fun t => ϕ.reverse t q) (Ioo (-ε) ε) := by
      intro s hs t ht hst
      simp only [reverse_apply] at hst
      have := hinj (x₁ := -s) (x₂ := -t) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ hst
      linarith
    simpa [reverse_apply] using h.reverse.exists_arc_of_forward hε hU hqU hΓU' hinj'

/-- **The circles of a set that is locally an orbit piece.**  A connected component without end
points is a periodic orbit: the orbit of a point `q` of the component returns to `q` after a
time `T > 0`, passes twice through the same point only at times that differ by a multiple of
`T`, and is the whole component. -/
theorem IsLocallyOrbit.exists_period (h : IsLocallyOrbit ϕ Γ B) (hq : q ∈ Γ)
    (hqB : Disjoint (connectedComponentIn Γ q) B) :
    ∃ T > 0, ϕ T q = q ∧ (∀ s t : ℝ, ϕ s q = ϕ t q → ∃ m : ℤ, s - t = m * T) ∧
      range (fun t => ϕ t q) = connectedComponentIn Γ q := by
  have hΓcl : IsClosed Γ := h.isCompact.isClosed
  have hO := h.orbitPiece_eq_connectedComponentIn hq
  have h0 : (0 : ℝ) ∈ stayTimes ϕ Γ q := zero_mem_stayTimes_iff.2 hq
  -- the orbit never leaves the set forwards in time
  have hnb : ¬ BddAbove (stayTimes ϕ Γ q) := by
    intro hbdd
    have hTmem : sSup (stayTimes ϕ Γ q) ∈ stayTimes ϕ Γ q :=
      (isClosed_stayTimes hΓcl).csSup_mem ⟨0, h0⟩ hbdd
    have hTB : ϕ (sSup (stayTimes ϕ Γ q)) q ∉ B := fun hB =>
      Set.disjoint_left.1 hqB (hO ▸ ⟨_, hTmem, rfl⟩) hB
    obtain ⟨t', ht', ht'S⟩ := h.exists_gt_mem_stayTimes hTmem hTB
    have := le_csSup hbdd ht'S
    linarith
  have hall : ∀ t : ℝ, 0 ≤ t → t ∈ stayTimes ϕ Γ q := by
    intro t ht
    obtain ⟨t', ht', htt'⟩ := not_bddAbove_iff.1 hnb t
    exact ordConnected_stayTimes.out h0 ht' ⟨ht, htt'.le⟩
  -- so it is periodic, and the whole orbit is in the set
  obtain ⟨P, hP0, hP⟩ := h.exists_pos_mem_periods
    fun t ht => apply_mem_of_mem_stayTimes (hall t ht)
  have huniv : stayTimes ϕ Γ q = univ := by
    refine eq_univ_of_forall fun t r _ => ?_
    obtain ⟨r', hr', hrr'⟩ := exists_mem_Ico_of_mem_periods hP0 hP (r * t)
    rw [hrr']
    exact apply_mem_of_mem_stayTimes (hall r' hr'.1)
  -- the periods are the multiples of one of them
  have hqB' : q ∉ B := fun hB => Set.disjoint_left.1 hqB (mem_connectedComponentIn hq) hB
  obtain ⟨ε, hε, U, -, -, -, hinj⟩ := h.interior q ⟨hq, hqB'⟩
  have hnd : ¬ Dense (periods ϕ q : Set ℝ) := by
    intro hd
    obtain ⟨g, hgP, hg⟩ := hd.exists_mem_open isOpen_Ioo (⟨ε / 2, by linarith, by linarith⟩ :
      (Ioo (0 : ℝ) ε).Nonempty)
    have h1 : ϕ g q = ϕ 0 q := by rw [mem_periods.1 hgP, ϕ.map_zero_apply]
    have := hinj ⟨by linarith [hg.1], hg.2⟩ ⟨by linarith, hε⟩ h1
    linarith [hg.1]
  obtain ⟨a, ha⟩ := (AddSubgroup.dense_or_cyclic (periods ϕ q)).resolve_left hnd
  have haP : a ∈ periods ϕ q := by
    rw [ha]
    exact AddSubgroup.subset_closure (mem_singleton a)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [ha] at hP
    obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.1 hP
    simp at hn
    linarith
  refine ⟨|a|, abs_pos.2 ha0, ?_, ?_, ?_⟩
  · rcases abs_choice a with h1 | h1
    · rw [h1]
      exact haP
    · rw [h1]
      exact (periods ϕ q).neg_mem haP
  · intro s t hst
    have h1 := sub_mem_periods hst
    rw [ha] at h1
    obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.1 h1
    rcases abs_choice a with h2 | h2
    · exact ⟨n, by rw [h2, ← hn]; simp⟩
    · exact ⟨-n, by rw [h2, ← hn]; simp⟩
  · rw [← hO, orbitPiece, huniv, image_univ]

end Flow
