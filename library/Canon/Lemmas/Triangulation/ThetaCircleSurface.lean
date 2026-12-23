/-
The tori of the theta graph times the circle, their loops and their fundamental cycles.
-/
import Canon.Lemmas.Triangulation.ThetaCircleTwist
import Canon.Lemmas.Triangulation.PolygonLoop

/-!
# The three tori in the theta graph times the circle

The three circuits of the theta graph give three tori.  Each is a subcomplex; the axis of the
character that is trivial on it gives a parallel section over it.

* `ThetaCircle.surface`: the tori.
* `ThetaCircle.circuit`: the circuit of each torus at level zero.
* `ThetaCircle.cycleSign`: a fundamental cycle of each torus.
-/

noncomputable section

open Set
open scoped unitInterval

namespace ThetaCircle

/-- The three tori. -/
def surface : Fin 3 → Set Space :=
  ![{p | weight 3 p = 0}, {p | weight 2 p = 0}, {p | weight 0 p * weight 1 p = 0}]

/-- The faces in the tori. -/
abbrev InSurface (c : Fin 3) (s : Finset (Fin 12)) : Prop :=
  (c = 0 → ∀ v ∈ s, (v : ℕ) / 3 ≠ 3) ∧ (c = 1 → ∀ v ∈ s, (v : ℕ) / 3 ≠ 2) ∧
    (c = 2 → ¬((∃ v ∈ s, (v : ℕ) / 3 = 0) ∧ ∃ v ∈ s, (v : ℕ) / 3 = 1))

theorem weight_pos {k : ℕ} {p : Space} {v : Fin 12} (hv : (v : ℕ) / 3 = k)
    (hp : 0 < (p : Fin 12 → ℝ) v) : 0 < weight k p := by
  refine Finset.sum_pos' (fun w _ => mul_nonneg (by unfold atMiddle; split_ifs <;> norm_num)
    ((complex.realization_subset_stdSimplex p.2).1 w)) ⟨v, Finset.mem_univ _, ?_⟩
  simp [atMiddle, hv, hp]

/-- A closed face lies in a torus exactly when its vertices allow it. -/
theorem carrier_subset_iff (c : Fin 3) {s : Finset (Fin 12)}
    (hs : s ∈ triangulation.complex.faces) :
    triangulation.toHomeomorph ''
        {p | (p : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace s} ⊆ surface c ↔
      InSurface c s := by
  constructor
  · intro h
    set p : Fin 12 → ℝ := fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0 with hp
    have hne : s.Nonempty := hs.1
    have hc : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
    have hmem : p ∈ AbstractSimplicialComplex.closedFace s := by
      refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩
      · simp only [hp]
        split_ifs <;> positivity
      · simp [hp, Finset.sum_ite_mem, hc.ne']
    have hq := h ⟨⟨p, complex.closedFace_subset_realization hs hmem⟩, hmem, rfl⟩
    have hw : ∀ v ∈ s, 0 < weight ((v : ℕ) / 3) p := fun v hv =>
      weight_pos (p := ⟨p, complex.closedFace_subset_realization hs hmem⟩) rfl
        (by simp [hp, hv, hc])
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · intro v hv e
      have h0 : weight 3 p = 0 := hq
      have h1 := hw v hv
      rw [e] at h1
      exact h1.ne' h0
    · intro v hv e
      have h0 : weight 2 p = 0 := hq
      have h1 := hw v hv
      rw [e] at h1
      exact h1.ne' h0
    · rintro ⟨⟨v, hv, e⟩, w, hw', e'⟩
      have h0 : weight 0 p * weight 1 p = 0 := hq
      have h1 := hw v hv
      have h2 := hw w hw'
      rw [e] at h1
      rw [e'] at h2
      exact (mul_pos h1 h2).ne' h0
  · rintro h _ ⟨p, hp, rfl⟩
    fin_cases c
    · exact weight_eq_zero hp (h.1 rfl)
    · exact weight_eq_zero hp (h.2.1 rfl)
    · show weight 0 (p : Fin 12 → ℝ) * weight 1 (p : Fin 12 → ℝ) = 0
      by_cases h0 : ∃ v ∈ s, (v : ℕ) / 3 = 0
      · exact mul_eq_zero_of_right _ (weight_eq_zero hp fun v hv e => h.2.2 rfl ⟨h0, v, hv, e⟩)
      · exact mul_eq_zero_of_left (weight_eq_zero hp fun v hv e => h0 ⟨v, hv, e⟩) _

/-- The tori are subcomplexes. -/
theorem exists_face_subset_surface (c : Fin 3) {x : Space} (hx : x ∈ surface c) :
    ∃ s ∈ triangulation.complex.faces, InSurface c s ∧
      (x : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace s := by
  classical
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
  set s := t.filter fun v => (x : Fin 12 → ℝ) v ≠ 0 with hsdef
  have hsum : ∑ v ∈ t, (x : Fin 12 → ℝ) v = 1 := by
    rw [← hxt.1.2]
    exact Finset.sum_subset (Finset.subset_univ t) fun v _ hv => hxt.2 v hv
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, hsdef, Finset.filter_eq_empty_iff] at h
    rw [Finset.sum_eq_zero fun v hv => not_not.1 (h hv)] at hsum
    exact zero_ne_one hsum
  refine ⟨s, (triangulation.complex.isRelLowerSet_faces ht).2 (Finset.filter_subset _ _) hne, ?_,
    ⟨hxt.1, fun v hv => ?_⟩⟩
  · have hpos : ∀ v ∈ s, 0 < weight ((v : ℕ) / 3) x := fun v hv =>
      weight_pos rfl (lt_of_le_of_ne (hxt.1.1 v) (Finset.mem_filter.1 hv).2.symm)
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · intro v hv e
      have h1 := hpos v hv
      rw [e] at h1
      exact h1.ne' hx
    · intro v hv e
      have h1 := hpos v hv
      rw [e] at h1
      exact h1.ne' hx
    · rintro ⟨⟨v, hv, e⟩, w, hw, e'⟩
      have h1 := hpos v hv
      have h2 := hpos w hw
      rw [e] at h1
      rw [e'] at h2
      exact (mul_pos h1 h2).ne' hx
  · by_contra hne'
    exact hv (Finset.mem_filter.2 ⟨by_contra fun h => hne' (hxt.2 v h), hne'⟩)

/-- One less than the number of edges of each circuit. -/
def circuitLength : Fin 3 → ℕ :=
  ![2, 2, 3]

/-- The vertices of each circuit at level zero. -/
def circuit (c : Fin 3) (k : Fin (circuitLength c + 1)) : Fin 12 :=
  ((![[0, 3, 6], [0, 3, 9], [0, 6, 3, 9]] : Fin 3 → List (Fin 12)) c).getD k 0

theorem circuit_edge : ∀ c k, IsFace {circuit c k, circuit c (k + 1)} ∧
    InSurface c {circuit c k, circuit c (k + 1)} := by
  decide +kernel

/-- The sign of the section over each torus before the change of phase. -/
def sectionSign (c : Fin 3) (v : Fin 12) : ℤ :=
  if c = 2 ∧ (v : ℕ) / 3 = 1 then -1 else 1

theorem sectionSign_mul (c : Fin 3) (v : Fin 12) : sectionSign c v * sectionSign c v = 1 := by
  unfold sectionSign
  split_ifs <;> norm_num

set_option synthInstance.maxSize 1024 in
theorem sectionSign_parallel : ∀ w v c, IsFace {v, w} → InSurface c {v, w} →
    Certificate.edgeSign c v w * sectionSign c v = sectionSign c w := by
  decide +kernel

/-- The coefficient of the circuit at an edge. -/
theorem loopCycle_eq : ∀ c i, Certificate.loopCycle c i =
    ∑ k, if Certificate.edges i = {circuit c k, circuit c (k + 1)} then
      (if circuit c k < circuit c (k + 1) then 1 else -1) *
        sectionSign c (Certificate.least (Certificate.edges i))
    else 0 := by
  decide +kernel

/-- The signs of the fundamental cycle. -/
def cycleSign (c : Fin 3) (i : Fin 30) : ℤ :=
  Certificate.torusCycle c i * sectionSign c (Certificate.least (Certificate.triangles i))

set_option synthInstance.maxSize 1024 in
theorem cycleSign_support : ∀ i c,
    (InSurface c (Certificate.triangles i) → cycleSign c i = 1 ∨ cycleSign c i = -1) ∧
      (¬InSurface c (Certificate.triangles i) → cycleSign c i = 0) := by
  decide +kernel

/-- All vertices are adjacent to the vertex `0`. -/
theorem isFace_base : ∀ v : Fin 12, IsFace {0, v} := by
  decide +kernel

/-- Every point is joined to the base vertex. -/
theorem joined_base (x : Space) : Joined base x := by
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
  obtain ⟨v, hv⟩ : t.Nonempty := ht.1
  have hmem : ∀ s : I, (1 - (s : ℝ)) • (complex.vertex v : Fin 12 → ℝ) +
      (s : ℝ) • (x : Fin 12 → ℝ) ∈ complex.stdRealization := fun s => by
    refine complex.closedFace_subset_realization ht ?_
    rw [AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.convex_closedFace t
      (AbstractSimplicialComplex.single_mem_closedFace hv) hxt (sub_nonneg.2 s.2.2) s.2.1
      (sub_add_cancel _ _)
  exact Joined.trans (y := complex.vertex v) ⟨triangulation.edgePath (isFace_base v)⟩
    ⟨complex.linePath (complex.vertex v) x hmem⟩

/-- A point of an edge of a circuit lies in its torus. -/
theorem mem_surface_of_mem_edge (c : Fin 3) (k : Fin (circuitLength c + 1)) {p : Space}
    (hp : (p : Fin 12 → ℝ) ∈
      AbstractSimplicialComplex.closedFace {circuit c k, circuit c (k + 1)}) : p ∈ surface c :=
  (carrier_subset_iff c (circuit_edge c k).1).2 (circuit_edge c k).2 ⟨p, hp, rfl⟩

/-- Each circuit has a loop. -/
theorem exists_circuitLoop (c : Fin 3) :
    ∃ l : C(Circle, Space), (∀ (k : Fin (circuitLength c + 1)) (s : I),
        l (Circle.exp (2 * Real.pi * (((k : ℝ) + s) / (circuitLength c + 1)))) =
          triangulation.edgePath (circuit_edge c k).1 s) ∧
      ∀ θ, ∃ k, (l θ : Fin 12 → ℝ) ∈
        AbstractSimplicialComplex.closedFace {circuit c k, circuit c (k + 1)} := by
  obtain ⟨l, hl, hl'⟩ := triangulation.exists_polygonLoop (circuit c) fun k => (circuit_edge c k).1
  refine ⟨l, hl, fun θ => ?_⟩
  obtain ⟨k, s, e⟩ := hl' θ
  refine ⟨k, ?_⟩
  rw [e]
  show (1 - (s : ℝ)) • (complex.vertex (circuit c k) : Fin 12 → ℝ) +
    (s : ℝ) • (complex.vertex (circuit c (k + 1)) : Fin 12 → ℝ) ∈
      AbstractSimplicialComplex.closedFace {circuit c k, circuit c (k + 1)}
  rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
  exact AbstractSimplicialComplex.convex_closedFace _
    (AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self _ _))
    (AbstractSimplicialComplex.single_mem_closedFace
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)

end ThetaCircle

end
