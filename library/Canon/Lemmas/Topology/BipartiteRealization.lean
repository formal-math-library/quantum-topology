import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.UnitInterval

/-!
# The space of a finite bipartite graph

For a relation `r` between two finite types the graph with the edges `r` is realised in the
standard simplex on both types: the points are weights carried by a vertex or by the two ends of
an edge. A part is given by a set of vertices.

* `BipartiteRealization.carrier`: the space of the part on the vertices `S`.
* `BipartiteRealization.edgePoint`, `BipartiteRealization.exists_eq`: its points.
* `BipartiteRealization.continuous_dom`: maps out of it are continuous when they are so on each
  vertex and edge, also with a parameter.
-/

open Set Topology unitInterval

namespace BipartiteRealization

variable {α β : Type*} [Fintype α] [Fintype β] (r : α → β → Prop) (S : Set (α ⊕ β))

/-- The weights carried by a vertex or an edge of the part on `S`. -/
def carrier : Set (α ⊕ β → ℝ) :=
  {z | z ∈ stdSimplex ℝ (α ⊕ β) ∧ (∀ a a', z (.inl a) ≠ 0 → z (.inl a') ≠ 0 → a = a') ∧
    (∀ b b', z (.inr b) ≠ 0 → z (.inr b') ≠ 0 → b = b') ∧
    (∀ a b, z (.inl a) ≠ 0 → z (.inr b) ≠ 0 → r a b) ∧ ∀ v, z v ≠ 0 → v ∈ S}

/-- A part of a graph is compact. -/
theorem isCompact_carrier : IsCompact (carrier r S) := by
  refine (isCompact_stdSimplex ℝ (α ⊕ β)).of_isClosed_subset ?_ fun z hz => hz.1
  have hzero : ∀ v : α ⊕ β, IsClosed {z : α ⊕ β → ℝ | z v = 0} := fun v =>
    isClosed_eq (continuous_apply v) continuous_const
  have h2 : ∀ (u v : α ⊕ β) (P : Prop),
      IsClosed {z : α ⊕ β → ℝ | z u ≠ 0 → z v ≠ 0 → P} := fun u v P => by
    by_cases hP : P
    · simp [hP]
    · convert (hzero u).union (hzero v) using 1
      ext z; simp [hP]; tauto
  simp only [carrier, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_stdSimplex ℝ (α ⊕ β)).inter (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun a => isClosed_iInter fun a' => by simpa [Set.ofPred_forall] using h2 _ _ _
  · exact isClosed_iInter fun a => isClosed_iInter fun a' => by simpa [Set.ofPred_forall] using h2 _ _ _
  · exact isClosed_iInter fun a => isClosed_iInter fun a' => by simpa [Set.ofPred_forall] using h2 _ _ _
  · refine isClosed_iInter fun v => ?_
    by_cases hv : v ∈ S
    · simp [hv]
    · simpa [hv] using hzero v

instance : CompactSpace (carrier r S) := isCompact_iff_compactSpace.1 (isCompact_carrier r S)

open Classical in
/-- The point of a vertex. -/
noncomputable def vertexPoint (v : α ⊕ β) : α ⊕ β → ℝ := Pi.single v 1

open Classical in
/-- The point at `t` of the edge from `a` to `b`. -/
noncomputable def edgePoint (a : α) (b : β) (t : I) : α ⊕ β → ℝ :=
  Pi.single (.inl a) (1 - (t : ℝ)) + Pi.single (.inr b) (t : ℝ)

omit [Fintype α] [Fintype β] in
/-- The point of an edge varies continuously. -/
theorem continuous_edgePoint (a : α) (b : β) : Continuous (edgePoint a b) := by
  classical
  unfold edgePoint
  refine continuous_pi fun v => ?_
  rcases v with v | v
  · by_cases h : v = a
    · subst h; simp only [Pi.add_apply, Pi.single_eq_same]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne, add_zero]
      fun_prop
    · simp [h, continuous_const]
  · by_cases h : v = b
    · subst h; simp only [Pi.add_apply, Pi.single_eq_same]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne, zero_add]
      fun_prop
    · simp [h, continuous_const]

/-- A vertex of the part is a point of it. -/
theorem vertexPoint_mem {v : α ⊕ β} (hv : v ∈ S) : vertexPoint v ∈ carrier r S := by
  classical
  have h : ∀ u, vertexPoint v u ≠ 0 → u = v := fun u hu => by
    by_contra hne; simp [vertexPoint, hne] at hu
  exact ⟨single_mem_stdSimplex ℝ v,
    fun a a' ha ha' => Sum.inl_injective ((h _ ha).trans (h _ ha').symm),
    fun b b' hb hb' => Sum.inr_injective ((h _ hb).trans (h _ hb').symm),
    fun a b ha hb => absurd ((h _ ha).trans (h _ hb).symm) Sum.inl_ne_inr,
    fun u hu => h u hu ▸ hv⟩

/-- An edge of the part lies in it. -/
theorem edgePoint_mem {a : α} {b : β} (h : r a b) (ha : .inl a ∈ S) (hb : .inr b ∈ S) (t : I) :
    edgePoint a b t ∈ carrier r S := by
  classical
  have hsupp : ∀ u, edgePoint a b t u ≠ 0 → u = .inl a ∨ u = .inr b := fun u hu => by
    by_contra hne
    rw [not_or] at hne
    simp [edgePoint, hne.1, hne.2] at hu
  refine ⟨⟨fun u => add_nonneg ?_ ?_, ?_⟩, fun x y hx hy => ?_, fun x y hx hy => ?_,
    fun x y hx hy => ?_, fun u hu => ?_⟩
  · by_cases hu : u = .inl a <;> simp [hu, t.2.2]
  · by_cases hu : u = .inr b <;> simp [hu, unitInterval.nonneg]
  · simp [edgePoint, Finset.sum_add_distrib]
  · rcases hsupp _ hx with h1 | h1 <;> rcases hsupp _ hy with h2 | h2 <;> simp at h1 h2
    rw [h1, h2]
  · rcases hsupp _ hx with h1 | h1 <;> rcases hsupp _ hy with h2 | h2 <;> simp at h1 h2
    rw [h1, h2]
  · rcases hsupp _ hx with h1 | h1 <;> rcases hsupp _ hy with h2 | h2 <;> simp at h1 h2
    rw [h1, h2]; exact h
  · rcases hsupp _ hu with rfl | rfl <;> assumption

/-- Every point is a vertex or lies on an edge. -/
theorem exists_eq {z : α ⊕ β → ℝ} (hz : z ∈ carrier r S) :
    (∃ v ∈ S, z = vertexPoint v) ∨
      ∃ a b t, r a b ∧ .inl a ∈ S ∧ .inr b ∈ S ∧ z = edgePoint a b t := by
  classical
  obtain ⟨⟨hnn, hsum⟩, hA, hB, hR, hS⟩ := hz
  obtain ⟨v, hv⟩ : ∃ v, z v ≠ 0 := by
    by_contra h; simp only [not_exists, not_not] at h; simp [h] at hsum
  by_cases hboth : ∃ a b, z (.inl a) ≠ 0 ∧ z (.inr b) ≠ 0
  · obtain ⟨a, b, ha, hb⟩ := hboth
    right
    have hout : ∀ u, u ≠ .inl a → u ≠ .inr b → z u = 0 := fun u h1 h2 => by
      by_contra hu
      rcases u with u | u
      · exact h1 (congrArg _ (hA u a hu ha))
      · exact h2 (congrArg _ (hB u b hu hb))
    have htot : z (.inl a) + z (.inr b) = 1 := by
      rw [← hsum, ← Finset.sum_pair Sum.inl_ne_inr]
      exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        exact hout u hu.1 hu.2
    refine ⟨a, b, ⟨z (.inr b), hnn _, by linarith [hnn (.inl a)]⟩, hR a b ha hb, hS _ ha, hS _ hb,
      funext fun u => ?_⟩
    by_cases h1 : u = .inl a
    · subst h1; simp [edgePoint]; linarith
    by_cases h2 : u = .inr b
    · subst h2; simp [edgePoint]
    simp [edgePoint, h1, h2, hout u h1 h2]
  · left
    have hout : ∀ u, u ≠ v → z u = 0 := fun u h1 => by
      by_contra hu
      rcases u with u | u <;> rcases v with w | w
      · exact h1 (congrArg _ (hA u w hu hv))
      · exact hboth ⟨u, w, hu, hv⟩
      · exact hboth ⟨w, u, hv, hu⟩
      · exact h1 (congrArg _ (hB u w hu hv))
    refine ⟨v, hS v hv, funext fun u => ?_⟩
    by_cases h : u = v
    · subst h
      rw [vertexPoint, Pi.single_eq_same, ← hsum,
        Finset.sum_eq_single_of_mem u (Finset.mem_univ u) fun w _ hw => hout w hw]
    · simp [vertexPoint, h, hout u h]

/-- **Maps out of a part of a graph**, with a parameter: continuity on each vertex and edge is
enough. -/
theorem continuous_dom {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Y]
    [T2Space Y] {f : Y × carrier r S → Z}
    (hv : ∀ v (hv : v ∈ S), Continuous fun y => f (y, ⟨vertexPoint v, vertexPoint_mem r S hv⟩))
    (he : ∀ a b (h : r a b) (ha : .inl a ∈ S) (hb : .inr b ∈ S), Continuous fun p : Y × I =>
      f (p.1, ⟨edgePoint a b p.2, edgePoint_mem r S h ha hb p.2⟩)) :
    Continuous f := by
  let V := {v : α ⊕ β // v ∈ S}
  let E := {p : α × β // r p.1 p.2 ∧ .inl p.1 ∈ S ∧ .inr p.2 ∈ S}
  let q : (Σ _ : V, Y) ⊕ (Σ _ : E, Y × I) → Y × carrier r S :=
    Sum.elim (fun p => (p.2, ⟨vertexPoint p.1.1, vertexPoint_mem r S p.1.2⟩))
      fun p => (p.2.1, ⟨edgePoint p.1.1.1 p.1.1.2 p.2.2,
        edgePoint_mem r S p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.2⟩)
  have hq : Continuous q := by
    refine continuous_sum_dom.2 ⟨continuous_sigma fun v => ?_, continuous_sigma fun e => ?_⟩
    · exact (continuous_id.prodMk (continuous_const
        (y := (⟨vertexPoint v.1, vertexPoint_mem r S v.2⟩ : carrier r S)))).congr fun _ => rfl
    · exact (continuous_fst.prodMk (((continuous_edgePoint e.1.1 e.1.2).comp
        continuous_snd).subtype_mk fun p => edgePoint_mem r S e.2.1 e.2.2.1 e.2.2.2 p.2)).congr
          fun _ => rfl
  have hsurj : Function.Surjective q := by
    rintro ⟨y, z, hz⟩
    rcases exists_eq r S hz with ⟨v, hv, rfl⟩ | ⟨a, b, t, h, ha, hb, rfl⟩
    · exact ⟨.inl ⟨⟨v, hv⟩, y⟩, rfl⟩
    · exact ⟨.inr ⟨⟨(a, b), h, ha, hb⟩, (y, t)⟩, rfl⟩
  rw [(hq.isClosedMap.isQuotientMap hq hsurj).continuous_iff]
  refine continuous_sum_dom.2 ⟨continuous_sigma fun v => ?_, continuous_sigma fun e => ?_⟩
  · exact hv v.1 v.2
  · exact he _ _ e.2.1 e.2.2.1 e.2.2.2

end BipartiteRealization
