/-
Tests for embedded trivalent graphs.
-/
import Canon.Manifold3.TrivalentGraph
import Canon.Manifold3.Handlebody
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Manifold3.PlaneGraph
import Canon.Lemmas.Manifold3.FigureEightLoop
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Prod

/-!
# Tests for `Manifold3.IsTrivalentGraph`

* Properties: every vertex lies on the edges of its half-edges and on at most three edges, an
  edge contains at most two vertices and a closed edge none, edges are compact and connected,
  three times the number of vertices, or of vertex points, is twice the number of edges with
  ends (so the number of vertices is even), the order of the half-edges at a vertex is immaterial,
  a family is a graph exactly when its image under an embedding is one, and a graph without
  vertices is a family of disjoint simple closed curves.
* Finiteness, which the notion leaves to the types of vertices and edges: a graph with finitely many
  edges is compact and has near each point only the edges through it, while infinitely many
  concentric circles satisfy the notion and have no closed union.
* Examples: the core circle of the solid torus, the theta graph in the plane and in the
  handlebody of genus two, and the dumbbell graph.
* Non-examples: two circles that cross, the theta graph with a circle through one of its
  vertices, three circles through a point that carries two vertices, a point, the arcs of the
  theta graph with the incidences of the dumbbell graph, a dumbbell folded onto the real line, a
  dumbbell with a figure eight for a loop, and any graph with exactly one vertex.
-/

namespace Manifold3

section Properties

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {V E : Type*}
  {ends : V → Fin 3 → E} {vert : V → X} {edge : E → Set X}

/-- Every vertex lies on the edge of each of its three half-edges. -/
theorem IsTrivalentGraph.vert_mem_edge (h : IsTrivalentGraph ends vert edge) (v : V)
    (i : Fin 3) : vert v ∈ edge (ends v i) :=
  (h.2.1 v _).mpr ⟨i, rfl⟩

/-- A vertex lies on at most three edges. -/
theorem IsTrivalentGraph.ncard_edge_le (h : IsTrivalentGraph ends vert edge) (v : V) :
    {e | vert v ∈ edge e}.ncard ≤ 3 := by
  have h1 : {e | vert v ∈ edge e} = ends v '' Set.univ := by
    ext e
    simpa using h.2.1 v e
  rw [h1]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  simp [Set.ncard_univ]

/-- An edge on which no half-edge lies is a simple closed curve through no vertex. -/
theorem IsTrivalentGraph.isSimpleClosedCurve_edge (h : IsTrivalentGraph ends vert edge) {e : E}
    (he : ∀ v i, ends v i ≠ e) :
    Surface.IsSimpleClosedCurve (edge e) ∧ ∀ v, vert v ∉ edge e := by
  refine ⟨?_, fun v hv => ?_⟩
  · rcases h.2.2.2 e with h1 | ⟨p, q, -, h1, -⟩
    · exact h1.2
    · exact absurd ((h1 p).mpr (Or.inl rfl)) (he p.1 p.2)
  · obtain ⟨i, hi⟩ := (h.2.1 v e).mp hv
    exact he v i hi

/-- An edge contains at most two vertices. -/
theorem IsTrivalentGraph.ncard_vert_le (h : IsTrivalentGraph ends vert edge) (e : E) :
    {v | vert v ∈ edge e}.ncard ≤ 2 := by
  rcases h.2.2.2 e with h1 | ⟨p, q, -, h1, -⟩
  · have : {v | vert v ∈ edge e} = ∅ := by
      ext v
      simpa using fun hv => (h.isSimpleClosedCurve_edge h1.1).2 v hv
    simp [this]
  · have hsub : {v | vert v ∈ edge e} ⊆ {p.1, q.1} := by
      intro v hv
      obtain ⟨i, hi⟩ := (h.2.1 v e).mp hv
      rcases (h1 (v, i)).mp hi with h2 | h2
      · exact Or.inl (congrArg Prod.fst h2)
      · exact Or.inr (congrArg Prod.fst h2)
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    exact (Set.ncard_insert_le _ _).trans (by simp)

/-- Every edge of a trivalent graph is compact. -/
theorem IsTrivalentGraph.isCompact_edge (h : IsTrivalentGraph ends vert edge) (e : E) :
    IsCompact (edge e) := by
  rcases h.2.2.2 e with h1 | ⟨p, q, -, -, c, hc, -⟩
  · exact h1.2.isCompact
  · rw [← hc]
    exact isCompact_range c.continuous

/-- Every edge of a trivalent graph is connected. -/
theorem IsTrivalentGraph.isConnected_edge (h : IsTrivalentGraph ends vert edge) (e : E) :
    IsConnected (edge e) := by
  rcases h.2.2.2 e with h1 | ⟨p, q, -, -, c, hc, -⟩
  · exact h1.2.isConnected
  · rw [← hc]
    exact isConnected_range c.continuous

/-- The handshake count: three times the number of vertices is twice the number of edges that
have ends.  For a connected graph with at least one vertex these are all the edges, so a graph
with `2 g - 2` vertices has `3 g - 3` edges. -/
theorem IsTrivalentGraph.three_mul_card [Finite V] [Finite E]
    (h : IsTrivalentGraph ends vert edge) :
    3 * Nat.card V = 2 * Nat.card {e // ∃ v i, ends v i = e} := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  have hfib : ∀ e, (Finset.univ.filter fun r : V × Fin 3 => ends r.1 r.2 = e).card =
      if ∃ v i, ends v i = e then 2 else 0 := by
    intro e
    rcases h.2.2.2 e with h1 | ⟨p, q, hpq, h1, -⟩
    · rw [if_neg (by simpa using h1.1)]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun r _ => h1.1 r.1 r.2
    · rw [if_pos ⟨p.1, p.2, (h1 p).mpr (Or.inl rfl)⟩]
      have : (Finset.univ.filter fun r : V × Fin 3 => ends r.1 r.2 = e) = {p, q} := by
        ext r
        simp [h1 r]
      rw [this, Finset.card_pair hpq]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun r : V × Fin 3 => ends r.1 r.2)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  simp only [hfib] at hsum
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul] at hsum
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

/-- A trivalent graph has an even number of vertices. -/
theorem IsTrivalentGraph.even_card [Finite V] [Finite E] (h : IsTrivalentGraph ends vert edge) :
    Even (Nat.card V) := by
  have := h.three_mul_card
  exact ⟨Nat.card {e // ∃ v i, ends v i = e} - Nat.card V, by omega⟩

/-- The handshake count in terms of points of the space: three times the number of points that
are vertices is twice the number of edges that have ends.  Two vertices at the same point would
break the count. -/
theorem IsTrivalentGraph.three_mul_ncard_range_vert [Finite V] [Finite E]
    (h : IsTrivalentGraph ends vert edge) :
    3 * (Set.range vert).ncard = 2 * Nat.card {e // ∃ v i, ends v i = e} := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ h.1, Set.ncard_univ]
  exact h.three_mul_card

/-- A graph with finitely many edges is compact: the union of its edges is a compact subset of the
space. -/
theorem IsTrivalentGraph.isCompact_iUnion_edge [Finite E] (h : IsTrivalentGraph ends vert edge) :
    IsCompact (⋃ e, edge e) :=
  isCompact_iUnion h.isCompact_edge

/-- A graph with finitely many edges in a Hausdorff space looks near each point like the edges
through that point: the other edges keep away. -/
theorem IsTrivalentGraph.eventually_forall_mem_edge [T2Space X] [Finite E]
    (h : IsTrivalentGraph ends vert edge) (x : X) :
    ∀ᶠ y in nhds x, ∀ e, y ∈ edge e → x ∈ edge e := by
  refine Filter.eventually_all.2 fun e => ?_
  by_cases hx : x ∈ edge e
  · exact Filter.Eventually.of_forall fun _ _ => hx
  · exact Filter.mem_of_superset ((h.isCompact_edge e).isClosed.isOpen_compl.mem_nhds hx)
      fun y hy hy' => absurd hy' hy

/-- The order of the three half-edges at a vertex is immaterial. -/
theorem isTrivalentGraph_comp_perm (σ : V → Equiv.Perm (Fin 3)) :
    IsTrivalentGraph (fun v i => ends v (σ v i)) vert edge ↔ IsTrivalentGraph ends vert edge := by
  have key : ∀ (ends : V → Fin 3 → E) (σ : V → Equiv.Perm (Fin 3)),
      IsTrivalentGraph ends vert edge → IsTrivalentGraph (fun v i => ends v (σ v i)) vert edge := by
    intro ends σ h
    refine ⟨h.1, fun v e => (h.2.1 v e).trans ?_, h.2.2.1, fun e => ?_⟩
    · exact ⟨fun ⟨i, hi⟩ => ⟨(σ v).symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨σ v i, hi⟩⟩
    · rcases h.2.2.2 e with h1 | ⟨p, q, hpq, h1, c, hc⟩
      · exact Or.inl ⟨fun v i => h1.1 v _, h1.2⟩
      · refine Or.inr ⟨(p.1, (σ p.1).symm p.2), (q.1, (σ q.1).symm q.2), ?_, ?_, c, hc⟩
        · intro h2
          apply hpq
          have h3 := congrArg Prod.fst h2
          have h4 := congrArg Prod.snd h2
          simp only at h3 h4
          refine Prod.ext h3 ?_
          rw [h3] at h4
          exact (σ q.1).symm.injective h4
        · rintro ⟨v, i⟩
          rw [h1 (v, σ v i)]
          constructor
          · rintro (h2 | h2)
            · left
              rw [← h2]
              simp
            · right
              rw [← h2]
              simp
          · rintro (h2 | h2)
            · left
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
              simp
            · right
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
              simp
  refine ⟨fun h => ?_, key ends σ⟩
  have := key _ (fun v => (σ v).symm) h
  simpa using this

/-- An embedding carries a trivalent graph to a trivalent graph with the same incidences. -/
theorem isTrivalentGraph_image (h : IsTrivalentGraph ends vert edge) {f : X → Y}
    (hf : Topology.IsEmbedding f) :
    IsTrivalentGraph ends (fun v => f (vert v)) (fun e => f '' edge e) := by
  refine ⟨hf.injective.comp h.1, fun v e => ?_, fun e e' hee' => ?_, fun e => ?_⟩
  · rw [hf.injective.mem_set_image]
    exact h.2.1 v e
  · rw [← Set.image_inter hf.injective]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ := h.2.2.1 e e' hee' hx
    exact ⟨v, rfl⟩
  · rcases h.2.2.2 e with h1 | ⟨p, q, hpq, h1, c, hc, h0, h1', hinj⟩
    · exact Or.inl ⟨h1.1, h1.2.image hf⟩
    · refine Or.inr ⟨p, q, hpq, h1, ⟨f ∘ c, hf.continuous.comp c.continuous⟩, ?_, ?_, ?_, ?_⟩
      · change Set.range (f ∘ c) = f '' edge e
        rw [← hc]
        exact Set.range_comp f c
      · exact congrArg f h0
      · exact congrArg f h1'
      · exact fun s t hst => hinj s t (hf.injective hst)

/-- Points and subsets form a trivalent graph exactly when their images under an embedding
do: the notion does not depend on the ambient space beyond the graph itself. -/
theorem isTrivalentGraph_image_iff {f : X → Y} (hf : Topology.IsEmbedding f) :
    IsTrivalentGraph ends (fun v => f (vert v)) (fun e => f '' edge e) ↔
      IsTrivalentGraph ends vert edge := by
  refine ⟨fun h => ⟨fun v w hvw => h.1 (congrArg f hvw), fun v e => ?_, fun e e' hee' => ?_,
    fun e => ?_⟩, fun h => isTrivalentGraph_image h hf⟩
  · rw [← h.2.1 v e, hf.injective.mem_set_image]
  · rintro x ⟨hx, hx'⟩
    obtain ⟨v, hv⟩ := h.2.2.1 e e' hee' ⟨Set.mem_image_of_mem f hx, Set.mem_image_of_mem f hx'⟩
    exact ⟨v, hf.injective hv⟩
  · rcases h.2.2.2 e with ⟨h1, γ, hγ, hγr⟩ | ⟨p, q, hpq, h1, c, hc, h0, h1', hinj⟩
    · refine Or.inl ⟨h1, ?_⟩
      have hγr' : Set.range γ = f '' edge e := hγr
      have hmem : ∀ z, γ z ∈ f '' edge e := fun z => hγr' ▸ Set.mem_range_self z
      choose γ' hγ' hγ'' using hmem
      have hcomp : f ∘ γ' = γ := funext hγ''
      refine ⟨γ', (Topology.IsEmbedding.of_comp_iff hf).mp (hcomp ▸ hγ), ?_⟩
      apply Set.image_injective.mpr hf.injective
      rw [← Set.range_comp, hcomp, hγr']
    · refine Or.inr ⟨p, q, hpq, h1, ?_⟩
      have hc0 : Set.range c = f '' edge e := hc
      have hmem : ∀ t, c t ∈ f '' edge e := fun t => hc0 ▸ Set.mem_range_self t
      choose c' hc' hc'' using hmem
      have hcomp : f ∘ c' = c := funext hc''
      have hcont : Continuous c' := hf.continuous_iff.mpr (hcomp ▸ c.continuous)
      refine ⟨⟨c', hcont⟩, ?_, hf.injective ((hc'' 0).trans h0), hf.injective ((hc'' 1).trans h1'),
        fun s t hst => hinj s t ?_⟩
      · apply Set.image_injective.mpr hf.injective
        change f '' Set.range c' = f '' edge e
        rw [← Set.range_comp, hcomp, hc0]
      · rw [← hc'' s, ← hc'' t]
        exact congrArg f hst

/-- A graph without vertices is a family of pairwise disjoint simple closed curves. -/
theorem isTrivalentGraph_iff_of_isEmpty [IsEmpty V] :
    IsTrivalentGraph ends vert edge ↔
      (∀ e, Surface.IsSimpleClosedCurve (edge e)) ∧ ∀ e e', e ≠ e' → Disjoint (edge e) (edge e') := by
  constructor
  · intro h
    refine ⟨fun e => (h.isSimpleClosedCurve_edge fun v => isEmptyElim v).1, fun e e' hee' => ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty]
    refine Set.eq_empty_of_subset_empty fun x hx => ?_
    obtain ⟨v, -⟩ := h.2.2.1 e e' hee' hx
    exact isEmptyElim v
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => isEmptyElim v, fun v => isEmptyElim v, fun e e' hee' => ?_, fun e => ?_⟩
    · rw [Set.disjoint_iff_inter_eq_empty.mp (h2 e e' hee')]
      exact Set.empty_subset _
    · exact Or.inl ⟨fun v => isEmptyElim v, h1 e⟩

/-- No trivalent graph has exactly one vertex. -/
theorem not_isTrivalentGraph_of_unique [Unique V] [Finite E] :
    ¬ IsTrivalentGraph ends vert edge := by
  intro h
  have := h.even_card
  rw [Nat.card_unique] at this
  exact absurd this (by decide)

end Properties

section Examples

/-- The core circle of the standard handlebody of genus one, a solid torus, is a trivalent graph
with one edge and no vertex. -/
theorem isTrivalentGraph_coreCircle :
    IsTrivalentGraph (X := handlebody 1) (![] : Fin 0 → Fin 3 → Unit) ![]
      fun _ => {x | ‖x.1.1‖ = 1 ∧ x.1.2 = 1 / 2} := by
  rw [isTrivalentGraph_iff_of_isEmpty]
  refine ⟨fun _ => ?_, fun e e' h => absurd (Subsingleton.elim e e') h⟩
  have hmem : ∀ z : Circle, ((z : ℂ), (1 / 2 : ℝ)) ∈ handlebody 1 := by
    intro z
    refine ⟨⟨?_, fun k hk => ?_⟩, ?_, ?_⟩
    · rw [Circle.norm_coe]
      norm_num
    · have : k = 0 := by omega
      subst this
      rw [Nat.cast_zero, sub_zero, Circle.norm_coe]
      norm_num
    · norm_num
    · norm_num
  have h := Surface.isSimpleClosedCurve_range_of_injective (X := handlebody 1)
    ⟨fun z : Circle => ⟨((z : ℂ), (1 / 2 : ℝ)), hmem z⟩, by fun_prop⟩
    (fun z w hzw => Circle.ext (congrArg (fun x : handlebody 1 => x.1.1) hzw))
  convert h using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x.1.1, mem_sphere_zero_iff_norm.mpr h1⟩, Subtype.ext (Prod.ext rfl h2.symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨Circle.norm_coe z, rfl⟩

/-- Finiteness is no part of the notion: the circles of radius `1 + 1 / (n + 1)` about the origin
form a graph without vertices and with infinitely many edges.  They pile up on the unit circle, and
their union is not closed. -/
theorem isTrivalentGraph_concentric_circles :
    IsTrivalentGraph (![] : Fin 0 → Fin 3 → ℕ) ![]
        (fun n => Metric.sphere (0 : ℂ) (1 + 1 / ((n : ℝ) + 1))) ∧
      ¬ IsClosed (⋃ n : ℕ, Metric.sphere (0 : ℂ) (1 + 1 / ((n : ℝ) + 1))) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  refine ⟨isTrivalentGraph_iff_of_isEmpty.2 ⟨fun n => Surface.isSimpleClosedCurve_sphere 0
    (by linarith [hpos n]), fun m n hmn => Set.disjoint_left.2 fun z hm hn => hmn ?_⟩, fun h => ?_⟩
  · have := (mem_sphere_zero_iff_norm.1 hm).symm.trans (mem_sphere_zero_iff_norm.1 hn)
    exact_mod_cast add_right_cancel (inv_injective
      ((one_div _).symm.trans ((add_left_cancel this).trans (one_div _))))
  · have hlim : Filter.Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop
        (nhds ((1 + 0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (h.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
      Set.mem_iUnion.2 ⟨n, mem_sphere_zero_iff_norm.2 (by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hpos n])])⟩))
    have := mem_sphere_zero_iff_norm.1 hn
    rw [add_zero, Complex.ofReal_one, norm_one] at this
    linarith [hpos n]

/-- The theta graph: the points `-1` and `1` of the plane joined by the three parabolic arcs
`y = s (1 - x ^ 2)` of heights `s = -1, 0, 1`. -/
theorem isTrivalentGraph_theta :
    IsTrivalentGraph (fun (_ : Fin 2) (i : Fin 3) => i) ![(-1 : ℂ), 1] fun e =>
      Set.range fun t : unitInterval =>
        (⟨2 * t - 1, ((e : ℕ) - 1 : ℝ) * (1 - (2 * t - 1) ^ 2)⟩ : ℂ) := by
  change IsTrivalentGraph (fun (_ : Fin 2) (i : Fin 3) => i) PlaneGraph.vert PlaneGraph.thetaEdge
  refine ⟨PlaneGraph.vert_injective, fun v e => ?_,
    fun e e' h => PlaneGraph.thetaEdge_inter_subset h,
    fun e => Or.inr ⟨(0, e), (1, e), by simp, ?_, PlaneGraph.exists_path_thetaEdge e⟩⟩
  · exact ⟨fun _ => ⟨e, rfl⟩, fun _ => PlaneGraph.vert_mem_thetaEdge v e⟩
  · rintro ⟨v, i⟩
    fin_cases v <;> simp

/-- The theta graph in the standard handlebody of genus two, at height `1 / 2`: its three arcs
run from `1 / 2 + i` to `1 / 2 - i`, the first to the left of the hole about `0`, the second
between the two holes, and the third to the right of the hole about `1`. -/
theorem isTrivalentGraph_theta_handlebody_two :
    IsTrivalentGraph (X := handlebody 2) (fun (_ : Fin 2) (i : Fin 3) => i)
      (fun v => ⟨(1 / 2 - Complex.I * ![(-1 : ℂ), 1] v, 1 / 2),
        PlaneGraph.lift_vert_mem_handlebody v⟩)
      (fun e => {x | ∃ t : unitInterval, x.1 = ((1 / 2 : ℂ) - Complex.I *
        ⟨2 * t - 1, ((e : ℕ) - 1 : ℝ) * (1 - (2 * t - 1) ^ 2)⟩, (1 / 2 : ℝ))}) := by
  rw [← isTrivalentGraph_image_iff Topology.IsEmbedding.subtypeVal]
  have h := isTrivalentGraph_image isTrivalentGraph_theta PlaneGraph.isEmbedding_lift
  convert h using 2
  · rfl
  rename_i e
  ext x
  constructor
  · rintro ⟨y, ⟨t, ht⟩, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, ht.symm⟩
  · rintro ⟨z, ⟨t, rfl⟩, rfl⟩
    have hmem : PlaneGraph.lift (PlaneGraph.arc (((e : ℕ) : ℝ) - 1) t) ∈ handlebody 2 :=
      PlaneGraph.lift_mem_handlebody_of_mem_thetaEdge ⟨t, rfl⟩
    exact ⟨⟨_, hmem⟩, ⟨t, rfl⟩, rfl⟩

/-- The dumbbell graph: a loop at `-1` to the left, a loop at `1` to the right, and the segment
between the two points.  At each vertex two half-edges lie on its loop and the third on the
segment, which is the edge `2`. -/
theorem isTrivalentGraph_dumbbell :
    IsTrivalentGraph ![![0, 0, 2], ![1, 1, 2]] ![(-1 : ℂ), 1]
      ![Set.range fun t : unitInterval => (⟨-1 - t * (1 - t), t * (1 - t) * (1 - 2 * t)⟩ : ℂ),
        Set.range fun t : unitInterval => (⟨1 + t * (1 - t), t * (1 - t) * (2 * t - 1)⟩ : ℂ),
        Set.range fun t : unitInterval => (⟨2 * t - 1, 0⟩ : ℂ)] := by
  have h0 : (fun t : unitInterval => (⟨-1 - t * (1 - t), t * (1 - t) * (1 - 2 * t)⟩ : ℂ)) =
      PlaneGraph.teardrop (-1) (-1) := by
    funext t
    apply Complex.ext
    · rw [PlaneGraph.teardrop_re]
      simp
      ring
    · rw [PlaneGraph.teardrop_im]
      simp
      ring
  have h1 : (fun t : unitInterval => (⟨1 + t * (1 - t), t * (1 - t) * (2 * t - 1)⟩ : ℂ)) =
      PlaneGraph.teardrop 1 1 := by
    funext t
    apply Complex.ext
    · rw [PlaneGraph.teardrop_re]
      simp
    · rw [PlaneGraph.teardrop_im]
      simp
  have h2 : (fun t : unitInterval => (⟨2 * t - 1, 0⟩ : ℂ)) = PlaneGraph.arc 0 := by
    funext t
    apply Complex.ext
    · rw [PlaneGraph.arc_re]
    · rw [PlaneGraph.arc_im]
      simp
  rw [h0, h1, h2]
  change IsTrivalentGraph PlaneGraph.dumbbellEnds PlaneGraph.vert PlaneGraph.dumbbellEdge
  refine ⟨PlaneGraph.vert_injective, PlaneGraph.vert_mem_dumbbellEdge_iff,
    fun e e' h => PlaneGraph.dumbbellEdge_inter_subset h, fun e => Or.inr ?_⟩
  fin_cases e
  · exact ⟨(0, 0), (0, 1), by decide, by decide, PlaneGraph.exists_path_dumbbellEdge_loop 0⟩
  · exact ⟨(1, 0), (1, 1), by decide, by decide, PlaneGraph.exists_path_dumbbellEdge_loop 1⟩
  · exact ⟨(0, 2), (1, 2), by decide, by decide, PlaneGraph.exists_path_dumbbellEdge_bridge⟩

end Examples

section NonExamples

/-- Two circles that cross do not form a graph without vertices. -/
theorem not_isTrivalentGraph_crossing_circles :
    ¬ IsTrivalentGraph (![] : Fin 0 → Fin 3 → Fin 2) ![]
      ![Metric.sphere (1 : ℂ) 1, Metric.sphere Complex.I 1] := by
  intro h
  have h0 : (0 : ℂ) ∈ Metric.sphere (1 : ℂ) 1 ∩ Metric.sphere Complex.I 1 := by
    simp
  obtain ⟨v, -⟩ := h.2.2.1 0 1 (by decide) h0
  exact v.elim0

/-- The theta graph together with the circle of radius one about `2`, which passes through its
vertex `1`, is not a trivalent graph: four edges would meet at that vertex. -/
theorem not_isTrivalentGraph_theta_circle :
    ¬ IsTrivalentGraph (fun (_ : Fin 2) (i : Fin 3) => some i) ![(-1 : ℂ), 1]
      (fun o => Option.elim o (Metric.sphere 2 1) fun e => Set.range fun t : unitInterval =>
        (⟨2 * t - 1, ((e : ℕ) - 1 : ℝ) * (1 - (2 * t - 1) ^ 2)⟩ : ℂ)) := by
  intro h
  obtain ⟨i, hi⟩ := (h.2.1 1 none).mp PlaneGraph.vert_one_mem_sphere
  exact Option.some_ne_none i hi

/-- Three circles through the origin, with two vertices both placed at the origin and one
half-edge of each vertex on each circle, do not form a trivalent graph: six half-edges would end
at one point. -/
theorem not_isTrivalentGraph_bouquet :
    ¬ IsTrivalentGraph (fun (_ : Fin 2) (i : Fin 3) => i) (fun _ => (0 : ℂ))
      ![Metric.sphere 1 1, Metric.sphere (-1) 1, Metric.sphere 2 2] := by
  intro h
  have h01 : (0 : Fin 2) = 1 := h.1 rfl
  exact absurd h01 (by decide)

/-- A single point is not a trivalent graph with one edge. -/
theorem not_isTrivalentGraph_singleton {X : Type*} [TopologicalSpace X] (x : X) :
    ¬ IsTrivalentGraph (![] : Fin 0 → Fin 3 → Unit) ![] (fun _ => ({x} : Set X)) := by
  rw [isTrivalentGraph_iff_of_isEmpty]
  exact fun h => Surface.not_isSimpleClosedCurve_singleton x (h.1 ())

/-- The three arcs of the theta graph do not form a graph with the incidences of the dumbbell
graph: each arc joins the two vertices, none is a loop. -/
theorem not_isTrivalentGraph_dumbbell_incidences_theta :
    ¬ IsTrivalentGraph ![![0, 0, 2], ![1, 1, 2]] ![(-1 : ℂ), 1] fun e : Fin 3 =>
      Set.range fun t : unitInterval =>
        (⟨2 * t - 1, ((e : ℕ) - 1 : ℝ) * (1 - (2 * t - 1) ^ 2)⟩ : ℂ) := by
  intro h
  obtain ⟨i, hi⟩ := (h.2.1 0 1).mp (PlaneGraph.vert_mem_thetaEdge 0 1)
  revert hi
  revert i
  decide

/-- A dumbbell folded onto the real line is not a trivalent graph: its two end segments, from
`-1` to `0` and from `3` to `4`, would have to be loops at the vertices `0` and `3`, and a loop
is a closed path that is injective away from its ends, not a segment run through twice. -/
theorem not_isTrivalentGraph_folded_dumbbell :
    ¬ IsTrivalentGraph ![![0, 0, 2], ![1, 1, 2]] ![(0 : ℝ), 3]
      ![Set.Icc (-1) 0, Set.Icc 3 4, Set.Icc 0 3] := by
  intro h
  rcases h.2.2.2 0 with h1 | ⟨p, q, -, h1, c, -, h0, h1', hinj⟩
  · exact h1.1 0 0 rfl
  · have key : ∀ r : Fin 2 × Fin 3, (![![0, 0, 2], ![1, 1, 2]] : Fin 2 → Fin 3 → Fin 3) r.1 r.2 = 0 →
        r.1 = 0 := by
      decide
    have hp : p.1 = 0 := key p ((h1 p).mpr (Or.inl rfl))
    have hq : q.1 = 0 := key q ((h1 q).mpr (Or.inr rfl))
    rw [hp] at h0
    rw [hq] at h1'
    exact PlaneGraph.not_injective_of_loop_real c (h0.trans h1'.symm) hinj

/-- A dumbbell whose left loop is a figure eight at `-1` is not a trivalent graph: the edge would
leave the vertex four times, a path round both lobes being injective between its ends but back at
the vertex half way. -/
theorem not_isTrivalentGraph_figure_eight_loop :
    ¬ IsTrivalentGraph ![![0, 0, 2], ![1, 1, 2]] ![(-1 : ℂ), 1]
      ![Set.range PlaneGraph.figureEight, Set.range (PlaneGraph.teardrop 1 1),
        Set.range (PlaneGraph.arc 0)] := by
  intro h
  rcases h.2.2.2 0 with h1 | ⟨p, q, -, h1, c, hc, h0, h1', hinj⟩
  · exact h1.1 0 0 rfl
  · have key : ∀ r : Fin 2 × Fin 3, (![![0, 0, 2], ![1, 1, 2]] : Fin 2 → Fin 3 → Fin 3) r.1 r.2 = 0 →
        r.1 = 0 := by
      decide
    rw [key p ((h1 p).mpr (Or.inl rfl))] at h0
    rw [key q ((h1 q).mpr (Or.inr rfl))] at h1'
    exact PlaneGraph.not_injective_of_range_eq_figureEight c hc h0 h1' hinj

end NonExamples

end Manifold3
