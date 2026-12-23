/-
The vertices and edges of a graph with annulus graphs inserted at boundary circles.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.CollarRadius

/-!
# Vertices and edges of graphs with inserted annulus graphs

A graph on a surface less discs is pushed inwards along the collars, annulus graphs are squeezed
into the outer parts of the collars, and the legs are joined. The vertices and edges of the result
are in order, and its edges do not meet one another.

## Main results

* `Links5.StringNet.insertion_edge_inj`: the points of the edges are different.
* `Links5.StringNet.insertion_edge_notMem`: the edges avoid the vertices and boundary points.
* `Links5.StringNet.insertion_mem_halfEdges`: the half-edges at the vertices.
-/

open CategoryTheory MonoidalCategory Set Metric

noncomputable section

namespace Links5.StringNet

open Canon.StringNet

universe t v u

section Fintype

variable {S : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {B : BoundaryValue S C} {P E : Type} [Fintype P] [Fintype E]
  {vertex : P → S} {edge : E → ℝ → S} {source : E → P} {target : E → P ⊕ Fin B.size}
  {colour : E → C} {halfEdges : P → List (Canon.TangleEnd E)}
  {φ : ∀ p, 𝟙_ C ⟶ Canon.endsObject id ((halfEdges p).map fun a => (colour a.1, a.2))} (e : E)

/-- The start of an edge given by its index in a finite type. -/
theorem ofFintype_source : (GraphData.ofFintype vertex edge source target colour halfEdges
    φ).source (Fintype.equivFin E e) = Fintype.equivFin P (source e) :=
  congrArg (fun e => Fintype.equivFin P (source e)) ((Fintype.equivFin E).symm_apply_apply e)

/-- The end of an edge given by its index in a finite type. -/
theorem ofFintype_target : (GraphData.ofFintype vertex edge source target colour halfEdges
    φ).target (Fintype.equivFin E e) = (target e).map (Fintype.equivFin P) id :=
  congrArg (fun e => (target e).map (Fintype.equivFin P) id)
    ((Fintype.equivFin E).symm_apply_apply e)

end Fintype

variable {T : Type t} [TopologicalSpace T] {o : Canon.SurfaceOrientation T} {A : Type}
  [Fintype A] {d : DiscFamily o A} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {V W : A → BoundaryValue Circle C}
  {G : ColouredGraph o d.holed (d.circlesValue V)}
  {F : ∀ a, ColouredGraph Canon.SurfaceOrientation.plane annulus (annulusValue (V a) (W a))}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem circlesValue_point (x : Σ a, Fin (V a).size) :
    (d.circlesValue V).point ((d.circlesEnd V).symm (.inr x)) =
      d.collar x.1 (annulusPoint ((V x.1).point x.2) 0) :=
  congrArg (fun y : Σ a, Fin (V a).size => d.circlePoint y.1 ((V y.1).point y.2))
    ((Fintype.equivFin _).symm_apply_apply x)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem point_notMem_holed (b : Fin (d.circlesValue V).size) :
    (d.circlesValue V).point b ∉ d.holed := by
  obtain ⟨x | x, rfl⟩ := (d.circlesEnd V).symm.surjective b
  · exact x.elim
  · have hn := norm_annulusPoint ((V x.1).point x.2) (t := 0) zero_le_two
    rw [circlesValue_point, collar_mem_holed_iff x.1 (by constructor <;> rw [hn] <;> norm_num), hn]
    norm_num

variable (G) in
/-- An edge ends at a vertex, or it is the leg of a point. -/
theorem exists_target (e : Fin G.numEdges) :
    (∃ v, G.target e = .inl v) ∨ ∃ x, e = G.leg ((d.circlesEnd V).symm (.inr x)) := by
  rcases h : G.target e with v | b
  · exact .inl ⟨v, rfl⟩
  · obtain ⟨x | x, rfl⟩ := (d.circlesEnd V).symm.surjective b
    exacts [x.elim, .inr ⟨x, (G.existsUnique_leg _).unique h (G.target_leg _)⟩]

variable (F) in
omit [Fintype A] in
/-- An edge of an inserted graph ends at a vertex, or it is the leg of an inner or outer point. -/
theorem exists_outerTarget (a : A) (e : Fin (F a).numEdges) : (∃ v, (F a).target e = .inl v) ∨
    (∃ i, e = (F a).leg ((annulusEnd (V a) (W a)).symm (.inl i))) ∨
      ∃ i, e = (F a).leg ((annulusEnd (V a) (W a)).symm (.inr i)) := by
  rcases h : (F a).target e with v | b
  · exact .inl ⟨v, rfl⟩
  · obtain ⟨i | i, rfl⟩ := (annulusEnd (V a) (W a)).symm.surjective b
    exacts [.inr (.inl ⟨i, ((F a).existsUnique_leg _).unique h ((F a).target_leg _)⟩),
      .inr (.inr ⟨i, ((F a).existsUnique_leg _).unique h ((F a).target_leg _)⟩)]

/-- The edges of a graph are off the discs. -/
theorem edge_mem_offDiscs (e : Fin G.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    G.edge e t ∈ offDiscs d := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [G.edge_zero]
    exact holed_subset_offDiscs (vertex_mem G _).1
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [G.edge_one]
    rcases exists_target G e with ⟨v, hv⟩ | ⟨x, rfl⟩
    · rw [hv]
      exact holed_subset_offDiscs (vertex_mem G _).1
    · rw [G.target_leg, Sum.elim_inr, circlesValue_point]
      refine collar_mem_offDiscs x.1 ?_
      rw [closedAnnulus, mem_ofPred, norm_annulusPoint _ (by norm_num)]
      norm_num
  · exact holed_subset_offDiscs (G.edge_mem e t ⟨h0, h1⟩).1.1

variable [Canon.PivotalCategory C]

variable (G F) in
/-- The data of a graph with annulus graphs inserted at the boundary circles. -/
abbrev insertedData : GraphData (d.circlesValue W) :=
  collarInsertion d.collar (d.circlesEnd V) (d.circlesValue_colour V) (d.circlesEnd W) G F

variable (G F) in
/-- The numbers of its vertices. -/
abbrev insertedVertex : (Fin G.numVertices ⊕ Σ a, Fin (F a).numVertices) ⊕ (Σ a, Fin (V a).size) ≃
    Fin (insertedData G F).numVertices :=
  insertedPlace d.collar (d.circlesEnd V) (d.circlesValue_colour V) (d.circlesEnd W) G F

variable (G F) in
/-- The numbers of its edges. -/
abbrev insertedEdge : (Fin G.numEdges ⊕ Σ a, Fin (F a).numEdges) ≃
    Fin (insertedData G F).numEdges :=
  insertedArc d.collar (d.circlesEnd V) (d.circlesValue_colour V) (d.circlesEnd W) G F

theorem insertion_source_inner (e : Fin G.numEdges) :
    (insertedData G F).source (insertedEdge G F (.inl e)) =
      insertedVertex G F (.inl (.inl (G.source e))) :=
  ofFintype_source _

theorem insertion_source_outer (a : A) (e : Fin (F a).numEdges) :
    (insertedData G F).source (insertedEdge G F (.inr ⟨a, e⟩)) =
      insertedVertex G F (.inl (.inr ⟨a, (F a).source e⟩)) :=
  ofFintype_source _

theorem insertion_target_inner {e : Fin G.numEdges} {v : Fin G.numVertices}
    (h : G.target e = .inl v) : (insertedData G F).target (insertedEdge G F (.inl e)) =
      .inl (insertedVertex G F (.inl (.inl v))) := by
  refine (ofFintype_target _).trans ?_
  rw [Sum.elim_inl, h]
  rfl

theorem insertion_target_leg (x : Σ a, Fin (V a).size) :
    (insertedData G F).target (insertedEdge G F
      (.inl (G.leg ((d.circlesEnd V).symm (.inr x))))) = .inl (insertedVertex G F (.inr x)) := by
  refine (ofFintype_target _).trans ?_
  rw [Sum.elim_inl, G.target_leg, Sum.elim_inr, Equiv.apply_symm_apply]
  rfl

theorem insertion_target_outer {a : A} {e : Fin (F a).numEdges} {v : Fin (F a).numVertices}
    (h : (F a).target e = .inl v) :
    (insertedData G F).target (insertedEdge G F (.inr ⟨a, e⟩)) =
      .inl (insertedVertex G F (.inl (.inr ⟨a, v⟩))) := by
  refine (ofFintype_target _).trans ?_
  rw [Sum.elim_inr, h]
  rfl

theorem insertion_target_outerLeg (a : A) (i : Fin (V a).size) :
    (insertedData G F).target (insertedEdge G F
      (.inr ⟨a, (F a).leg ((annulusEnd (V a) (W a)).symm (.inl i))⟩)) =
        .inl (insertedVertex G F (.inr ⟨a, i⟩)) := by
  refine (ofFintype_target _).trans ?_
  rw [Sum.elim_inr, (F a).target_leg, Sum.elim_inr, Equiv.apply_symm_apply]
  rfl

theorem insertion_target_end (a : A) (i : Fin (W a).size) :
    (insertedData G F).target (insertedEdge G F
      (.inr ⟨a, (F a).leg ((annulusEnd (V a) (W a)).symm (.inr i))⟩)) =
        .inr ((d.circlesEnd W).symm (.inr ⟨a, i⟩)) := by
  refine (ofFintype_target _).trans ?_
  rw [Sum.elim_inr, (F a).target_leg, Sum.elim_inr, Equiv.apply_symm_apply]
  rfl

theorem insertion_mem_halfEdges (v) (x : Fin (insertedData G F).numEdges × Bool) :
    x ∈ (insertedData G F).halfEdges v ↔
      cond x.2 ((insertedData G F).source x.1 = v) ((insertedData G F).target x.1 = .inl v) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨(v | ⟨a, v⟩) | ⟨a, i⟩, rfl⟩ := (insertedVertex G F).surjective v
    · rw [insertion_halfEdges_inner] at h
      obtain ⟨⟨e, b⟩, he, rfl⟩ := List.mem_map.1 h
      have he := (G.mem_halfEdges _ _).1 he
      cases b
      exacts [insertion_target_inner he, (insertion_source_inner e).trans (he ▸ rfl)]
    · rw [insertion_halfEdges_outer] at h
      obtain ⟨⟨e, b⟩, he, rfl⟩ := List.mem_map.1 h
      have he := ((F a).mem_halfEdges _ _).1 he
      cases b
      exacts [insertion_target_outer he, (insertion_source_outer a e).trans (he ▸ rfl)]
    · rw [insertion_halfEdges_junction] at h
      rcases List.mem_pair.1 h with rfl | rfl
      exacts [insertion_target_leg _, insertion_target_outerLeg a i]
  · obtain ⟨E, b⟩ := x
    have key : ∀ {L : List (Fin (insertedData G F).numEdges × Bool)} {v'}, v' = v →
        (insertedData G F).halfEdges v' = L → (E, b) ∈ L →
          (E, b) ∈ (insertedData G F).halfEdges v := fun h h' hL => h ▸ h' ▸ hL
    obtain ⟨e | ⟨a, e⟩, rfl⟩ := (insertedEdge G F).surjective E <;> cases b
    · rcases exists_target G e with ⟨w, hw⟩ | ⟨x, rfl⟩
      · exact key (Sum.inl_injective ((insertion_target_inner hw).symm.trans h))
          (insertion_halfEdges_inner w)
          (List.mem_map.2 ⟨(e, false), (G.mem_halfEdges _ _).2 hw, rfl⟩)
      · exact key (Sum.inl_injective ((insertion_target_leg x).symm.trans h))
          (insertion_halfEdges_junction x) List.mem_cons_self
    · exact key ((insertion_source_inner e).symm.trans h) (insertion_halfEdges_inner _)
        (List.mem_map.2 ⟨(e, true), (G.mem_halfEdges _ _).2 rfl, rfl⟩)
    · rcases exists_outerTarget F a e with ⟨w, hw⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact key (Sum.inl_injective ((insertion_target_outer hw).symm.trans h))
          (insertion_halfEdges_outer ⟨a, w⟩)
          (List.mem_map.2 ⟨(e, false), ((F a).mem_halfEdges _ _).2 hw, rfl⟩)
      · exact key (Sum.inl_injective ((insertion_target_outerLeg a i).symm.trans h))
          (insertion_halfEdges_junction ⟨a, i⟩) (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact (Sum.inr_ne_inl ((insertion_target_end a i).symm.trans h)).elim
    · exact key ((insertion_source_outer a e).symm.trans h) (insertion_halfEdges_outer _)
        (List.mem_map.2 ⟨(e, true), ((F a).mem_halfEdges _ _).2 rfl, rfl⟩)

theorem insertion_nodup_halfEdges (v) : ((insertedData G F).halfEdges v).Nodup := by
  obtain ⟨(v | ⟨a, v⟩) | x, rfl⟩ := (insertedVertex G F).surjective v
  · rw [insertion_halfEdges_inner]
    exact (G.nodup_halfEdges v).map (((insertedEdge G F).injective.comp Sum.inl_injective).prodMap
      Function.injective_id)
  · rw [insertion_halfEdges_outer]
    exact ((F a).nodup_halfEdges v).map (((insertedEdge G F).injective.comp (Sum.inr_injective.comp
      sigma_mk_injective)).prodMap Function.injective_id)
  · rw [insertion_halfEdges_junction]
    simp

theorem insertion_existsUnique_leg (b : Fin (d.circlesValue W).size) :
    ∃! e, (insertedData G F).target e = .inr b := by
  obtain ⟨x | ⟨a, i⟩, rfl⟩ := (d.circlesEnd W).symm.surjective b
  · exact x.elim
  refine ⟨_, insertion_target_end a i, fun E h => ?_⟩
  obtain ⟨e | ⟨a', e⟩, rfl⟩ := (insertedEdge G F).surjective E
  · rcases exists_target G e with ⟨w, hw⟩ | ⟨x, rfl⟩
    exacts [(Sum.inl_ne_inr ((insertion_target_inner hw).symm.trans h)).elim,
      (Sum.inl_ne_inr ((insertion_target_leg x).symm.trans h)).elim]
  · rcases exists_outerTarget F a' e with ⟨w, hw⟩ | ⟨i, rfl⟩ | ⟨i', rfl⟩
    · exact (Sum.inl_ne_inr ((insertion_target_outer hw).symm.trans h)).elim
    · exact (Sum.inl_ne_inr ((insertion_target_outerLeg a' i).symm.trans h)).elim
    · have := (d.circlesEnd W).symm.injective
        (Sum.inr_injective ((insertion_target_end a' i').symm.trans h))
      simp only [Sum.inr.injEq, Sigma.mk.injEq] at this
      obtain ⟨rfl, h⟩ := this
      rw [eq_of_heq h]

theorem insertion_leg_colour (E b) (h : (insertedData G F).target E = .inr b) :
    (insertedData G F).colour E = (d.circlesValue W).colour b := by
  obtain ⟨x | ⟨a, i⟩, rfl⟩ := (d.circlesEnd W).symm.surjective b
  · exact x.elim
  obtain rfl := (insertion_existsUnique_leg _).unique h (insertion_target_end a i)
  rw [insertion_colour_outer, (F a).colour_leg, annulusValue_colour, Sum.elim_inr,
    d.circlesValue_colour]

theorem insertion_edge_zero (E : Fin (insertedData G F).numEdges) :
    (insertedData G F).edge E 0 = (insertedData G F).vertex ((insertedData G F).source E) := by
  obtain ⟨e | ⟨a, e⟩, rfl⟩ := (insertedEdge G F).surjective E
  · obtain ⟨s, -, -, h, -⟩ := insertion_edge_inner (c := d.collar) (pos := d.circlesEnd V)
      (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G) (F := F) e
    have := h 0 (by simp)
    rwa [mul_zero, G.edge_zero, ← insertion_vertex_inner, ← insertion_source_inner] at this
  · obtain ⟨s, -, -, h, -⟩ := insertion_edge_outer (c := d.collar) (pos := d.circlesEnd V)
      (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G) (F := F) a e
    have := h 0 (by simp)
    rw [mul_zero, (F a).edge_zero] at this
    exact this.trans ((insertion_vertex_outer ⟨a, _⟩).symm.trans
      (congrArg _ (insertion_source_outer a e).symm))

theorem insertion_edge_one (E : Fin (insertedData G F).numEdges) :
    (insertedData G F).edge E 1 = Sum.elim (insertedData G F).vertex (d.circlesValue W).point
      ((insertedData G F).target E) := by
  obtain ⟨e | ⟨a, e⟩, rfl⟩ := (insertedEdge G F).surjective E
  · rcases exists_target G e with ⟨v, hv⟩ | ⟨x, rfl⟩
    · rw [insertion_edge_of_ne fun x hx => Sum.inl_ne_inr (hv.symm.trans hx),
        insertion_target_inner hv, Sum.elim_inl, insertion_vertex_inner]
      exact congrArg _ ((G.edge_one e).trans (hv ▸ rfl))
    · rw [insertion_target_leg, Sum.elim_inl, insertion_vertex_junction, insertion_edge_leg,
        joinPaths, if_neg (by norm_num)]
      norm_num
  · rcases exists_outerTarget F a e with ⟨v, hv⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [insertion_edge_outer_of_ne fun i hi => Sum.inl_ne_inr (hv.symm.trans hi),
        insertion_target_outer hv, Sum.elim_inl, insertion_vertex_outer ⟨a, v⟩]
      exact congrArg (fun z => d.collar a (radialMap outerRadius z))
        (((F a).edge_one e).trans (hv ▸ rfl))
    · rw [insertion_target_outerLeg, Sum.elim_inl, insertion_vertex_junction,
        insertion_edge_outerLeg, joinPaths, if_neg (by norm_num)]
      norm_num
    · have hz : (F a).edge ((F a).leg ((annulusEnd (V a) (W a)).symm (.inr i))) 1 =
          annulusPoint ((W a).point i) 0 := by
        rw [(F a).edge_one, (F a).target_leg, Sum.elim_inr, annulusValue_point, Sum.elim_inr]
      rw [insertion_target_end, Sum.elim_inr, circlesValue_point, insertion_edge_outer_of_ne
        fun j hj => Sum.inr_ne_inl ((annulusEnd (V a) (W a)).symm.injective
          (Sum.inr_injective (((F a).target_leg _).symm.trans hj)))]
      refine congrArg (d.collar a) ?_
      rw [hz, radialMap_annulusPoint _ _ two_pos, sub_zero, (outerRadius_mem (r := 1)).2.2.2,
        sub_self]

/-- The points of a graph with inserted annulus graphs: the pushed graph, the straight pieces, and
the squeezed graphs. -/
theorem exists_insertion_edge (E : Fin (insertedData G F).numEdges) : ∃ s : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
    (∃ e, ∃ r ∈ Ioo (0 : ℝ) 1, E = insertedEdge G F (.inl e) ∧ t = s * r ∧
      (insertedData G F).edge E t = collarShrink d.collar (G.edge e r)) ∨
    (∃ x, ∃ τ ∈ Icc (1 / 4 : ℝ) (1 / 2), E = insertedEdge G F (if 3 / 8 < τ then
          .inl (G.leg ((d.circlesEnd V).symm (.inr x)))
          else .inr ⟨x.1, (F x.1).leg ((annulusEnd (V x.1) (W x.1)).symm (.inl x.2))⟩) ∧
        t = (if 3 / 8 < τ then 5 / 2 - 4 * τ else 4 * τ - 1 / 2) ∧
        (insertedData G F).edge E t = d.collar x.1 (annulusPoint ((V x.1).point x.2) τ)) ∨
    ∃ a e, ∃ r ∈ Ioo (0 : ℝ) 1, E = insertedEdge G F (.inr ⟨a, e⟩) ∧ t = s * r ∧
      (insertedData G F).edge E t = d.collar a (radialMap outerRadius ((F a).edge e r)) := by
  obtain ⟨e | ⟨a, e⟩, rfl⟩ := (insertedEdge G F).surjective E
  · rcases exists_target G e with ⟨v, hv⟩ | ⟨x, rfl⟩
    · refine ⟨1, fun t ht => .inl ⟨e, t, ht, rfl, (one_mul t).symm, ?_⟩⟩
      rw [insertion_edge_of_ne fun x hx => Sum.inl_ne_inr (hv.symm.trans hx)]
    · refine ⟨1 / 2, fun t ht => ?_⟩
      rcases lt_or_ge t (1 / 2) with h | h
      · refine .inl ⟨_, 2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl, by ring, ?_⟩
        rw [insertion_edge_leg, joinPaths, if_pos h.le]
      · refine .inr (.inl ⟨x, 5 / 8 - t / 4, ⟨by linarith [ht.2], by linarith⟩, ?_, ?_, ?_⟩)
        · rw [if_pos (by linarith [ht.2])]
        · rw [if_pos (by linarith [ht.2])]
          ring
        · have := insertion_edge_leg_end (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W)
            (G := G) (F := F) (injOn_collar d) x.1 (i := x.2) (circlesValue_point x)
            (t := 2 * t - 1) (by linarith)
          rw [show 1 / 2 + 1 / 2 * (2 * t - 1) = t by ring] at this
          rw [this, show 1 / 2 - (2 * t - 1) / 8 = 5 / 8 - t / 4 by ring]
  · by_cases h : ∃ i, (F a).target e = .inr ((annulusEnd (V a) (W a)).symm (.inl i))
    · obtain ⟨i, hi⟩ := h
      obtain rfl : e = (F a).leg ((annulusEnd (V a) (W a)).symm (.inl i)) :=
        ((F a).existsUnique_leg _).unique hi ((F a).target_leg _)
      refine ⟨1 / 2, fun t ht => ?_⟩
      rcases lt_or_ge t (1 / 2) with h | h
      · refine .inr (.inr ⟨a, _, 2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl, by ring, ?_⟩)
        rw [insertion_edge_outerLeg, joinPaths, if_pos h.le]
      · refine .inr (.inl ⟨⟨a, i⟩, 1 / 8 + t / 4, ⟨by linarith, by linarith [ht.2]⟩, ?_, ?_, ?_⟩)
        · rw [if_neg (by linarith [ht.2])]
        · rw [if_neg (by linarith [ht.2])]
          ring
        · have := insertion_edge_outerLeg_end (c := d.collar) (pos := d.circlesEnd V)
            (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G) (F := F) a i
            (t := 2 * t - 1) (by linarith)
          rw [show 1 / 2 + 1 / 2 * (2 * t - 1) = t by ring] at this
          rw [this, show 1 / 4 + (2 * t - 1) / 8 = 1 / 8 + t / 4 by ring]
    · refine ⟨1, fun t ht => .inr (.inr ⟨a, e, t, ht, rfl, (one_mul t).symm, ?_⟩)⟩
      rw [insertion_edge_outer_of_ne (not_exists.1 h)]

variable [T2Space T]

/-- The points of the edges are different. -/
theorem insertion_edge_inj {E E' : Fin (insertedData G F).numEdges} {t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : (insertedData G F).edge E t = (insertedData G F).edge E' t') : E = E' ∧ t = t' := by
  choose s hs using exists_insertion_edge (G := G) (F := F)
  have hG : ∀ {e r}, r ∈ Ioo (0 : ℝ) 1 → G.edge e r ∈ d.holed := fun h => (G.edge_mem _ _ h).1.1
  have h1 : ∀ {e r}, r ∈ Ioo (0 : ℝ) 1 →
      collarRadius d.collar (collarShrink d.collar (G.edge e r)) < 3 / 2 :=
    fun h => collarRadius_collarShrink_lt (hG h)
  have h2 : ∀ (x : Σ a, Fin (V a).size) {τ : ℝ}, τ ∈ Icc (1 / 4 : ℝ) (1 / 2) → collarRadius d.collar
      (d.collar x.1 (annulusPoint ((V x.1).point x.2) τ)) = 2 - τ := fun x τ h =>
    collarRadius_annulusPoint x.1 _ ⟨by linarith [h.1], by linarith [h.2]⟩
  have h3 : ∀ a e {r}, r ∈ Ioo (0 : ℝ) 1 → collarRadius d.collar
      (d.collar a (radialMap outerRadius ((F a).edge e r))) ∈ Ioo (7 / 4 : ℝ) 2 := fun a e r h =>
    collarRadius_outer a ((F a).edge_mem e r h).1.1
  rcases hs E t ht with ⟨e, r, hr, hE, hst, he⟩ | ⟨x, τ, hτ, hE, hst, he⟩ |
      ⟨a, e, r, hr, hE, hst, he⟩ <;>
    rcases hs E' t' ht' with ⟨e', r', hr', hE', hst', he'⟩ | ⟨x', τ', hτ', hE', hst', he'⟩ |
      ⟨a', e', r', hr', hE', hst', he'⟩
  all_goals
    have h' := congrArg (collarRadius d.collar) (he.symm.trans (h.trans he'))
  · obtain ⟨rfl, rfl⟩ := eq_of_inner_edge_eq G hr (Ioo_subset_Icc_self hr')
      (injOn_collarShrink (holed_subset_offDiscs (hG hr))
        (holed_subset_offDiscs (hG hr')) (he.symm.trans (h.trans he')))
    subst hE
    exact ⟨hE'.symm, hst.trans (hE' ▸ hst'.symm)⟩
  · rw [h2 x' hτ'] at h'
    linarith [h1 (e := e) hr, hτ'.2]
  · linarith [h1 (e := e) hr, (h3 a' e' hr').1]
  · rw [h2 x hτ] at h'
    linarith [h1 (e := e') hr', hτ.2]
  · rw [h2 x hτ, h2 x' hτ'] at h'
    obtain rfl : τ = τ' := by linarith
    obtain rfl := eq_of_annulusPoint_eq ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (he.symm.trans (h.trans he'))
    exact ⟨hE.trans hE'.symm, hst.trans hst'.symm⟩
  · rw [h2 x hτ] at h'
    linarith [(h3 a' e' hr').1, hτ.1]
  · linarith [h1 (e := e') hr', (h3 a e hr).1]
  · rw [h2 x' hτ'] at h'
    linarith [(h3 a e hr).1, hτ'.1]
  · obtain ⟨rfl, h4⟩ := eq_of_outer_eq ((F a).edge_mem_closedAnnulus e (Ioo_subset_Icc_self hr))
      ((F a').edge_mem_closedAnnulus e' (Ioo_subset_Icc_self hr')) (he.symm.trans (h.trans he'))
    obtain ⟨rfl, rfl⟩ := eq_of_inner_edge_eq (F a) hr (Ioo_subset_Icc_self hr') h4
    subst hE
    exact ⟨hE'.symm, hst.trans (hE' ▸ hst'.symm)⟩

theorem insertion_vertex_injective : Function.Injective (insertedData G F).vertex := by
  have h1 : ∀ p, collarRadius d.collar (collarShrink d.collar (G.vertex p)) < 3 / 2 :=
    fun p => collarRadius_collarShrink_lt (vertex_mem G p).1
  have h2 : ∀ x : Σ a, Fin (F a).numVertices, collarRadius d.collar
      (d.collar x.1 (radialMap outerRadius ((F x.1).vertex x.2))) ∈ Ioo (7 / 4 : ℝ) 2 :=
    fun x => collarRadius_outer x.1 ((F x.1).vertex_mem_annulus x.2)
  have h3 : ∀ x : Σ a, Fin (V a).size, collarRadius d.collar
      (d.collar x.1 (annulusPoint ((V x.1).point x.2) (3 / 8))) = 2 - 3 / 8 :=
    fun x => collarRadius_annulusPoint x.1 _ (by norm_num)
  intro v v' h
  obtain ⟨(p | p) | x, rfl⟩ := (insertedVertex G F).surjective v <;>
    obtain ⟨(p' | p') | x', rfl⟩ := (insertedVertex G F).surjective v' <;>
    simp only [insertion_vertex_inner, insertion_vertex_outer, insertion_vertex_junction] at h <;>
    have h' := congrArg (collarRadius d.collar) h
  · rw [G.vertex_injective (injOn_collarShrink (holed_subset_offDiscs (vertex_mem G p).1)
      (holed_subset_offDiscs (vertex_mem G p').1) h)]
  · linarith [h1 p, (h2 p').1]
  · linarith [h1 p, h3 x']
  · linarith [h1 p', (h2 p).1]
  · obtain ⟨a, p⟩ := p
    obtain ⟨a', p'⟩ := p'
    have hp := (F a).vertex_mem_annulus p
    have hp' := (F a').vertex_mem_annulus p'
    obtain ⟨rfl, h⟩ := eq_of_outer_eq ⟨hp.1.le, hp.2.le⟩ ⟨hp'.1.le, hp'.2.le⟩ h
    exact congrArg (fun p => insertedVertex G F (.inl (.inr ⟨a, p⟩))) ((F a).vertex_injective h)
  · linarith [(h2 p).1, h3 x']
  · linarith [h1 p', h3 x]
  · linarith [(h2 p').1, h3 x]
  · rw [eq_of_annulusPoint_eq (by norm_num) h]

/-- The edges lie in the surface. -/
theorem insertion_edge_mem_holed (E : Fin (insertedData G F).numEdges) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (insertedData G F).edge E t ∈ d.holed ∩ Canon.manifoldInterior 2 T := by
  have hn : ∀ a {z : ℂ}, 1 < ‖z‖ → ‖z‖ < 2 →
      d.collar a z ∈ d.holed ∩ Canon.manifoldInterior 2 T := fun a z h1 h2 =>
    ⟨(collar_mem_holed_iff a ⟨h1.le, h2.le⟩).2 h2, (isPositiveAt_collar d a h1).1⟩
  obtain ⟨s, hs⟩ := exists_insertion_edge E
  rcases hs t ht with ⟨e, r, hr, -, -, h⟩ | ⟨x, τ, hτ, -, -, h⟩ | ⟨a, e, r, hr, -, -, h⟩ <;> rw [h]
  · obtain ⟨H, hH, h⟩ := exists_isMoveFamily_collarShrink d
    have he := (G.edge_mem e r hr).1
    exact ⟨collarShrink_mem_holed he.1,
      h _ (holed_subset_offDiscs he.1) ▸ (hH.isMove 1).mapsTo_interior he.2⟩
  · have := norm_annulusPoint ((V x.1).point x.2) (t := τ) (by linarith [hτ.2])
    exact hn x.1 (by linarith [hτ.2]) (by linarith [hτ.1])
  · have := norm_outerRadius_mem ((F a).edge_mem e r hr).1.1
    exact hn a (lt_trans (by norm_num) this.1) this.2

theorem insertion_edge_notMem (E : Fin (insertedData G F).numEdges) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (insertedData G F).edge E t ∉
      range (insertedData G F).vertex ∪ range (d.circlesValue W).point := by
  rintro (⟨v, hv⟩ | ⟨b, hb⟩)
  · obtain ⟨s, hs⟩ := exists_insertion_edge E
    have h1 := fun p => collarRadius_collarShrink_lt (vertex_mem G p).1
    have h2 : ∀ a {z}, z ∈ annulus → collarRadius d.collar
        (d.collar a (radialMap outerRadius z)) ∈ Ioo (7 / 4 : ℝ) 2 := fun a z hz =>
      collarRadius_outer a hz
    have h3 : ∀ a u {τ : ℝ}, τ ∈ Icc (1 / 4 : ℝ) (1 / 2) →
        collarRadius d.collar (d.collar a (annulusPoint u τ)) = 2 - τ := fun a u τ hτ =>
      collarRadius_annulusPoint a u ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨(p | ⟨a', p⟩) | x', rfl⟩ := (insertedVertex G F).surjective v <;>
      simp only [insertion_vertex_inner, insertion_vertex_outer,
        insertion_vertex_junction] at hv <;>
      rcases hs t ht with ⟨e, r, hr, -, -, h⟩ | ⟨x, τ, hτ, -, hst, h⟩ | ⟨a, e, r, hr, -, -, h⟩ <;>
      have h' := hv.trans h <;> have h'' := congrArg (collarRadius d.collar) h'
    · exact (G.edge_mem e r hr).2 (.inl ⟨p, injOn_collarShrink (holed_subset_offDiscs
        (vertex_mem G p).1) (holed_subset_offDiscs (G.edge_mem e r hr).1.1) h'⟩)
    · linarith [h1 p, h3 x.1 ((V x.1).point x.2) hτ, hτ.2]
    · linarith [h1 p, (h2 a ((F a).edge_mem e r hr).1.1).1]
    · linarith [(h2 a' ((F a').vertex_mem_annulus p)).1,
        collarRadius_collarShrink_lt (G.edge_mem e r hr).1.1]
    · linarith [(h2 a' ((F a').vertex_mem_annulus p)).1, h3 x.1 ((V x.1).point x.2) hτ, hτ.1]
    · have hp := (F a').vertex_mem_annulus p
      have he := (F a).edge_mem e r hr
      obtain ⟨rfl, h⟩ := eq_of_outer_eq ⟨hp.1.le, hp.2.le⟩ ⟨he.1.1.1.le, he.1.1.2.le⟩ h'
      exact he.2 (.inl ⟨p, h⟩)
    · linarith [h3 x'.1 ((V x'.1).point x'.2) (τ := 3 / 8) (by norm_num),
        collarRadius_collarShrink_lt (G.edge_mem e r hr).1.1]
    · rw [h3 x'.1 _ (by norm_num), h3 x.1 _ hτ] at h''
      rw [if_neg (by linarith)] at hst
      linarith [ht.2]
    · linarith [h3 x'.1 ((V x'.1).point x'.2) (τ := 3 / 8) (by norm_num),
        (h2 a ((F a).edge_mem e r hr).1.1).1]
  · have := collarRadius_lt_two (insertion_edge_mem_holed E ht).1
    obtain ⟨x | x, rfl⟩ := (d.circlesEnd W).symm.surjective b
    · exact x.elim
    · rw [← hb, circlesValue_point, collarRadius_annulusPoint _ _ (by norm_num), sub_zero] at this
      exact this.false

end Links5.StringNet

end
