/-
A graph with annulus graphs inserted in its collars is made up of these graphs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.PartNear

/-!
# The parts of a graph with inserted annulus graphs

A graph with annulus graphs inserted in its collars consists of the graph pushed inwards along the
collars, the squeezed annulus graphs, and nodes between them.

## Main results

* `Links5.StringNet.insertion_agreeOutside_inner`: the pushed graph.
* `Links5.StringNet.insertion_agreeOutside_outer`: the squeezed graphs.
* `Links5.StringNet.insertion_vertex_ne`, `Links5.StringNet.exists_of_mem_insertion`: the points
  where they meet the nodes.
-/

open CategoryTheory MonoidalCategory Set Topology

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNets (mapData)
open Canon.StringNet

universe s v u

section Fintype

variable {S : Type s} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {B : BoundaryValue S C} {P E : Type} [Fintype P] [Fintype E]
  {vertex : P → S} {edge : E → ℝ → S} {source : E → P} {target : E → P ⊕ Fin B.size}
  {colour : E → C} {halfEdges : P → List (Canon.TangleEnd E)}
  {φ : ∀ p, 𝟙_ C ⟶ Canon.endsObject id ((halfEdges p).map fun a => (colour a.1, a.2))} (p : P)

/-- The half-edges at a vertex given by its index in a finite type. -/
theorem ofFintype_halfEdges :
    (GraphData.ofFintype vertex edge source target colour halfEdges φ).halfEdges
      (Fintype.equivFin P p) = (halfEdges p).map fun a => (Fintype.equivFin E a.1, a.2) :=
  congrArg (fun q => (halfEdges q).map fun a : E × Bool => (Fintype.equivFin E a.1, a.2))
    ((Fintype.equivFin P).symm_apply_apply p)

/-- The colour of a vertex given by its index in a finite type. -/
theorem exists_ofFintype_vertexColour :
    ∃ he : (halfEdges p).map (fun a => (colour a.1, a.2)) = (GraphData.ofFintype vertex edge source
        target colour halfEdges φ).ends (Fintype.equivFin P p),
      φ p ≫ eqToHom (congrArg (Canon.endsObject id) he) = (GraphData.ofFintype vertex edge source
        target colour halfEdges φ).vertexColour (Fintype.equivFin P p) := by
  have key : ∀ q, q = p → ∀ L, ∀ h : (halfEdges q).map (fun a => (colour a.1, a.2)) = L,
      ∃ he : (halfEdges p).map (fun a => (colour a.1, a.2)) = L,
        φ p ≫ eqToHom (congrArg (Canon.endsObject id) he) =
          φ q ≫ eqToHom (congrArg (Canon.endsObject id) h) := by
    rintro q rfl L h
    exact ⟨h, rfl⟩
  exact key _ ((Fintype.equivFin P).symm_apply_apply p) _
    (by simp [GraphData.ends, GraphData.ofFintype, Function.comp_def])

end Fintype

/-- Different boundary points have different legs. -/
theorem leg_injective {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] {o : Canon.SurfaceOrientation S} {U : Set S}
    {B : BoundaryValue S C} (G : ColouredGraph o U B) : Function.Injective G.leg := fun b b' h =>
  Sum.inr_injective ((G.target_leg b).symm.trans ((congrArg G.target h).trans (G.target_leg b')))

variable {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Canon.PivotalCategory C] {δ : Type} [Fintype δ]
  {o : Canon.SurfaceOrientation S} {U : Set S} {c : δ → ℂ → S} {α : Type} {B B' : BoundaryValue S C}
  {V W : δ → BoundaryValue Circle C} {pos : Fin B.size ≃ α ⊕ Σ a, Fin (V a).size}
  {hpos : ∀ x : Σ a, Fin (V a).size, B.colour (pos.symm (.inr x)) = (V x.1).colour x.2}
  {pos' : Fin B'.size ≃ α ⊕ Σ a, Fin (W a).size} {G : ColouredGraph o U B}
  {F : ∀ a, ColouredGraph Canon.SurfaceOrientation.plane annulus (annulusValue (V a) (W a))}

section Index

variable (c pos hpos pos' G F)

/-- The numbers of the vertices of a graph with inserted annulus graphs. -/
def insertedPlace : (Fin G.numVertices ⊕ Σ a, Fin (F a).numVertices) ⊕ (Σ a, Fin (V a).size) ≃
    Fin (collarInsertion c pos hpos pos' G F).numVertices :=
  Fintype.equivFin _

/-- The numbers of its edges. -/
def insertedArc : (Fin G.numEdges ⊕ Σ a, Fin (F a).numEdges) ≃
    Fin (collarInsertion c pos hpos pos' G F).numEdges :=
  Fintype.equivFin _

end Index

theorem insertion_edge_leg (x : Σ a, Fin (V a).size) :
    (collarInsertion c pos hpos pos' G F).edge (insertedArc c pos hpos pos' G F
      (.inl (G.leg (pos.symm (.inr x))))) =
      joinPaths (fun t => collarShrink c (G.edge (G.leg (pos.symm (.inr x))) t))
        fun t => c x.1 (annulusPoint ((V x.1).point x.2) (1 / 2 - t / 8)) := by
  refine (congrArg _ (Equiv.symm_apply_apply _ _)).trans ?_
  dsimp only
  rw [G.target_leg, Sum.elim_inr, pos.apply_symm_apply]
  rfl

theorem insertion_edge_of_ne {e : Fin G.numEdges}
    (h : ∀ x, G.target e ≠ .inr (pos.symm (.inr x))) :
    (collarInsertion c pos hpos pos' G F).edge (insertedArc c pos hpos pos' G F (.inl e)) =
      fun t => collarShrink c (G.edge e t) := by
  refine (congrArg _ (Equiv.symm_apply_apply _ _)).trans ?_
  dsimp only
  rcases he : G.target e with v | b
  · rfl
  · rcases hb : pos b with y | x
    · rw [Sum.elim_inr, hb]
      rfl
    · exact (h x (he.trans (congrArg _ (pos.eq_symm_apply.2 hb)))).elim

theorem insertion_edge_outerLeg (a : δ) (i : Fin (V a).size) :
    (collarInsertion c pos hpos pos' G F).edge (insertedArc c pos hpos pos' G F
      (.inr ⟨a, (F a).leg ((annulusEnd (V a) (W a)).symm (.inl i))⟩)) =
      joinPaths (fun t => c a (radialMap outerRadius
          ((F a).edge ((F a).leg ((annulusEnd (V a) (W a)).symm (.inl i))) t)))
        fun t => c a (annulusPoint ((V a).point i) (1 / 4 + t / 8)) := by
  refine (congrArg _ (Equiv.symm_apply_apply _ _)).trans ?_
  dsimp only
  rw [(F a).target_leg, Sum.elim_inr, Equiv.apply_symm_apply]
  rfl

theorem insertion_edge_outer_of_ne {a : δ} {e : Fin (F a).numEdges}
    (h : ∀ i, (F a).target e ≠ .inr ((annulusEnd (V a) (W a)).symm (.inl i))) :
    (collarInsertion c pos hpos pos' G F).edge (insertedArc c pos hpos pos' G F (.inr ⟨a, e⟩)) =
      fun t => c a (radialMap outerRadius ((F a).edge e t)) := by
  refine (congrArg _ (Equiv.symm_apply_apply _ _)).trans ?_
  dsimp only
  rcases he : (F a).target e with v | b
  · rfl
  · rcases hb : annulusEnd (V a) (W a) b with i | i
    · exact (h i (he.trans (congrArg _ (Equiv.eq_symm_apply _ |>.2 hb)))).elim
    · rw [Sum.elim_inr, hb]
      rfl

theorem insertion_vertex_inner (p : Fin G.numVertices) :
    (collarInsertion c pos hpos pos' G F).vertex (insertedPlace c pos hpos pos' G F
      (.inl (.inl p))) = collarShrink c (G.vertex p) :=
  congrArg _ (Equiv.symm_apply_apply _ _)

theorem insertion_vertex_outer (p : Σ a, Fin (F a).numVertices) :
    (collarInsertion c pos hpos pos' G F).vertex (insertedPlace c pos hpos pos' G F
      (.inl (.inr p))) = c p.1 (radialMap outerRadius ((F p.1).vertex p.2)) :=
  congrArg _ (Equiv.symm_apply_apply _ _)

theorem insertion_vertex_junction (x : Σ a, Fin (V a).size) :
    (collarInsertion c pos hpos pos' G F).vertex (insertedPlace c pos hpos pos' G F (.inr x)) =
      c x.1 (annulusPoint ((V x.1).point x.2) (3 / 8)) :=
  congrArg _ (Equiv.symm_apply_apply _ _)

theorem insertion_colour_inner (e : Fin G.numEdges) : (collarInsertion c pos hpos pos' G F).colour
    (insertedArc c pos hpos pos' G F (.inl e)) = G.colour e :=
  congrArg _ (Equiv.symm_apply_apply _ _)

theorem insertion_colour_outer (e : Σ a, Fin (F a).numEdges) :
    (collarInsertion c pos hpos pos' G F).colour (insertedArc c pos hpos pos' G F (.inr e)) =
      (F e.1).colour e.2 :=
  congrArg _ (Equiv.symm_apply_apply _ _)

theorem insertion_halfEdges_inner (p : Fin G.numVertices) :
    (collarInsertion c pos hpos pos' G F).halfEdges
      (insertedPlace c pos hpos pos' G F (.inl (.inl p))) =
      (G.halfEdges p).map fun a => (insertedArc c pos hpos pos' G F (.inl a.1), a.2) :=
  (ofFintype_halfEdges _).trans List.map_map

theorem insertion_halfEdges_outer (p : Σ a, Fin (F a).numVertices) :
    (collarInsertion c pos hpos pos' G F).halfEdges
      (insertedPlace c pos hpos pos' G F (.inl (.inr p))) =
      ((F p.1).halfEdges p.2).map fun a => (insertedArc c pos hpos pos' G F (.inr ⟨p.1, a.1⟩),
        a.2) :=
  (ofFintype_halfEdges _).trans List.map_map

theorem insertion_halfEdges_junction (x : Σ a, Fin (V a).size) :
    (collarInsertion c pos hpos pos' G F).halfEdges (insertedPlace c pos hpos pos' G F (.inr x)) =
      [(insertedArc c pos hpos pos' G F (.inl (G.leg (pos.symm (.inr x)))), false),
      (insertedArc c pos hpos pos' G F (.inr ⟨x.1, (F x.1).leg
        ((annulusEnd (V x.1) (W x.1)).symm (.inl x.2))⟩), false)] :=
  ofFintype_halfEdges _

theorem insertion_vertexColour_junction (x : Σ a, Fin (V a).size) :
    ∃ he : [((V x.1).colour x.2, false), (((V x.1).colour x.2)ᘁ, false)] =
        (collarInsertion c pos hpos pos' G F).ends (insertedPlace c pos hpos pos' G F (.inr x)),
      junctionColour ((V x.1).colour x.2) ≫ eqToHom (congrArg (Canon.endsObject id) he) =
        (collarInsertion c pos hpos pos' G F).vertexColour
          (insertedPlace c pos hpos pos' G F (.inr x)) := by
  refine exists_eqToHom_trans ?_ (exists_ofFintype_vertexColour _)
  exact ⟨by simp [ColouredGraph.colour_leg, hpos], rfl⟩

omit [TopologicalSpace S] [Fintype δ] in
/-- Points of the collars are pushed inwards along them. -/
theorem collarShrink_apply (hc : InjOn (fun x : δ × ℂ => c x.1 x.2) (univ ×ˢ closedAnnulus)) (a : δ)
    {z : ℂ} (hz : z ∈ closedAnnulus) :
    collarShrink c (c a z) = c a (radialMap innerRadius z) := by
  have h : ∃ b w, w ∈ closedAnnulus ∧ c b w = c a z := ⟨a, z, hz, rfl⟩
  rw [collarShrink, dif_pos h]
  exact congrArg (fun x : δ × ℂ => c x.1 (radialMap innerRadius x.2))
    (hc (x₁ := (h.choose, h.choose_spec.choose)) (x₂ := (a, z))
      ⟨mem_univ _, h.choose_spec.choose_spec.1⟩ ⟨mem_univ _, hz⟩ h.choose_spec.choose_spec.2)

/-- The straight end of a leg to an inserted graph. -/
theorem insertion_edge_leg_end
    (hc : InjOn (fun x : δ × ℂ => c x.1 x.2) (univ ×ˢ closedAnnulus)) (a : δ) {i : Fin (V a).size}
    (hB : B.point (pos.symm (.inr ⟨a, i⟩)) = c a (annulusPoint ((V a).point i) 0)) {t : ℝ}
    (ht : 0 ≤ t) : (collarInsertion c pos hpos pos' G F).edge
        (insertedArc c pos hpos pos' G F (.inl (G.leg (pos.symm (.inr ⟨a, i⟩)))))
        (1 / 2 + 1 / 2 * t) =
      c a (annulusPoint ((V a).point i) (1 / 2 - t / 8)) := by
  rw [insertion_edge_leg ⟨a, i⟩, joinPaths]
  rcases ht.eq_or_lt with rfl | ht
  · rw [if_pos (by norm_num), mul_zero, add_zero, mul_one_div_cancel two_ne_zero, G.edge_one,
      G.target_leg, Sum.elim_inr, hB, collarShrink_apply hc a, radialMap_annulusPoint _ _
        (by norm_num), sub_zero, (innerRadius_mem (r := 1)).2.2.2]
    · norm_num
    · rw [closedAnnulus, mem_ofPred, norm_annulusPoint _ (by norm_num)]
      norm_num
  · rw [if_neg (by linarith), show 2 * (1 / 2 + 1 / 2 * t) - 1 = t by ring]

/-- The straight end of a leg of an inserted graph to the graph. -/
theorem insertion_edge_outerLeg_end (a : δ) (i : Fin (V a).size) {t : ℝ} (ht : 0 ≤ t) :
    (collarInsertion c pos hpos pos' G F).edge (insertedArc c pos hpos pos' G F
        (.inr ⟨a, (F a).leg ((annulusEnd (V a) (W a)).symm (.inl i))⟩)) (1 / 2 + 1 / 2 * t) =
      c a (annulusPoint ((V a).point i) (1 / 4 + t / 8)) := by
  rw [insertion_edge_outerLeg a i, joinPaths]
  rcases ht.eq_or_lt with rfl | ht
  · rw [if_pos (by norm_num), mul_zero, add_zero, mul_one_div_cancel two_ne_zero, (F a).edge_one,
      (F a).target_leg, Sum.elim_inr, annulusValue_point, Sum.elim_inl, radialMap_annulusPoint _ _
        (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, (outerRadius_mem (r := 1)).2.2.1]
    norm_num
  · rw [if_neg (by linarith), show 2 * (1 / 2 + 1 / 2 * t) - 1 = t by ring]

/-- An edge of the graph is pushed inwards. A leg to one of the inserted graphs is continued. -/
theorem insertion_edge_inner (e : Fin G.numEdges) : ∃ s ∈ Ioc (0 : ℝ) 1,
    (∀ v, G.target e = .inl v → s = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (collarInsertion c pos hpos pos' G F).edge
        (insertedArc c pos hpos pos' G F (.inl e)) (s * t) = collarShrink c (G.edge e t)) ∧
        ∀ t ∈ Ioc s 1, ∃ x, e = G.leg (pos.symm (.inr x)) ∧ 1 / 2 < t ∧
          (collarInsertion c pos hpos pos' G F).edge (insertedArc c pos hpos pos' G F (.inl e)) t =
            c x.1 (annulusPoint ((V x.1).point x.2) (5 / 8 - t / 4)) := by
  by_cases h : ∃ x, G.target e = .inr (pos.symm (.inr x))
  · obtain ⟨x, hx⟩ := h
    obtain rfl : e = G.leg (pos.symm (.inr x)) :=
      (G.existsUnique_leg _).unique hx (G.target_leg _)
    refine ⟨1 / 2, by norm_num, fun v hv => (Sum.inr_ne_inl (hx.symm.trans hv)).elim,
      fun t ht => ?_, fun t ht => ⟨x, rfl, ht.1, ?_⟩⟩
    · rw [insertion_edge_leg, joinPaths, if_pos (by linarith [ht.2]),
        show 2 * (1 / 2 * t) = t by ring]
    · rw [insertion_edge_leg, joinPaths, if_neg ht.1.not_ge,
        show 1 / 2 - (2 * t - 1) / 8 = 5 / 8 - t / 4 by ring]
  · rw [insertion_edge_of_ne (not_exists.1 h)]
    exact ⟨1, by norm_num, fun _ _ => rfl, fun t _ => by rw [one_mul],
      fun t ht => (ht.1.not_ge ht.2).elim⟩

/-- An edge of an inserted graph is squeezed outwards. A leg to the graph is continued. -/
theorem insertion_edge_outer (a : δ) (e : Fin (F a).numEdges) : ∃ s ∈ Ioc (0 : ℝ) 1,
    (∀ v, (F a).target e = .inl v → s = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (collarInsertion c pos hpos pos' G F).edge
        (insertedArc c pos hpos pos' G F (.inr ⟨a, e⟩)) (s * t) =
        c a (radialMap outerRadius ((F a).edge e t))) ∧
        ∀ t ∈ Ioc s 1, ∃ i, e = (F a).leg ((annulusEnd (V a) (W a)).symm (.inl i)) ∧ 1 / 2 < t ∧
          (collarInsertion c pos hpos pos' G F).edge (insertedArc c pos hpos pos' G F (.inr ⟨a, e⟩))
            t = c a (annulusPoint ((V a).point i) (1 / 8 + t / 4)) := by
  by_cases h : ∃ i, (F a).target e = .inr ((annulusEnd (V a) (W a)).symm (.inl i))
  · obtain ⟨i, hi⟩ := h
    obtain rfl : e = (F a).leg ((annulusEnd (V a) (W a)).symm (.inl i)) :=
      ((F a).existsUnique_leg _).unique hi ((F a).target_leg _)
    refine ⟨1 / 2, by norm_num, fun v hv => (Sum.inr_ne_inl (hi.symm.trans hv)).elim,
      fun t ht => ?_, fun t ht => ⟨i, rfl, ht.1, ?_⟩⟩
    · rw [insertion_edge_outerLeg, joinPaths, if_pos (by linarith [ht.2]),
        show 2 * (1 / 2 * t) = t by ring]
    · rw [insertion_edge_outerLeg, joinPaths, if_neg ht.1.not_ge,
        show 1 / 4 + (2 * t - 1) / 8 = 1 / 8 + t / 4 by ring]
  · rw [insertion_edge_outer_of_ne (not_exists.1 h)]
    exact ⟨1, by norm_num, fun _ _ => rfl, fun t _ => by rw [one_mul],
      fun t ht => (ht.1.not_ge ht.2).elim⟩

/-- A point of the pushed graph or of one of its continued legs. -/
theorem insertion_edge_inner_mem (e : Fin G.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (collarInsertion c pos hpos pos' G F).edge (insertedArc c pos hpos pos' G F (.inl e)) t ∈
        range (collarShrink c) ∨
      ∃ x, e = G.leg (pos.symm (.inr x)) ∧ 1 / 2 < t ∧
        (collarInsertion c pos hpos pos' G F).edge (insertedArc c pos hpos pos' G F (.inl e)) t =
          c x.1 (annulusPoint ((V x.1).point x.2) (5 / 8 - t / 4)) := by
  obtain ⟨s, hs, -, h, h'⟩ := insertion_edge_inner (c := c) (pos := pos) (hpos := hpos)
    (pos' := pos') (G := G) (F := F) e
  rcases le_or_gt t s with hts | hts
  · exact .inl ⟨_, (h _ ⟨div_nonneg ht.1 hs.1.le, (div_le_one hs.1).2 hts⟩).symm.trans
      (congrArg _ (mul_div_cancel₀ t hs.1.ne'))⟩
  · exact .inr (h' t ⟨hts, ht.2⟩)

/-- A point of the squeezed graphs or of their continued legs. -/
theorem insertion_edge_outer_mem (a : δ) (e : Fin (F a).numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ z, ‖z‖ ∈ Icc (7 / 4 : ℝ) 2 ∧ (collarInsertion c pos hpos pos' G F).edge
      (insertedArc c pos hpos pos' G F (.inr ⟨a, e⟩)) t = c a z) ∨
      ∃ i, e = (F a).leg ((annulusEnd (V a) (W a)).symm (.inl i)) ∧ 1 / 2 < t ∧
        (collarInsertion c pos hpos pos' G F).edge (insertedArc c pos hpos pos' G F (.inr ⟨a, e⟩))
          t = c a (annulusPoint ((V a).point i) (1 / 8 + t / 4)) := by
  obtain ⟨s, hs, -, h, h'⟩ := insertion_edge_outer (c := c) (pos := pos) (hpos := hpos)
    (pos' := pos') (G := G) (F := F) a e
  rcases le_or_gt t s with hts | hts
  · have hI : t / s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hs.1.le, (div_le_one hs.1).2 hts⟩
    refine .inl ⟨_, ?_, (congrArg _ (mul_div_cancel₀ t hs.1.ne')).symm.trans (h _ hI)⟩
    rw [norm_radialMap isRadiusChange_outerRadius]
    exact outerRadius_mem.1 ((F a).edge_mem_closedAnnulus e hI)
  · exact .inr (h' t ⟨hts, ht.2⟩)

omit [Canon.PivotalCategory C] [Fintype δ] in
theorem norm_insertion_vertex_outer (p : Σ a, Fin (F a).numVertices) :
    ‖radialMap outerRadius ((F p.1).vertex p.2)‖ ∈ Ioo (7 / 4 : ℝ) 2 := by
  rw [norm_radialMap isRadiusChange_outerRadius]
  exact outerRadius_mem.2.1 ((F p.1).vertex_mem_annulus p.2)

variable [Preadditive C]

/-- **The pushed graph** in a graph with inserted annulus graphs. -/
theorem insertion_agreeOutside_inner {N : Set S}
    (hN : ∀ a z, ‖z‖ ∈ Icc (3 / 2 : ℝ) 2 → c a z ∉ N)
    (hB : ∀ b, collarShrink c (B.point b) ∉ N) (hB' : ∀ b, B'.point b ∉ N) :
    (mapData (collarShrink c) (closeData G.toGraphData)).AgreeOutside
      (closeData (collarInsertion c pos hpos pos' G F)) Nᶜ := by
  choose s hs hs1 he he' using fun e => insertion_edge_inner (c := c) (pos := pos) (hpos := hpos)
    (pos' := pos') (G := G) (F := F) e
  have key : ∀ v, IsPartVertex (mapData (collarShrink c) (closeData G.toGraphData))
    (closeData (collarInsertion c pos hpos pos' G F))
      (fun e => insertedArc c pos hpos pos' G F (.inl e)) s 0 (Fin.castAdd _ v)
        (Fin.castAdd _ (insertedPlace c pos hpos pos' G F (.inl (.inl v)))) :=
    fun v => isPartVertex_close (insertion_vertex_inner v) (insertion_halfEdges_inner v)
      (exists_eqToHom_trans ⟨by simp [Function.comp_def], rfl⟩
        (exists_ofFintype_vertexColour _)) fun x hx => by
        obtain ⟨e, _ | _⟩ := x
        · exact (zero_add _).trans (hs1 e v ((G.mem_halfEdges v (e, false)).1 hx))
        · rfl
  refine agreeOutside_of_parts (f := fun e => insertedArc c pos hpos pos' G F (.inl e)) (a := s)
    (b := 0) ((insertedArc c pos hpos pos' G F).injective.comp Sum.inl_injective)
    (fun e => (hs e).1) (fun e => le_rfl) (fun e => (zero_add _).trans_le (hs e).2)
    insertion_colour_inner
    (fun e t ht => (congrArg ((collarInsertion c pos hpos pos' G F).edge _) (zero_add _)).trans
      (he e t ht))
    (fun e' t ht h => ?_) (fun v hv => ?_) fun v' hv' => ?_
  · obtain ⟨e | ⟨a, e⟩, rfl⟩ := (insertedArc c pos hpos pos' G F).surjective e'
    · refine ⟨e, rfl, ht.1.le, ?_⟩
      by_contra hts
      obtain ⟨x, -, h2, he⟩ := he' e t ⟨by simpa using hts, ht.2.le⟩
      refine hN _ _ ?_ (mem_of_eq_of_mem he.symm h)
      rw [norm_annulusPoint _ (by linarith)]
      constructor <;> linarith [ht.2]
    · rcases insertion_edge_outer_mem (c := c) (pos := pos) (hpos := hpos) (pos' := pos') (G := G)
        (F := F) a e (Ioo_subset_Icc_self ht) with ⟨z, hz, he⟩ | ⟨i, -, h2, he⟩
      · exact (hN a z ⟨le_trans (by norm_num) hz.1, hz.2⟩ (mem_of_eq_of_mem he.symm h)).elim
      · refine (hN _ _ ?_ (mem_of_eq_of_mem he.symm h)).elim
        rw [norm_annulusPoint _ (by linarith [ht.2])]
        constructor <;> linarith [ht.2]
  · induction v using Fin.addCases with
    | left v => exact ⟨_, key v⟩
    | right b => exact (hB b (mem_of_eq_of_mem
        (congrArg _ (Fin.append_right G.vertex B.point b)).symm hv)).elim
  · induction v' using Fin.addCases with
    | left v' =>
      have hv' : (collarInsertion c pos hpos pos' G F).vertex v' ∈ N := mem_of_eq_of_mem
        (Fin.append_left _ B'.point v').symm hv'
      obtain ⟨(v | v) | x, rfl⟩ := (insertedPlace c pos hpos pos' G F).surjective v'
      · exact ⟨_, key v⟩
      · have := norm_insertion_vertex_outer (F := F) v
        exact (hN _ _ ⟨le_trans (by norm_num) this.1.le, this.2.le⟩
          (mem_of_eq_of_mem (insertion_vertex_outer v).symm hv')).elim
      · refine (hN _ _ ?_ (mem_of_eq_of_mem (insertion_vertex_junction x).symm hv')).elim
        rw [norm_annulusPoint _ (by norm_num)]
        norm_num
    | right b => exact (hB' b (mem_of_eq_of_mem (Fin.append_right _ B'.point b).symm hv')).elim

section Collar

variable (hc : InjOn (fun x : δ × ℂ => c x.1 x.2) (univ ×ˢ closedAnnulus)) {I : Set ℝ}
include hc

omit [TopologicalSpace S] [Fintype δ] in
/-- The points of a part of a collar have their radii there. -/
theorem radius_mem_of_mem (hI : I ⊆ Icc 1 2) {a a' : δ} {z : ℂ} (hz : ‖z‖ ∈ Icc (1 : ℝ) 2)
    (h : c a' z ∈ c a '' {z | ‖z‖ ∈ I}) : a' = a ∧ ‖z‖ ∈ I := by
  obtain ⟨w, hw, hwz⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hc (x₁ := (a, w)) (x₂ := (a', z)) ⟨mem_univ _, hI hw⟩
    ⟨mem_univ _, hz⟩ hwz)
  exact ⟨rfl, hw⟩

omit [TopologicalSpace S] [Fintype δ] in
/-- The points that are pushed to a point of a collar. -/
theorem exists_of_collarShrink_eq {x : S} {a : δ} {z : ℂ} (hz : z ∈ closedAnnulus)
    (h : collarShrink c x = c a z) :
    ∃ w ∈ closedAnnulus, c a w = x ∧ radialMap innerRadius w = z := by
  rw [collarShrink] at h
  split_ifs at h with he
  · have hn := innerRadius_mem.1 he.choose_spec.choose_spec.1
    rw [← norm_radialMap isRadiusChange_innerRadius] at hn
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hc (x₁ := (he.choose, _)) (x₂ := (a, z))
      ⟨mem_univ _, hn.1, hn.2.trans (by norm_num)⟩ ⟨mem_univ _, hz⟩ h)
    exact ⟨_, he.choose_spec.choose_spec.1, (congrArg (fun b => c b he.choose_spec.choose)
      h1).symm.trans he.choose_spec.choose_spec.2, h2⟩
  · exact (he ⟨a, z, hz, h.symm⟩).elim

omit [TopologicalSpace S] [Fintype δ] in
/-- Points that are pushed inwards are not in the outer halves of the collars. -/
theorem collarShrink_notMem (hI : I ⊆ Ioc (3 / 2) 2) (a : δ) (x : S) :
    collarShrink c x ∉ c a '' {z | ‖z‖ ∈ I} := by
  rintro ⟨z, hz, h⟩
  obtain ⟨w, hw, -, rfl⟩ := exists_of_collarShrink_eq hc
    ⟨le_trans (by norm_num) (hI hz).1.le, (hI hz).2⟩ h.symm
  have hz := (hI hz).1
  rw [norm_radialMap isRadiusChange_innerRadius] at hz
  exact hz.not_ge (innerRadius_mem.1 hw).2

/-- **The squeezed graphs** in a graph with inserted annulus graphs. -/
theorem insertion_agreeOutside_outer (a : δ)
    (hB' : ∀ b, B'.point b ∉ c a '' {z | ‖z‖ ∈ Ioo (7 / 4 : ℝ) 2}) :
    (mapData (c a ∘ radialMap outerRadius) (closeData (F a).toGraphData)).AgreeOutside
      (closeData (collarInsertion c pos hpos pos' G F))
        (c a '' {z | ‖z‖ ∈ Ioo (7 / 4 : ℝ) 2})ᶜ := by
  choose s hs hs1 he he' using fun e => insertion_edge_outer (c := c) (pos := pos) (hpos := hpos)
    (pos' := pos') (G := G) (F := F) a e
  have hI : Ioo (7 / 4 : ℝ) 2 ⊆ Ioc (3 / 2) 2 := fun r hr => ⟨lt_trans (by norm_num) hr.1, hr.2.le⟩
  have hI' : Ioo (7 / 4 : ℝ) 2 ⊆ Icc 1 2 := fun r hr => ⟨le_trans (by norm_num) hr.1.le, hr.2.le⟩
  have key : ∀ v, IsPartVertex (mapData (c a ∘ radialMap outerRadius)
      (closeData (F a).toGraphData)) (closeData (collarInsertion c pos hpos pos' G F))
        (fun e => insertedArc c pos hpos pos' G F (.inr ⟨a, e⟩)) s 0
        (Fin.castAdd _ v) (Fin.castAdd _ (insertedPlace c pos hpos pos' G F
          (.inl (.inr ⟨a, v⟩)))) :=
    fun v => isPartVertex_close (insertion_vertex_outer _) (insertion_halfEdges_outer _)
      (exists_eqToHom_trans ⟨by simp [Function.comp_def], rfl⟩
        (exists_ofFintype_vertexColour _)) fun x hx => by
        obtain ⟨e, _ | _⟩ := x
        · exact (zero_add _).trans (hs1 e v (((F a).mem_halfEdges v (e, false)).1 hx))
        · rfl
  refine agreeOutside_of_parts (f := fun e => insertedArc c pos hpos pos' G F (.inr ⟨a, e⟩))
    (a := s) (b := 0)
    ((insertedArc c pos hpos pos' G F).injective.comp (Sum.inr_injective.comp sigma_mk_injective))
    (fun e => (hs e).1) (fun e => le_rfl) (fun e => (zero_add _).trans_le (hs e).2)
    (fun e => insertion_colour_outer _)
    (fun e t ht => (congrArg ((collarInsertion c pos hpos pos' G F).edge _) (zero_add _)).trans
      (he e t ht))
    (fun e' t ht h => ?_) (fun v hv => ?_) fun v' hv' => ?_
  · obtain ⟨e | ⟨a', e⟩, rfl⟩ := (insertedArc c pos hpos pos' G F).surjective e'
    · rcases insertion_edge_inner_mem (c := c) (pos := pos) (hpos := hpos) (pos' := pos') (G := G)
        (F := F) e (Ioo_subset_Icc_self ht) with ⟨y, he⟩ | ⟨x, -, h2, he⟩
      · exact (collarShrink_notMem hc hI a y (mem_of_eq_of_mem he h)).elim
      · have hn := norm_annulusPoint ((V x.1).point x.2) (show 5 / 8 - t / 4 ≤ 2 by linarith)
        have := (radius_mem_of_mem hc hI' (a := a) (hn ▸ ⟨by linarith, by linarith [ht.2]⟩)
          (mem_of_eq_of_mem he.symm h)).2.1
        rw [hn] at this
        linarith [ht.2]
    · rcases insertion_edge_outer_mem (c := c) (pos := pos) (hpos := hpos) (pos' := pos') (G := G)
        (F := F) a' e (Ioo_subset_Icc_self ht) with ⟨z, hz, he⟩ | ⟨i, -, h2, he⟩
      · obtain ⟨rfl, -⟩ := radius_mem_of_mem hc hI' (a := a) ⟨le_trans (by norm_num) hz.1, hz.2⟩
          (mem_of_eq_of_mem he.symm h)
        refine ⟨e, rfl, ht.1.le, ?_⟩
        by_contra hts
        obtain ⟨i, -, h2, he⟩ := he' e t ⟨by simpa using hts, ht.2.le⟩
        have hn := norm_annulusPoint ((V a').point i) (show 1 / 8 + t / 4 ≤ 2 by linarith [ht.2])
        have := (radius_mem_of_mem hc hI' (a := a') (hn ▸ ⟨by linarith [ht.2], by linarith⟩)
          (mem_of_eq_of_mem he.symm h)).2.1
        rw [hn] at this
        linarith
      · have hn := norm_annulusPoint ((V a').point i) (show 1 / 8 + t / 4 ≤ 2 by linarith [ht.2])
        have := (radius_mem_of_mem hc hI' (a := a) (hn ▸ ⟨by linarith [ht.2], by linarith⟩)
          (mem_of_eq_of_mem he.symm h)).2.1
        rw [hn] at this
        linarith
  · induction v using Fin.addCases with
    | left v => exact ⟨_, key v⟩
    | right b =>
      have hb : ‖radialMap outerRadius ((annulusValue (V a) (W a)).point b)‖ = 7 / 4 ∨
          ‖radialMap outerRadius ((annulusValue (V a) (W a)).point b)‖ = 2 := by
        rw [norm_radialMap isRadiusChange_outerRadius]
        rcases norm_annulusValue_point b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
        · exact .inl (outerRadius_mem (r := 1)).2.2.1
        · exact .inr (outerRadius_mem (r := 1)).2.2.2
      have := (radius_mem_of_mem hc hI' (a := a) (a' := a)
        (by rcases hb with h | h <;> rw [h] <;> norm_num) (mem_of_eq_of_mem
          (congrArg (c a ∘ radialMap outerRadius) (Fin.append_right (F a).vertex _ b)).symm hv)).2
      exact (hb.elim this.1.ne' this.2.ne).elim
  · induction v' using Fin.addCases with
    | left v' =>
      have hv' : (collarInsertion c pos hpos pos' G F).vertex v' ∈
          c a '' {z | ‖z‖ ∈ Ioo (7 / 4 : ℝ) 2} :=
        mem_of_eq_of_mem (Fin.append_left _ B'.point v').symm hv'
      obtain ⟨(v | ⟨a', v⟩) | x, rfl⟩ := (insertedPlace c pos hpos pos' G F).surjective v'
      · exact (collarShrink_notMem hc hI a _
          (mem_of_eq_of_mem (insertion_vertex_inner v).symm hv')).elim
      · have := norm_insertion_vertex_outer (F := F) ⟨a', v⟩
        obtain ⟨rfl, -⟩ := radius_mem_of_mem hc hI' (a := a) (a' := a') (hI' this)
          (mem_of_eq_of_mem (insertion_vertex_outer ⟨a', v⟩).symm hv')
        exact ⟨_, key v⟩
      · have hn := norm_annulusPoint ((V x.1).point x.2) (show (3 / 8 : ℝ) ≤ 2 by norm_num)
        have := (radius_mem_of_mem hc hI' (a := a) (hn ▸ by norm_num)
          (mem_of_eq_of_mem (insertion_vertex_junction x).symm hv')).2.1
        rw [hn] at this
        norm_num at this
    | right b => exact (hB' b (mem_of_eq_of_mem (Fin.append_right _ B'.point b).symm hv')).elim

omit [TopologicalSpace S] [Fintype δ] in
/-- The points that are pushed to the circles where parts meet. -/
theorem exists_of_collarShrink_meet {x : S} {a : δ} {z : ℂ} (hz : ‖z‖ = 3 / 2 ∨ ‖z‖ = 7 / 4)
    (h : collarShrink c x = c a z) :
    ∃ w, ‖w‖ = 2 ∧ x = c a w ∧ ‖z‖ = 3 / 2 ∧ radialMap innerRadius w = z := by
  have hz' : z ∈ closedAnnulus := by
    constructor <;> rcases hz with h | h <;> rw [h] <;> norm_num
  obtain ⟨w, hw, rfl, rfl⟩ := exists_of_collarShrink_eq hc hz' h
  rw [norm_radialMap isRadiusChange_innerRadius] at hz ⊢
  have h2 : innerRadius ‖w‖ = 3 / 2 := hz.resolve_right fun h =>
    absurd (innerRadius_mem.1 hw).2 (by rw [h]; norm_num)
  exact ⟨w, isRadiusChange_innerRadius.strictMono.injective
    (h2.trans (innerRadius_mem (r := 1)).2.2.2.symm), rfl, h2, rfl⟩

omit [TopologicalSpace S] [Fintype δ] in
theorem eq_of_collar_eq {a a' : δ} {z w : ℂ} (hz : ‖z‖ = 3 / 2 ∨ ‖z‖ = 7 / 4)
    (hw : ‖w‖ ∈ Icc (1 : ℝ) 2) (h : c a' w = c a z) : a' = a ∧ w = z :=
  Prod.mk.inj (hc (x₁ := (_, _)) (x₂ := (a, z)) ⟨mem_univ _, hw⟩ ⟨mem_univ _, by
    constructor <;> rcases hz with h | h <;> rw [h] <;> norm_num⟩ h)

omit [Preadditive C] in
/-- **Where the parts meet** there are no vertices. -/
theorem insertion_vertex_ne (hU : ∀ a z, ‖z‖ = 2 → c a z ∉ U)
    (v : Fin (collarInsertion c pos hpos pos' G F).numVertices) {a : δ} {z : ℂ}
    (hz : ‖z‖ = 3 / 2 ∨ ‖z‖ = 7 / 4) :
    (collarInsertion c pos hpos pos' G F).vertex v ≠ c a z := fun hv => by
  obtain ⟨(v | v) | x, rfl⟩ := (insertedPlace c pos hpos pos' G F).surjective v
  · obtain ⟨w, hw, he, -⟩ := exists_of_collarShrink_meet hc hz
      ((insertion_vertex_inner v).symm.trans hv)
    obtain ⟨g, hg, ⟨y, hy, hyv⟩, -⟩ := G.star v
    exact hU a w hw (he ▸ hyv ▸ (hg.mapsTo hy).1)
  · have hn := norm_insertion_vertex_outer (F := F) v
    obtain ⟨-, rfl⟩ := eq_of_collar_eq hc hz ⟨le_trans (by norm_num) hn.1.le, hn.2.le⟩
      ((insertion_vertex_outer v).symm.trans hv)
    rcases hz with h | h <;> rw [h] at hn <;> norm_num at hn
  · have hn := norm_annulusPoint ((V x.1).point x.2) (show (3 / 8 : ℝ) ≤ 2 by norm_num)
    obtain ⟨-, rfl⟩ := eq_of_collar_eq hc hz (hn ▸ by norm_num)
      ((insertion_vertex_junction x).symm.trans hv)
    rw [hn] at hz
    norm_num at hz

/-- **Where the parts meet** there are only points of continued legs. -/
theorem exists_of_mem_insertion (hU : ∀ a z, ‖z‖ = 2 → c a z ∉ U)
    (hB : ∀ b a z, ‖z‖ = 2 → B.point b = c a z → ∃ i, annulusPoint ((V a).point i) 0 = z) {a : δ}
    {z : ℂ} (hz : ‖z‖ = 3 / 2 ∨ ‖z‖ = 7 / 4) (hB' : ∀ b, B'.point b ≠ c a z)
    (h : c a z ∈ (closeData (collarInsertion c pos hpos pos' G F)).support) :
    ∃ i, annulusPoint ((V a).point i) (2 - ‖z‖) = z := by
  have hvU : ∀ v, G.vertex v ∈ U := fun v =>
    let ⟨_, hg, ⟨_, hw, hwv⟩, _⟩ := G.star v
    (hwv ▸ hg.mapsTo hw).1
  rcases h with ⟨v, hv⟩ | h
  · induction v using Fin.addCases with
    | left v =>
      exact (insertion_vertex_ne hc hU v hz ((Fin.append_left _ B'.point v).symm.trans hv)).elim
    | right b => exact (hB' b ((Fin.append_right _ B'.point b).symm.trans hv)).elim
  · obtain ⟨e', t, ht, h⟩ := mem_iUnion.1 h
    obtain ⟨e | ⟨a', e⟩, rfl⟩ := (insertedArc c pos hpos pos' G F).surjective e'
    · obtain ⟨s, hs, -, hin, hout⟩ := insertion_edge_inner (c := c) (pos := pos) (hpos := hpos)
        (pos' := pos') (G := G) (F := F) e
      rcases le_or_gt t s with hts | hts
      · have hr : t / s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hs.1.le, (div_le_one hs.1).2 hts⟩
        obtain ⟨w, hw, he, h2, rfl⟩ := exists_of_collarShrink_meet hc hz ((hin _ hr).symm.trans
          ((congrArg _ (mul_div_cancel₀ t hs.1.ne')).trans h))
        rcases hr.2.eq_or_lt with h1 | h1
        · rw [h1, G.edge_one] at he
          rcases hb : G.target e with v | b <;> rw [hb] at he
          · exact (hU a w hw (he ▸ hvU v)).elim
          · obtain ⟨i, rfl⟩ := hB b a w hw he
            refine ⟨i, ?_⟩
            rw [h2, radialMap_annulusPoint _ _ (by norm_num), sub_zero,
              (innerRadius_mem (r := 1)).2.2.2]
        · refine (hU a w hw (he ▸ ?_)).elim
          rcases hr.1.eq_or_lt with h0 | h0
          · rw [← h0, G.edge_zero]
            exact hvU _
          · exact (G.edge_mem e _ ⟨h0, h1⟩).1.1
      · obtain ⟨x, -, h2, he⟩ := hout t ⟨hts, ht.2⟩
        have hn := norm_annulusPoint ((V x.1).point x.2) (show 5 / 8 - t / 4 ≤ 2 by linarith)
        obtain ⟨-, rfl⟩ := eq_of_collar_eq hc hz (hn ▸ ⟨by linarith, by linarith [ht.2]⟩)
          (he.symm.trans h)
        rw [hn] at hz
        rcases hz with h | h <;> linarith [ht.2]
    · obtain ⟨s, hs, -, hin, hout⟩ := insertion_edge_outer (c := c) (pos := pos) (hpos := hpos)
        (pos' := pos') (G := G) (F := F) a' e
      rcases le_or_gt t s with hts | hts
      · have hr : t / s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hs.1.le, (div_le_one hs.1).2 hts⟩
        have hn := outerRadius_mem.1 ((F a').edge_mem_closedAnnulus e hr)
        rw [← norm_radialMap isRadiusChange_outerRadius] at hn
        obtain ⟨rfl, rfl⟩ := eq_of_collar_eq hc hz ⟨le_trans (by norm_num) hn.1, hn.2⟩
          ((hin _ hr).symm.trans ((congrArg _ (mul_div_cancel₀ t hs.1.ne')).trans h))
        have h2 := hz.resolve_left fun h => absurd hn.1 (by rw [h]; norm_num)
        rw [norm_radialMap isRadiusChange_outerRadius] at h2
        have h3 := isRadiusChange_outerRadius.strictMono.injective
          (h2.trans (outerRadius_mem (r := 1)).2.2.1.symm)
        have h1 : t / s = 1 := hr.2.eq_of_not_lt fun h1 =>
          ((F a').edge_mem_annulus e ⟨hr.1, h1⟩).1.ne' h3
        rw [h1, (F a').edge_one] at h3 ⊢
        rcases hb : (F a').target e with v | b <;> rw [hb] at h3
        · exact (((F a').vertex_mem_annulus v).1.ne' h3).elim
        · rcases norm_annulusValue_point b with ⟨-, i, rfl⟩ | ⟨h4, -⟩
          · refine ⟨i, ?_⟩
            rw [Sum.elim_inr, annulusValue_point, Sum.elim_inl, radialMap_annulusPoint _ _
              (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, (outerRadius_mem (r := 1)).2.2.1,
              norm_annulusPoint _ (by norm_num)]
            norm_num
          · exact absurd (h4.symm.trans h3) (by norm_num)
      · obtain ⟨i, -, h2, he⟩ := hout t ⟨hts, ht.2⟩
        have hn := norm_annulusPoint ((V a').point i) (show 1 / 8 + t / 4 ≤ 2 by linarith [ht.2])
        obtain ⟨-, rfl⟩ := eq_of_collar_eq hc hz (hn ▸ ⟨by linarith [ht.2], by linarith⟩)
          (he.symm.trans h)
        rw [hn] at hz
        rcases hz with h | h <;> linarith [ht.2]

end Collar

end Links5.StringNet

end
