/-
Isotopies of graphs with inserted annulus graphs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertedGraph

/-!
# Isotopies of graphs with inserted annulus graphs

Isotopies of a graph on a surface less discs and of annulus graphs at the boundary circles fit
together, just as the graphs do.

## Main results

* `Links5.StringNet.isIsotopic_insertedGraph`: isotopies of the graphs give one of the graph that is
  made up of them.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Links5.StringNet

open Canon.StringNet

universe s t v u

section Family

variable {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {o : Canon.SurfaceOrientation S} {R : Set S} {B : BoundaryValue S C}
  {G G' : ColouredGraph o R B}

/-- Every graph is isotopic to itself. -/
theorem isIsotopic_refl (G : ColouredGraph o R B) : G.IsIsotopic G :=
  ⟨fun _ => G.vertex, fun _ => G.edge, fun _ => continuousOn_const, fun e =>
    (G.continuousOn_edge e).comp continuousOn_snd fun _ hx => hx.2, ⟨rfl, rfl⟩,
    fun _ _ => ⟨G, rfl⟩, rfl⟩

/-- The graphs of an isotopy, at all times. -/
theorem exists_family_of_isIsotopic (h : G.IsIsotopic G') :
    ∃ (p : ℝ → Fin G.numVertices → S) (γ : ℝ → Fin G.numEdges → ℝ → S),
      (∀ v, ContinuousOn (fun t => p t v) (Icc 0 1)) ∧
      (∀ e, ContinuousOn (fun x : ℝ × ℝ => γ x.1 e x.2) (Icc 0 1 ×ˢ Icc 0 1)) ∧
      ∃ ht : ∀ t, ∃ H : ColouredGraph o R B,
        H.toGraphData = { G.toGraphData with vertex := p t, edge := γ t },
        .ofExists _ (ht 0) = G ∧ .ofExists _ (ht 1) = G' := by
  obtain ⟨p, γ, hp, hγ, ⟨hp0, hγ0⟩, ht, h1⟩ := h
  let τ (t : ℝ) : ℝ := projIcc 0 1 zero_le_one t
  have hτ : ∀ t ∈ Icc (0 : ℝ) 1, τ t = t := fun t ht => congrArg Subtype.val (projIcc_of_mem _ ht)
  refine ⟨fun t => p (τ t), fun t => γ (τ t),
    fun v => (hp v).congr fun t ht => by simp only [hτ t ht],
    fun e => (hγ e).congr fun x hx => by simp only [hτ x.1 hx.1], fun t => ht _ (projIcc _ _ _ t).2,
    ColouredGraph.toGraphData_injective ?_, ColouredGraph.toGraphData_injective ?_⟩
  · change ({ G.toGraphData with vertex := p (τ 0), edge := γ (τ 0) } : GraphData _) = _
    rw [hτ 0 (by simp), hp0, hγ0]
  · change ({ G.toGraphData with vertex := p (τ 1), edge := γ (τ 1) } : GraphData _) = _
    rw [hτ 1 (by simp)]
    exact h1.symm

end Family

variable {T : Type t} [TopologicalSpace T] [T2Space T] {o : Canon.SurfaceOrientation T} {A : Type}
  [Fintype A] {d : DiscFamily o A} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] {V W : A → BoundaryValue Circle C}
  {G G' : ColouredGraph o d.holed (d.circlesValue V)} [Canon.PivotalCategory C]
  {F F' : ∀ a, ColouredGraph Canon.SurfaceOrientation.plane annulus
    (annulusValue (V a) (W a))}

/-- **Isotopies of a graph and of annulus graphs** give one of the graph with these inserted. -/
theorem isIsotopic_insertedGraph (hG : G.IsIsotopic G') (hF : ∀ a, (F a).IsIsotopic (F' a)) :
    (insertedGraph G F).IsIsotopic (insertedGraph G' F') := by
  obtain ⟨p, γ, hp, hγ, ht, h0, rfl⟩ := exists_family_of_isIsotopic hG
  choose q δ hq hδ hs hF0 hF1 using fun a => exists_family_of_isIsotopic (hF a)
  obtain rfl : (fun a => .ofExists _ (hs a 1)) = F' := funext hF1
  let H (t : ℝ) : ColouredGraph o d.holed (d.circlesValue V) := .ofExists _ (ht t)
  let K (t : ℝ) (a : A) : ColouredGraph Canon.SurfaceOrientation.plane annulus
    (annulusValue (V a) (W a)) := .ofExists _ (hs a t)
  have hc : ∀ t, (insertedGraph (H t) (K t)).vertexColour = (insertedGraph G F).vertexColour :=
    fun t => funext fun v => by
      obtain ⟨(v | ⟨a, v⟩) | x, rfl⟩ := (insertedPlace d.collar (d.circlesEnd V)
        (d.circlesValue_colour V) (d.circlesEnd W) G F).surjective v
      · obtain ⟨_, h₁⟩ := insertion_vertexColour_inner (G := H t) (F := K t) v
        obtain ⟨_, h₂⟩ := insertion_vertexColour_inner (G := G) (F := F) v
        exact h₁.symm.trans h₂
      · obtain ⟨_, h₁⟩ := insertion_vertexColour_outer (G := H t) (F := K t) a v
        obtain ⟨_, h₂⟩ := insertion_vertexColour_outer (G := G) (F := F) a v
        exact h₁.symm.trans h₂
      · obtain ⟨_, h₁⟩ := insertion_vertexColour_junction (hpos := d.circlesValue_colour V)
          (c := d.collar) (pos' := d.circlesEnd W) (G := H t) (F := K t) x
        obtain ⟨_, h₂⟩ := insertion_vertexColour_junction (hpos := d.circlesValue_colour V)
          (c := d.collar) (pos' := d.circlesEnd W) (G := G) (F := F) x
        exact h₁.symm.trans h₂
  have key : ∀ t, (insertedGraph (H t) (K t)).toGraphData = { (insertedGraph G F).toGraphData with
      vertex := (insertedGraph (H t) (K t)).vertex
      edge := (insertedGraph (H t) (K t)).edge } := fun t =>
    congrArg (fun φ => { (insertedGraph (H t) (K t)).toGraphData with vertexColour := φ }) (hc t)
  have h0' : ∀ X Y, X = G → Y = F → HEq (insertedGraph (W := W) X Y).vertex
      (insertedGraph G F).vertex ∧ HEq (insertedGraph X Y).edge (insertedGraph G F).edge := by
    rintro _ _ rfl rfl
    exact ⟨HEq.rfl, HEq.rfl⟩
  have h0 := h0' (H 0) (K 0) h0 (funext hF0)
  refine ⟨fun t => (insertedGraph (H t) (K t)).vertex, fun t => (insertedGraph (H t) (K t)).edge,
    fun v => ?_, fun e => ?_, ⟨eq_of_heq h0.1, eq_of_heq h0.2⟩, fun t _ => ⟨_, key t⟩, key 1⟩
  · obtain ⟨(v | ⟨a, v⟩) | x, rfl⟩ := (insertedPlace d.collar (d.circlesEnd V)
      (d.circlesValue_colour V) (d.circlesEnd W) G F).surjective v
    · exact (continuousOn_collarShrink.comp (hp v) fun t _ => holed_subset_offDiscs
        (vertex_mem (H t) v).1).congr fun t _ =>
          insertion_vertex_inner (hpos := d.circlesValue_colour V) (G := H t) (F := K t) v
    · exact (continuousOn_outer a (hq a v) fun t _ =>
        ⟨((K t a).vertex_mem_annulus v).1.le, ((K t a).vertex_mem_annulus v).2.le⟩).congr fun t _ =>
          insertion_vertex_outer (hpos := d.circlesValue_colour V) (G := H t) (F := K t) ⟨a, v⟩
    · exact continuousOn_const.congr fun t _ =>
        insertion_vertex_junction (hpos := d.circlesValue_colour V) (G := H t) (F := K t) x
  · obtain ⟨e | ⟨a, e⟩, rfl⟩ := (insertedArc d.collar (d.circlesEnd V)
      (d.circlesValue_colour V) (d.circlesEnd W) G F).surjective e
    · rcases exists_target G e with ⟨v, hv⟩ | ⟨x, rfl⟩
      · exact (continuousOn_collarShrink.comp (hγ e) fun x hx =>
          edge_mem_offDiscs (G := H x.1) e hx.2).congr fun x _ => congrFun (insertion_edge_of_ne
            (hpos := d.circlesValue_colour V) (G := H x.1) (F := K x.1) fun y hy =>
              Sum.inl_ne_inr (hv.symm.trans hy)) x.2
      · exact (continuousOn_innerLeg x.1 ((V x.1).point x.2)
          (γ := fun t => γ t (G.leg ((d.circlesEnd V).symm (.inr x)))) (hγ _)
          (fun t _ s hs => edge_mem_offDiscs (G := H t) _ hs) fun t _ => ((H t).edge_one _).trans
            ((congrArg (Sum.elim (H t).vertex (d.circlesValue V).point) (G.target_leg _)).trans
              (circlesValue_point x))).congr fun y _ => congrFun (insertion_edge_leg
                (hpos := d.circlesValue_colour V) (G := H y.1) (F := K y.1) x) y.2
    · by_cases h : ∃ i, (F a).target e = .inr ((annulusEnd (V a) (W a)).symm (.inl i))
      · obtain ⟨i, hi⟩ := h
        obtain rfl : e = (F a).leg ((annulusEnd (V a) (W a)).symm (.inl i)) :=
          ((F a).existsUnique_leg _).unique hi ((F a).target_leg _)
        exact (continuousOn_outerLeg a ((V a).point i)
          (γ := fun t => δ a t ((F a).leg ((annulusEnd (V a) (W a)).symm (.inl i)))) (hδ a _)
          (fun t _ s hs => (K t a).edge_mem_closedAnnulus _ hs) fun t _ =>
            ((K t a).edge_one _).trans ((congrArg (Sum.elim (K t a).vertex
              (annulusValue (V a) (W a)).point) ((F a).target_leg _)).trans
                (annulusValue_point (V a) (W a) (.inl i)))).congr fun y _ =>
                  congrFun (insertion_edge_outerLeg (hpos := d.circlesValue_colour V) (G := H y.1)
                    (F := K y.1) a i) y.2
      · exact (continuousOn_outer a (hδ a e) fun x hx =>
          (K x.1 a).edge_mem_closedAnnulus e hx.2).congr fun x _ => congrFun
            (insertion_edge_outer_of_ne (hpos := d.circlesValue_colour V) (G := H x.1)
              (F := K x.1) (not_exists.1 h)) x.2

end Links5.StringNet

end
