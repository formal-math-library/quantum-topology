/-
The class of a graph with inserted annulus graphs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertedIsotopy
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertedNear

/-!
# The class of a graph with inserted annulus graphs

The class of a graph with inserted annulus graphs depends only on the classes of the graph and of
the annulus graphs.

## Main results

* `Links5.StringNet.exists_insertedMap`: it is linear in the graph.
* `Links5.StringNet.toSpace_insertedGraph_congr`: it depends only on the classes.
-/

open CategoryTheory MonoidalCategory Set Metric Topology

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNets (mapData)
open Canon.StringNet
open Published5.StringNet (AgreeNear)

universe w s t v u

section Agree

variable {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- A graph agrees with itself near every point. -/
theorem agreeNear_refl (D : BordismPresentation.StringNet.GraphData C S) (x : S) :
    AgreeNear x D D :=
  ⟨univ, Filter.univ_mem, agreeOutside_congr D rfl (fun _ => eqOn_refl _ _) _⟩

variable [T1Space S] [Preadditive C] {o : Canon.SurfaceOrientation S} {R : Set S}
  {B : BoundaryValue S C} {G G' : ColouredGraph o R B}

/-- Topological graphs that agree outside a closed set agree near the points outside it. -/
theorem agreeNear_close_of_agreeOutside {K : Set S} (hK : IsClosed K)
    (h : G.AgreeOutside G'.toGraphData K) {x : S} (hx : x ∉ K) (hxB : x ∉ range B.point) :
    AgreeNear x (closeData G.toGraphData) (closeData G'.toGraphData) := by
  have key : ∀ {G G' : ColouredGraph o R B}, G.OccursOutside G'.toGraphData K →
      (closeData G.toGraphData).OccursOutside (closeData G'.toGraphData) (K ∪ range B.point) := by
    refine fun {G G'} h => occursOutside_of_topData ⟨fun e a ha b hb hab hK' =>
      h.1 e a ha b hb hab fun t ht hm => hK' t ht (.inl hm), fun v hv => ?_⟩
    induction v using Fin.addCases with
    | right b => exact (hv (.inr ⟨b, (Fin.append_right _ _ b).symm⟩)).elim
    | left v =>
      have hv0 : (closeData G.toGraphData).vertex (Fin.castAdd _ v) = G.vertex v :=
        Fin.append_left _ _ v
      obtain ⟨v', hv', he, hc, hg⟩ := h.2 v fun hm => hv (.inl (mem_of_eq_of_mem hv0 hm))
      obtain ⟨he', hc'⟩ := exists_eqToHom_trans (exists_eqToHom_trans (exists_eqToHom_symm
        (closeData_vertexColour_left G.toGraphData v)) ⟨he, hc⟩)
          (closeData_vertexColour_left G'.toGraphData v')
      refine ⟨Fin.castAdd _ v', (Fin.append_left _ _ v').trans (hv'.trans hv0.symm), he', hc',
        fun i a ha => ?_⟩
      obtain ⟨a', ha', h⟩ := hg i a
        ((congrArg (·[i]?) (closeData_halfEdges_left G.toGraphData v)).symm.trans ha)
      exact ⟨a', (congrArg (·[i]?) (closeData_halfEdges_left G'.toGraphData v')).trans ha', h⟩
  exact .of_agreeOutside (hK.union (finite_range _).isClosed) ⟨key h.1, key h.2⟩
    fun h => h.elim hx hxB

end Agree

section Image

variable {S : Type s} [TopologicalSpace S] {T : Type t} [TopologicalSpace T] [T2Space T]
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {o : Canon.SurfaceOrientation S} {R : Set S} {B : BoundaryValue S C} {G G' : ColouredGraph o R B}

/-- Topological graphs that agree near the points over a point have images that agree near it. -/
theorem agreeNear_mapData {φ : S → T}
    (hφ : ContinuousOn φ ((closeData G.toGraphData).support ∪ (closeData G'.toGraphData).support))
    (hi : InjOn φ ((closeData G.toGraphData).support ∪ (closeData G'.toGraphData).support)) {x : T}
    (h : ∀ y ∈ (closeData G.toGraphData).support ∪ (closeData G'.toGraphData).support, φ y = x →
      AgreeNear y (closeData G.toGraphData) (closeData G'.toGraphData)) :
    AgreeNear x (mapData φ (closeData G.toGraphData)) (mapData φ (closeData G'.toGraphData)) := by
  have hK : ∀ G : ColouredGraph o R B, IsCompact (closeData G.toGraphData).support := fun G =>
    (finite_range _).isCompact.union (isCompact_iUnion fun e =>
      isCompact_Icc.image_of_continuousOn (G.continuousOn_edge e))
  by_cases hx : x ∈ φ '' ((closeData G.toGraphData).support ∪ (closeData G'.toGraphData).support)
  · obtain ⟨y, hy, rfl⟩ := hx
    exact agreeNear_image ((hK G).union (hK G')) hφ hi subset_union_left subset_union_right hy
      (h y hy rfl)
  · refine .of_agreeOutside (((hK G).union (hK G')).image_of_continuousOn hφ).isClosed
      (FurtherTheorems.AnnularNets.agreeOutside_of_support_subset ?_ ?_) hx <;>
      rw [BordismPresentation.StringNets.support_mapData]
    exacts [image_mono subset_union_left, image_mono subset_union_right]

end Image

variable {T : Type t} [TopologicalSpace T] [T2Space T] {o : Canon.SurfaceOrientation T} {A : Type}
  [Fintype A] {d : DiscFamily o A} {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [RightRigidCategory C] {V W : A → BoundaryValue Circle C}
  {G G' : ColouredGraph o d.holed (d.circlesValue V)}

omit [T2Space T] in
/-- A graph with its ends is off the discs. -/
theorem support_subset_offDiscs : (closeData G.toGraphData).support ⊆ offDiscs d := by
  refine (support_closeData G).trans (union_subset holed_subset_offDiscs ?_)
  rintro _ ⟨b, rfl⟩
  obtain ⟨x | x, rfl⟩ := (d.circlesEnd V).symm.surjective b
  · exact x.elim
  · rw [circlesValue_point]
    exact collar_mem_offDiscs x.1 (annulusPoint_mem _ (by simp))

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.toOther

variable {F F' : ∀ a, ColouredGraph Canon.SurfaceOrientation.plane annulus
  (annulusValue (V a) (W a))}

/-- **Near a point** a graph with inserted annulus graphs depends only on one of these graphs near
one point. -/
theorem agreeNear_insertedGraph {x : T} (hxW : x ∉ range (d.circlesValue W).point)
    (hx : ∀ a i, ∀ r ∈ ({1 / 2, 1 / 4} : Set ℝ), d.collar a (annulusPoint ((V a).point i) r) ≠ x)
    (hG : ∀ y ∈ d.holed, collarShrink d.collar y = x →
      AgreeNear y (closeData G.toGraphData) (closeData G'.toGraphData))
    (hF : ∀ a, ∀ z ∈ annulus, d.collar a (radialMap outerRadius z) = x →
      AgreeNear z (closeData (F a).toGraphData) (closeData (F' a).toGraphData)) :
    AgreeNear x (closeData (insertedGraph G F).toGraphData)
      (closeData (insertedGraph G' F').toGraphData) := by
  by_cases hs : x ∈ (closeData (insertedGraph G F).toGraphData).support ∪
      (closeData (insertedGraph G' F').toGraphData).support
  swap
  · exact agreeNear_close_of_notMem (fun h => hs (.inl h)) fun h => hs (.inr h)
  have hxU : x ∈ d.holed := by
    rcases hs with h | h
    exacts [(support_closeData _ h).resolve_right hxW, (support_closeData _ h).resolve_right hxW]
  have hV : ∀ b, collarRadius d.collar (collarShrink d.collar ((d.circlesValue V).point b)) =
      3 / 2 := fun b => by
    obtain ⟨x | x, rfl⟩ := (d.circlesEnd V).symm.surjective b
    · exact x.elim
    · rw [collarRadius_collarShrink (injOn_collar d), circlesValue_point,
        collarRadius_annulusPoint _ _ (by simp), sub_zero, (innerRadius_mem (r := 1)).2.2.2]
  rcases lt_or_ge (collarRadius d.collar x) (3 / 2) with h | h
  · have hsub := union_subset (support_subset_offDiscs (G := G)) (support_subset_offDiscs (G := G'))
    refine (insertedGraph_near_inner h).symm.trans (.trans (agreeNear_mapData
      (continuousOn_collarShrink.mono hsub) (injOn_collarShrink.mono hsub) fun y hy hyx =>
        hG y ?_ hyx) (insertedGraph_near_inner h))
    refine (hy.elim (fun h => support_closeData _ h) fun h =>
      support_closeData _ h).resolve_right ?_
    rintro ⟨b, rfl⟩
    exact h.ne (hyx ▸ hV b)
  obtain ⟨a, z, hz, rfl, hzr⟩ := exists_of_collarRadius_ne (c := d.collar) (x := x) (by linarith)
  have hz2 : ‖z‖ < 2 := hzr ▸ collarRadius_lt_two hxU
  rw [← hzr] at h
  by_cases hm : ‖z‖ = 3 / 2 ∨ ‖z‖ = 7 / 4
  · obtain ⟨i, hi⟩ : ∃ i, annulusPoint ((V a).point i) (2 - ‖z‖) = z :=
      hs.elim (exists_of_mem_insertedGraph hm) (exists_of_mem_insertedGraph hm)
    refine (hx a i (2 - ‖z‖) ?_ (congrArg _ hi)).elim
    rcases hm with h | h <;> rw [h] <;> norm_num
  rw [not_or] at hm
  rcases lt_or_gt_of_ne hm.2 with h' | h'
  · obtain ⟨P, hP⟩ := exists_isListed (V a)
    have hz := And.intro (h.lt_of_ne' hm.1) h'
    exact (insertedGraph_near_node a hz hP).symm.trans (insertedGraph_near_node a hz hP)
  · have hsupp : ∀ {F : ∀ a, ColouredGraph Canon.SurfaceOrientation.plane annulus
        (annulusValue (V a) (W a))} {y}, y ∈ (closeData (F a).toGraphData).support →
          y ∈ annulus ∨ ‖y‖ = 1 ∨ ‖y‖ = 2 := fun {F y} hy =>
      (support_closeData (F a) hy).imp_right fun ⟨b, hb⟩ =>
        hb ▸ (norm_annulusValue_point b).imp And.left And.left
    have hsub : ∀ {y}, y ∈ annulus ∨ ‖y‖ = 1 ∨ ‖y‖ = 2 → y ∈ closedAnnulus := by
      rintro y (hy | hy | hy)
      exacts [⟨hy.1.le, hy.2.le⟩, ⟨hy.ge, hy.trans_le one_le_two⟩, ⟨one_le_two.trans_eq hy.symm,
        hy.le⟩]
    have hU := union_subset (s := (closeData (F a).toGraphData).support)
      (t := (closeData (F' a).toGraphData).support) (fun _ => hsupp) fun _ => hsupp
    refine (insertedGraph_near_outer a ⟨h', hz2⟩).symm.trans (.trans (agreeNear_mapData
      (continuousOn_outer a continuousOn_id fun z hz => hsub (hU hz)) (fun z hz w hw h =>
        (eq_of_outer_eq (hsub (hU hz)) (hsub (hU hw)) h).2) fun y hy hyx => hF a y
          ((hU hy).resolve_right fun hy' => ?_) hyx) (insertedGraph_near_outer a ⟨h', hz2⟩))
    have := congrArg (fun x : A × ℂ => ‖x.2‖) (injOn_collar d (mk_mem_prod (mem_univ a)
      (mapsTo_outerRadius (hsub (hU hy)))) (mk_mem_prod (mem_univ a) hz) hyx)
    simp only [norm_radialMap isRadiusChange_outerRadius] at this
    rcases hy' with h | h <;> rw [h] at this
    · exact h'.ne ((outerRadius_mem (r := 1)).2.2.1.symm.trans this)
    · exact hz2.ne (this.symm.trans (outerRadius_mem (r := 1)).2.2.2)

omit [Preadditive C] in
/-- The radii of the vertices of a graph with inserted annulus graphs. -/
theorem collarRadius_insertedGraph_vertex (v : Fin (insertedGraph G F).numVertices) :
    collarRadius d.collar ((insertedGraph G F).vertex v) < 3 / 2 ∨
      collarRadius d.collar ((insertedGraph G F).vertex v) = 2 - 3 / 8 ∨
        7 / 4 < collarRadius d.collar ((insertedGraph G F).vertex v) := by
  have hpos := d.circlesValue_colour V
  obtain ⟨(v | ⟨b, v⟩) | x, rfl⟩ := (insertedPlace d.collar (d.circlesEnd V) hpos
    (d.circlesEnd W) G F).surjective v
  · exact .inl ((congrArg (collarRadius d.collar) (insertion_vertex_inner
      (hpos := hpos) v)).trans_lt (collarRadius_collarShrink_lt (vertex_mem G v).1))
  · exact .inr (.inr ((collarRadius_outer b ((F b).vertex_mem_annulus v)).1.trans_eq
      (congrArg (collarRadius d.collar) (insertion_vertex_outer (hpos := hpos) ⟨b, v⟩)).symm))
  · exact .inr (.inl ((congrArg (collarRadius d.collar) (insertion_vertex_junction
      (hpos := hpos) x)).trans (collarRadius_annulusPoint _ _ (by norm_num))))

/-- Graphs with inserted annulus graphs agree where these graphs do. -/
theorem agreeOutside_insertedGraph {K : Set T}
    (hG : ∀ y ∈ d.holed, collarShrink d.collar y ∉ K →
      AgreeNear y (closeData G.toGraphData) (closeData G'.toGraphData))
    (hF : ∀ a, ∀ z ∈ annulus, d.collar a (radialMap outerRadius z) ∉ K →
      AgreeNear z (closeData (F a).toGraphData) (closeData (F' a).toGraphData)) :
    (insertedGraph G F).AgreeOutside (insertedGraph G' F').toGraphData K := by
  have hv : ∀ {G : ColouredGraph o d.holed (d.circlesValue V)} {F : ∀ a, ColouredGraph
      Canon.SurfaceOrientation.plane annulus (annulusValue (V a) (W a))}, ∀ x ∈
        ⋃ y : Σ a, Fin (V a).size, (fun r => d.collar y.1 (annulusPoint ((V y.1).point y.2) r)) ''
          ({1 / 2, 1 / 4} : Set ℝ), x ∉ range (insertedGraph G F).vertex := by
    rintro G F x hx ⟨v, rfl⟩
    obtain ⟨y, r, hr, h⟩ := mem_iUnion.1 hx
    have hv := collarRadius_insertedGraph_vertex v
    rw [← h, collarRadius_annulusPoint (d := d) y.1 ((V y.1).point y.2)
      (by rcases hr with rfl | rfl <;> norm_num)] at hv
    rcases hr with rfl | rfl <;> norm_num at hv
  exact agreeOutside_graph_of_near (finite_iUnion fun _ => (toFinite _).image _) hv hv
    fun x hK hx hxW => agreeNear_insertedGraph hxW
      (fun a i r hr h => hx (mem_iUnion.2 ⟨⟨a, i⟩, r, hr, h⟩)) (fun y hy h => hG y hy (h ▸ hK))
        fun a z hz h => hF a z hz (h ▸ hK)

variable {k : Type w} [Field k] [Linear k C]

/-- Null combinations of the graph. -/
theorem sum_insertedGraph_inner {n : ℕ} {x : Fin n → k}
    {G : Fin n → ColouredGraph o d.holed (d.circlesValue V)} {L : List (C × Bool)}
    {g : Fin n → ℂ → T} {N : Fin n → SlicedNet C L}
    (hN : ∀ i, IsEmbeddedSquare o (d.holed \ range (d.circlesValue V).point) (g i) ∧
      (G i).Presents (g i) (N i))
    (ha : ∀ i j, EqOn (g i) (g j) (unitSquare \ openUnitSquare) ∧
      g i '' unitSquare = g j '' unitSquare ∧
        (G i).AgreeOutside (G j).toGraphData (g i '' unitSquare))
    (h0 : ∑ i, x i • (N i).value = 0) :
    ∑ i, x i • toSpace k o d.holed (d.circlesValue W) (insertedGraph (G i) F) = 0 := by
  obtain ⟨H, hH, hHs⟩ := exists_isMoveFamily_collarShrink d
  refine sum_toSpace_eq_zero (g := fun i => H 1 ∘ g i)
    (fun i => insertion_presents_inner (hH.isMove 1) hHs (hN i).1 (hN i).2)
    (fun i j => ⟨(ha i j).1.comp_left, by rw [image_comp, image_comp, (ha i j).2.1],
      agreeOutside_insertedGraph (fun y hy hyK => agreeNear_close_of_agreeOutside
        (isCompact_unitSquare.image_of_continuousOn (hN i).1.continuousOn).isClosed (ha i j).2.2
          (fun hm => hyK ?_) fun ⟨b, hb⟩ => point_notMem_holed b (hb ▸ hy)) fun a z _ _ =>
            agreeNear_refl _ z⟩) h0
  obtain ⟨z, hz, rfl⟩ := hm
  exact ⟨z, hz, hHs _ (holed_subset_offDiscs hy)⟩

/-- Null combinations of one of the annulus graphs. -/
theorem sum_insertedGraph_outer (a : A) {n : ℕ} {x : Fin n → k} {F : Fin n → ∀ a, ColouredGraph
      Canon.SurfaceOrientation.plane annulus (annulusValue (V a) (W a))}
    (hF : ∀ i j, ∀ b ≠ a, F i b = F j b) {L : List (C × Bool)} {g : Fin n → ℂ → ℂ}
    {N : Fin n → SlicedNet C L} (hN : ∀ i, IsEmbeddedSquare Canon.SurfaceOrientation.plane
      (annulus \ range (annulusValue (V a) (W a)).point) (g i) ∧ (F i a).Presents (g i) (N i))
    (ha : ∀ i j, EqOn (g i) (g j) (unitSquare \ openUnitSquare) ∧
      g i '' unitSquare = g j '' unitSquare ∧
        (F i a).AgreeOutside (F j a).toGraphData (g i '' unitSquare))
    (h0 : ∑ i, x i • (N i).value = 0) :
    ∑ i, x i • toSpace k o d.holed (d.circlesValue W) (insertedGraph G (F i)) = 0 := by
  refine sum_toSpace_eq_zero (g := fun i => (d.collar a ∘ radialMap outerRadius) ∘ g i)
    (fun i => insertion_presents_outer a (hN i).1 (hN i).2)
    (fun i j => ⟨(ha i j).1.comp_left, by rw [image_comp _ (g i), image_comp _ (g j), (ha i j).2.1],
      agreeOutside_insertedGraph (fun y _ _ => agreeNear_refl _ y) fun b z hz hzK => ?_⟩) h0
  rcases eq_or_ne b a with rfl | hb
  · refine agreeNear_close_of_agreeOutside (isCompact_unitSquare.image_of_continuousOn
      (hN i).1.continuousOn).isClosed (ha i j).2.2 (fun hm => hzK ?_) ?_
    · rw [image_comp]
      exact mem_image_of_mem _ hm
    · rintro ⟨c, rfl⟩
      rcases norm_annulusValue_point c with ⟨h, -⟩ | ⟨h, -⟩
      exacts [hz.1.ne' h, hz.2.ne h]
  · rw [hF i j b hb]
    exact agreeNear_refl _ z

omit [T2Space T] [Fintype A] [PivotalCategoryB C] [TopologicalSpace T] in
/-- A function of graphs that respects isotopies and null combinations is linear on the classes. -/
theorem exists_classMap [Canon.PivotalCategory C] {S : Type s} [TopologicalSpace S]
    {o : Canon.SurfaceOrientation S} {R : Set S} {B : BoundaryValue S C} {M : Type*}
    [AddCommGroup M] [Module k M] (f : ColouredGraph o R B → M)
    (hi : ∀ G G', G.IsIsotopic G' → f G = f G')
    (hn : ∀ c, IsNullCombination k o R B c → Finsupp.linearCombination k f c = 0) :
    ∃ L : Space k o R B →ₗ[k] M, ∀ G, L (toSpace k o R B G) = f G := by
  refine ⟨(relationSubspace k o R B).liftQ (Finsupp.linearCombination k f) (Submodule.span_le.2 ?_),
    fun G => ?_⟩
  · rintro c (hc | ⟨G, G', h, rfl⟩)
    exacts [hn c hc, by simp [hi G G' h]]
  · exact (Submodule.liftQ_apply _ _ _).trans (by simp)

variable (k W) in
/-- **The class of a graph with inserted annulus graphs** is linear in the graph. -/
theorem exists_insertedMap (F : ∀ a, ColouredGraph Canon.SurfaceOrientation.plane annulus
      (annulusValue (V a) (W a))) :
    ∃ L : Space k o d.holed (d.circlesValue V) →ₗ[k] Space k o d.holed (d.circlesValue W),
      ∀ G, L (toSpace k _ _ _ G) = toSpace k _ _ _ (insertedGraph G F) :=
  exists_classMap _ (fun G G' h => (isIsotopic_insertedGraph h fun a =>
      isIsotopic_refl (F a)).toSpace_eq k)
    fun c hc => by
      obtain ⟨n, x, G, L, g, N, hN, ha, h0, rfl⟩ := hc
      simpa using sum_insertedGraph_inner hN ha h0

variable (k G) in
/-- **The class of a graph with inserted annulus graphs** depends only on the classes of these. -/
theorem toSpace_insertedGraph_congr (h : ∀ a, toSpace k _ _ _ (F a) = toSpace k _ _ _ (F' a)) :
    toSpace k o d.holed (d.circlesValue W) (insertedGraph G F) =
      toSpace k o d.holed (d.circlesValue W) (insertedGraph G F') := by
  classical
  have key : ∀ s : Finset A, toSpace k o d.holed (d.circlesValue W) (insertedGraph G F) =
      toSpace k o d.holed (d.circlesValue W) (insertedGraph G (s.piecewise F' F)) := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert a s ha ih =>
      have hu : ∀ X X' b, b ≠ a → Function.update (s.piecewise F' F) a X b =
          Function.update (s.piecewise F' F) a X' b := fun X X' b hb => by
        rw [Function.update_of_ne hb, Function.update_of_ne hb]
      obtain ⟨L, hL⟩ := exists_classMap (k := k) (fun X => toSpace k o d.holed (d.circlesValue W)
        (insertedGraph G (Function.update (s.piecewise F' F) a X))) (fun X X' hX =>
          (isIsotopic_insertedGraph (isIsotopic_refl G) fun b => by
            rcases eq_or_ne b a with rfl | hb
            · simpa using hX
            · exact hu X X' b hb ▸ isIsotopic_refl _).toSpace_eq k) (by
          rintro c ⟨n, x, X, L, g, N, hN, hX, h0, rfl⟩
          simpa using sum_insertedGraph_outer (G := G) (W := W) a
            (F := fun i => Function.update (s.piecewise F' F) a (X i))
            (fun i j => hu (X i) (X j)) (by simpa using hN) (by simpa using hX) h0)
      rw [ih, Finset.piecewise_insert, ← hL, ← h, hL, ← Finset.piecewise_eq_of_notMem s F' F ha,
        Function.update_eq_self]
  rw [key Finset.univ, Finset.piecewise_univ]

end Links5.StringNet

end
