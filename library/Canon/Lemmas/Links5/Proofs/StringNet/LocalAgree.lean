/-
Agreement of topological graphs with legs is local.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.NullWithLegs
import Canon.Lemmas.Published5.StringNet.Near

/-!
# Agreement of topological graphs is local

Two topological graphs whose legs end at the same points agree when they agree near every point.
Finitely many points that are no vertices do not matter.

## Main results

* `Links5.StringNet.agreeOutside_close_of_near`: graphs that agree near the points agree.
-/

open CategoryTheory MonoidalCategory Set Topology

noncomputable section

namespace Links5.StringNet

open Canon.StringNet (BoundaryValue ColouredGraph)
open Published5.StringNet (AgreeNear)

universe s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} {B : BoundaryValue S C}

/-- The vertices of a graph with legs and the ends of the legs. -/
theorem range_vertex_closeData (G : Canon.StringNet.GraphData B) :
    range (closeData G).vertex = range G.vertex ∪ range B.point := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    induction v using Fin.addCases with
    | left v => exact .inl ⟨v, (Fin.append_left _ _ v).symm⟩
    | right b => exact .inr ⟨b, (Fin.append_right _ _ b).symm⟩
  · rintro (⟨v, rfl⟩ | ⟨b, rfl⟩)
    exacts [⟨_, Fin.append_left _ _ v⟩, ⟨_, Fin.append_right _ _ b⟩]

variable [TopologicalSpace S] {o o' : Canon.SurfaceOrientation S} {R R' F : Set S}
  (G : ColouredGraph o R B) (G' : ColouredGraph o' R' B)

omit [Preadditive C] in
/-- The vertices of a graph are no ends of legs. -/
theorem vertex_notMem_range_point (v : Fin G.numVertices) : G.vertex v ∉ range B.point := fun hm =>
  let ⟨_, hg, ⟨_, hz, hzv⟩, _⟩ := G.star v
  (hg.mapsTo hz).2 (hzv ▸ hm)

/-- Inner points of an edge are no vertices of a graph that agrees with the first near them. -/
theorem edge_notMem_of_near {e : Fin G.numEdges} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : AgreeNear (G.edge e t) (closeData G.toGraphData) (closeData G'.toGraphData)) :
    G.edge e t ∉ range G'.vertex ∪ range B.point := fun hm =>
  (G.edge_mem e t ht).2 (range_vertex_closeData G.toGraphData ▸
    h.symm.mem_range (range_vertex_closeData G'.toGraphData ▸ hm))

/-- An interval of an edge is traced in a graph that agrees with the first near its points. -/
theorem isTraced_of_near {e : Fin G.numEdges} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (h : ∀ t ∈ Icc a b,
      AgreeNear (G.edge e t) (closeData G.toGraphData) (closeData G'.toGraphData)) :
    IsTraced G.toGraphData G'.toGraphData e a b := by
  have hcont : Continuous ((Icc a b).domRestrict (G.edge e)) :=
    continuousOn_iff_continuous_domRestrict.1
      ((G.continuousOn_edge e).mono (Icc_subset_Icc ha hb))
  choose N hN hNa using fun t : Icc a b => h t t.2
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_Icc hab.le
    (c := fun i => (Icc a b).domRestrict (G.edge e) ⁻¹' interior (N i))
    (fun i => isOpen_interior.preimage hcont)
    fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hN x)⟩
  have key : ∀ n, (t n : ℝ) = a ∨ IsTraced G.toGraphData G'.toGraphData e a (t n) := by
    intro n
    induction n with
    | zero => exact .inl ht0
    | succ n ih =>
      rcases (htm n.le_succ).eq_or_lt with heq | hlt
      · rwa [← heq]
      have hlt' : (t n : ℝ) < t (n + 1) := hlt
      obtain ⟨i, hi⟩ := hcov n
      have hstep : IsTraced G.toGraphData G'.toGraphData e (t n) (t (n + 1)) :=
        (hNa i).1.1 e _ ⟨ha.trans (t n).2.1, (t n).2.2.trans hb⟩ _
          ⟨ha.trans (t (n + 1)).2.1, (t (n + 1)).2.2.trans hb⟩ hlt' fun s hs =>
            not_not_intro (interior_subset (hi (show (⟨s, (t n).2.1.trans hs.1,
              hs.2.trans (t (n + 1)).2.2⟩ : Icc a b) ∈ Icc (t n) (t (n + 1)) from ⟨hs.1, hs.2⟩)))
      right
      rcases ih with ih | ih
      · rwa [ih] at hstep
      rcases (t n).2.1.eq_or_lt with h0 | h0
      · rwa [← h0] at hstep
      exact ih.append G' h0 hlt' (edge_notMem_of_near G G'
        ⟨ha.trans_lt h0, hlt'.trans_le ((t (n + 1)).2.2.trans hb)⟩ (h _ (t n).2)) hstep
  rcases key m with h0 | h0
  · rw [hm m le_rfl] at h0
    exact absurd h0 hab.ne'
  · rwa [hm m le_rfl] at h0

/-- At the end of a leg there is a vertex with one half-edge. -/
theorem halfEdges_closeData_natAdd {b : Fin B.size} {e : Fin G.numEdges}
    (he : G.target e = .inr b) :
    (closeData G.toGraphData).halfEdges (Fin.natAdd _ b) = [(e, false)] := by
  rw [closeData_halfEdges_right, List.filter_congr (q := fun x => x = e) fun x _ =>
    decide_eq_decide.2 ⟨fun hx => (G.existsUnique_leg b).unique hx he, fun h => h ▸ he⟩,
    List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange e)]
  rfl

/-- An interval of an edge is traced in a graph that agrees with the first near its inner points.
Finitely many points that are no vertices do not matter. -/
theorem isTraced_of_finite [T2Space S] (hF : F.Finite) (hv' : ∀ x ∈ F, x ∉ range G'.vertex)
    {e : Fin G.numEdges} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (h : ∀ t ∈ Ioo a b, G.edge e t ∉ F →
      AgreeNear (G.edge e t) (closeData G.toGraphData) (closeData G'.toGraphData)) :
    IsTraced G.toGraphData G'.toGraphData e a b := by
  set T : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ G.edge e t ∈ F} with hTdef
  have hT : T.Finite := Set.Finite.of_finite_image
    (hF.subset (image_subset_iff.2 fun t ht => ht.2)) ((G.edge_injOn e).mono fun t ht => ht.1)
  suffices key : ∀ n : ℕ, ∀ s u, a ≤ s → s < u → u ≤ b → (T ∩ Ioo s u).ncard = n →
      IsTraced G.toGraphData G'.toGraphData e s u from key _ a b le_rfl hab le_rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s u has hsu hub hn
    by_cases hne : (T ∩ Ioo s u).Nonempty
    · obtain ⟨m, hmT, hm⟩ := hne
      have hlt : ∀ {x y}, Ioo x y ⊆ Ioo s u → m ∉ Ioo x y → (T ∩ Ioo x y).ncard < n :=
        fun hxy hmx => hn ▸ ncard_lt_ncard ⟨inter_subset_inter_right _ hxy,
          fun h => hmx (h ⟨hmT, hm⟩).2⟩ (hT.inter_of_left _)
      exact (ih _ (hlt (Ioo_subset_Ioo_right hm.2.le) fun h => lt_irrefl _ h.2) s m has hm.1
        (hm.2.le.trans hub) rfl).append G' hm.1 hm.2
        (fun h => h.elim (hv' _ hmT.2) fun h => (G.edge_mem e m hmT.1).2 (.inr h))
        (ih _ (hlt (Ioo_subset_Ioo_left hm.1.le) fun h => lt_irrefl _ h.1) m u
          (has.trans hm.1.le) hm.2 hub rfl)
    · have hout : ∀ t ∈ Ioo s u, t ∈ Ioo (0 : ℝ) 1 ∧
          AgreeNear (G.edge e t) (closeData G.toGraphData) (closeData G'.toGraphData) := by
        intro t ht
        have hI : t ∈ Ioo (0 : ℝ) 1 :=
          ⟨ha.trans_lt (has.trans_lt ht.1), ht.2.trans_le (hub.trans hb)⟩
        exact ⟨hI, h t ⟨has.trans_lt ht.1, ht.2.trans_le hub⟩ fun hm => hne ⟨t, ⟨hI, hm⟩, ht⟩⟩
      exact isTraced_of_interior G G' (ha.trans has) (hub.trans hb) hsu
        (fun t ht => edge_notMem_of_near G G' (hout t ht).1 (hout t ht).2)
        fun x y hx hxy hy => isTraced_of_near G G' (ha.trans (has.trans hx.le))
          (hy.le.trans (hub.trans hb)) hxy fun t ht =>
            (hout t ⟨hx.trans_le ht.1, ht.2.trans_lt hy⟩).2

variable {G G'}

/-- One direction of the agreement of graphs that agree near the points. -/
theorem occursOutside_close_of_near [T2Space S] (hF : F.Finite)
    (hv : ∀ x ∈ F, x ∉ range G.vertex) (hv' : ∀ x ∈ F, x ∉ range G'.vertex)
    (h : ∀ x ∉ F, x ∉ range B.point →
      AgreeNear x (closeData G.toGraphData) (closeData G'.toGraphData)) :
    (closeData G.toGraphData).OccursOutside (closeData G'.toGraphData) ∅ := by
  have key : ∀ e, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
      IsTraced G.toGraphData G'.toGraphData e a b := fun e a ha b hb hab =>
    isTraced_of_finite G G' hF hv' ha.1 hb.2 hab fun t ht hm => h _ hm fun hB =>
      (G.edge_mem e t ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩).2 (.inr hB)
  refine ⟨fun e a ha b hb hab _ => key e a ha b hb hab, fun v _ => ?_⟩
  induction v using Fin.addCases with
  | left v =>
    have hx : (closeData G.toGraphData).vertex (Fin.castAdd _ v) = G.vertex v :=
      Fin.append_left _ _ v
    obtain ⟨N, hN, hN', -⟩ := h (G.vertex v) (fun hm => hv _ hm (mem_range_self v)) fun hm => by
      obtain ⟨g, hg, ⟨z, hz, hzv⟩, -⟩ := G.star v
      exact (hg.mapsTo hz).2 (hzv ▸ hm)
    exact hN'.2 _ (not_not_intro (hx ▸ mem_of_mem_nhds hN))
  | right b =>
    -- the leg that ends there
    have hl := G.target_leg b
    obtain ⟨e', ψ, hcol, hm, hc, hI, he⟩ := key (G.leg b) 0 ⟨le_rfl, zero_le_one⟩ 1
      ⟨zero_le_one, le_rfl⟩ one_pos
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hend : G'.edge e' (ψ 1) = B.point b := by rw [he 1 h1, G.edge_one, hl, Sum.elim_inr]
    have hψ1 : ψ 1 = 1 := (hI h1).2.eq_of_not_lt fun hlt => (G'.edge_mem e' (ψ 1)
      ⟨(hI ⟨le_rfl, zero_le_one⟩).1.trans_lt (hm ⟨le_rfl, zero_le_one⟩ h1 one_pos), hlt⟩).2
        (.inr ⟨b, hend.symm⟩)
    have hl' : G'.target e' = .inr b := by
      rw [hψ1, G'.edge_one] at hend
      rcases ht : G'.target e' with v | b' <;> rw [ht] at hend
      · exact (vertex_notMem_range_point G' v ⟨b, hend.symm⟩).elim
      · exact congrArg _ (B.point_injective hend)
    have hh := halfEdges_closeData_natAdd G hl
    have hh' := halfEdges_closeData_natAdd G' hl'
    refine ⟨Fin.natAdd _ b, (Fin.append_right _ _ b).trans (Fin.append_right _ _ b).symm, ?_, ?_,
      fun i a hi => ?_⟩
    · change ((closeData G.toGraphData).halfEdges (Fin.natAdd _ b)).map _ =
        ((closeData G'.toGraphData).halfEdges (Fin.natAdd _ b)).map _
      rw [hh, hh']
      exact congrArg (fun X => [(X, false)]) hcol.symm
    · have h0 : ∀ D : Canon.StringNet.GraphData B,
          (closeData D).vertexColour (Fin.natAdd _ b) = 0 := fun D => by
        unfold closeData
        dsimp only
        rw [Fin.addCases_right]
      rw [h0, h0, Limits.zero_comp]
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ a = (G.leg b, false) := by
        have hi : [(G.leg b, false)][i]? = some a := hh ▸ hi
        rcases i with _ | i
        · exact ⟨rfl, by simpa using hi.symm⟩
        · simp at hi
      have hr : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
        ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
      exact ⟨(e', false), congrArg (·[0]?) hh', 1, ⟨one_pos, le_rfl⟩, fun t => 1 - ψ (1 - t),
        by simp [hψ1], fun t ht t' ht' htt => sub_lt_sub_left (hm (hr t' ht') (hr t ht)
          (sub_lt_sub_left htt 1)) 1, continuousOn_const.sub (hc.comp (by fun_prop) hr),
        fun t ht => hr _ (hI (hr t ht)), fun t ht => (congrArg (G'.edge e')
          (sub_sub_cancel 1 (ψ (1 - t)))).trans (he _ (hr t ht))⟩

/-- **Topological graphs that agree near all points agree**, and finitely many points that are no
vertices do not matter, nor do the ends of the legs. -/
theorem agreeOutside_close_of_near [T2Space S] (hF : F.Finite)
    (hv : ∀ x ∈ F, x ∉ range G.vertex) (hv' : ∀ x ∈ F, x ∉ range G'.vertex)
    (h : ∀ x ∉ F, x ∉ range B.point →
      AgreeNear x (closeData G.toGraphData) (closeData G'.toGraphData)) :
    (closeData G.toGraphData).AgreeOutside (closeData G'.toGraphData) ∅ :=
  ⟨occursOutside_close_of_near hF hv hv' h,
    occursOutside_close_of_near hF hv' hv fun x hx hB => (h x hx hB).symm⟩

omit G' in
/-- **Topological graphs that agree near the points outside a set agree outside it.** -/
theorem agreeOutside_graph_of_near [T2Space S] {G' : ColouredGraph o R B} {K : Set S}
    (hF : F.Finite) (hv : ∀ x ∈ F, x ∉ range G.vertex) (hv' : ∀ x ∈ F, x ∉ range G'.vertex)
    (h : ∀ x ∉ K, x ∉ F → x ∉ range B.point →
      AgreeNear x (closeData G.toGraphData) (closeData G'.toGraphData)) :
    G.AgreeOutside G'.toGraphData K := by
  have key : ∀ G G' : ColouredGraph o R B, (∀ x ∈ F, x ∉ range G.vertex) →
      (∀ x ∈ F, x ∉ range G'.vertex) → (∀ x ∉ K, x ∉ F → x ∉ range B.point →
        AgreeNear x (closeData G.toGraphData) (closeData G'.toGraphData)) →
      G.OccursOutside G'.toGraphData K := fun G G' hv hv' h =>
    ⟨fun e a ha b hb hab hK => isTraced_of_finite G G' hF hv' ha.1 hb.2 hab fun t ht hm =>
      h _ (hK t (Ioo_subset_Icc_self ht)) hm fun hB =>
        (G.edge_mem e t ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩).2 (.inr hB), fun v hvK => by
      obtain ⟨N, hN, hN', -⟩ := h (G.vertex v) hvK (fun hm => hv _ hm (mem_range_self v))
        (vertex_notMem_range_point G v)
      exact (occursOutside_of_close hN').2 v (not_not_intro (mem_of_mem_nhds hN))⟩
  exact ⟨key G G' hv hv' h, key G' G hv' hv fun x hK hx hB => (h x hK hx hB).symm⟩

end Links5.StringNet

end
