/-
Vertical strands of the cylinder with a vertex halfway.
-/
import Canon.Lemmas.FurtherNotions.StringNetUnion
import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# Vertical strands with a vertex

Each of the vertical strands has a vertex halfway, from which both halves run away or towards which
both of them run. Their colours are an object and its dual, and the vertex has the coevaluation.

## Main definitions

* `Links5.StringNet.nodeDrawing`: the strands.

## Main results

* `Links5.StringNet.exists_nodeGraph`: they are a coloured graph.
* `Links5.StringNet.nodeDrawing_agree_lower`, `Links5.StringNet.nodeDrawing_agree_upper`: below and
  above the vertices they are vertical strands.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open FurtherNotions.StringNetUnion Published5.StringNet

noncomputable section

namespace Links5.StringNet

universe v u

variable {C : Type u}

/-- At the points of a boundary value there are columns of the cylinder without the others. -/
theorem exists_column (V : CircleValue C) : ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧
    ∀ i j : Fin V.points.length, ∀ p ∈ Icc (-r) r, ∀ y y' : ℝ,
      proj ⟨V.points[i].1 + p, y⟩ = proj ⟨V.points[j].1, y'⟩ → i = j ∧ p = 0 ∧ y = y' := by
  have h : ∀ᶠ p in 𝓝 (0 : ℝ), p < 1 / 2 ∧ ∀ i j : Fin V.points.length, i ≠ j →
      ((V.points[i].1 + p : ℝ) : AddCircle (1 : ℝ)) ≠ V.points[j].1 := by
    refine (eventually_lt_nhds (by norm_num)).and (eventually_all.2 fun i => eventually_all.2
      fun j => eventually_imp_distrib_left.2 fun hij => ContinuousAt.eventually_ne
        ((AddCircle.continuous_mk' 1).comp (continuous_const.add continuous_id)).continuousAt
          fun h => ?_)
    have hm : ∀ k : Fin V.points.length, V.points[k].1 ∈ Ico (0 : ℝ) (0 + 1) := fun k => by
      simpa using V.mem _ (List.getElem_mem k.2)
    have h : V.points[i].1 = V.points[j].1 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (hm i) (hm j)).1 (by simpa using h)
    exact hij.lt_or_gt.elim (fun h' => (List.pairwise_iff_getElem.1 V.pairwise i j _ _ h').ne h)
      fun h' => (List.pairwise_iff_getElem.1 V.pairwise j i _ _ h').ne' h
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at h
  have hr1 := (h ⟨by linarith, le_rfl⟩).1
  refine ⟨r, hr, hr1, fun i j p hp y y' e => ?_⟩
  obtain rfl : i = j := by
    by_contra hij
    exact (h hp).2 i j hij (congrArg Prod.fst e)
  have := re_eq_of_proj e (by simp; linarith [hp.2]) (by simp; linarith [hp.1])
  exact ⟨rfl, by simpa using this, congrArg Prod.snd e⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The disc at a vertex of vertical edges.** At most one of the half-edges there runs upwards and
at most one downwards, in this order. -/
theorem exists_uprightStar {V E : Type} [Fintype V] [Fintype E] (D : Drawing C Cylinder V E)
    {w : V} {x y r d : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) (hd : 0 < d)
    (hw : D.vertex w = proj ⟨x, y⟩) {s : E × Bool → Bool}
    (hs : ((D.halfEdges w).map s).Sublist [true, false])
    (hl : ∀ a ∈ D.halfEdges w, ∃ c ∈ Ioc (0 : ℝ) 1, ∀ t,
      D.edge a.1 (cond a.2 (c * t) (1 - c * t)) = proj ⟨x, y + cond (s a) t (-t) * d⟩)
    (hv : ∀ w', ∀ p ∈ Icc (-r) r, ∀ q ∈ Icc (-d) d,
      proj ⟨x + p, y + q⟩ = D.vertex w' → w' = w)
    (he : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (-r) r, ∀ q ∈ Icc (-d) d,
      proj ⟨x + p, y + q⟩ = D.edge e t → p = 0 ∧ ∃ a ∈ D.halfEdges w, 0 ≤ cond (s a) q (-q)) :
    ∃ h : ℂ → Cylinder, IsEmbeddedDisc orientation univ h ∧
      D.toData.IsStar h unitSquare (Fintype.equivFin V w) squareCentre
        ((List.range (D.halfEdges w).length).map (bottomPoint (D.halfEdges w).length)) := by
  have hq : ∀ z ∈ unitSquare, r * (2 * z.re - 1) ∈ Icc (-r) r ∧ d * (2 * z.im - 1) ∈ Icc (-d) d ∧
      patch (x - r) (x + r) (y - d) (y + d) z =
        proj ⟨x + r * (2 * z.re - 1), y + d * (2 * z.im - 1)⟩ := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [patch_apply]
    congr 2 <;> ring
  have key := exists_isStar_disc (G := D.toData) (v := Fintype.equivFin V w) (m := squareCentre)
    (q := ((D.halfEdges w).map s).map fun i => ⟨1 / 2, cond i 1 0⟩) (U := univ)
    (isEmbeddedDisc_patch (a := x - r) (b := x + r) (s := y - d) (t := y + d) (by linarith)
      (by linarith) (by linarith) fun _ _ _ _ => mem_univ _) isPiece_unitSquare
    ⟨squareCentre_mem_interior, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  · simpa [Drawing.toData] using key
  · simp only [List.mem_map]
    rintro _ ⟨i, -, rfl⟩
    refine ⟨subset_closure ⟨by norm_num, by cases i <;> norm_num⟩, fun h => ?_⟩
    rw [interior_unitSquare] at h
    cases i
    exacts [lt_irrefl _ h.2.1, lt_irrefl _ h.2.2]
  · simp [Drawing.toData]
  · rw [(hq _ (interior_subset squareCentre_mem_interior)).2.2]
    simp [hw]
  · intro i a z ha hz
    simp only [Drawing.toData, Equiv.symm_apply_apply, List.getElem?_map,
      Option.map_eq_some_iff] at ha hz
    obtain ⟨a, ha, rfl⟩ := ha
    simp only [ha, Option.some.injEq, exists_eq_left'] at hz
    subst hz
    obtain ⟨c, hc, hl⟩ := hl a (List.mem_of_getElem? ha)
    refine ⟨fun t => c * t, mul_zero c, fun _ _ _ _ h => mul_lt_mul_of_pos_left h hc.1, by fun_prop,
      fun t ht => ⟨mul_nonneg hc.1.le ht.1, mul_le_one₀ hc.2 ht.1 ht.2⟩, fun t ht => ?_⟩
    refine (congrArg (D.edge · _) (Equiv.symm_apply_apply _ _)).trans ((hl t).trans ?_)
    rw [patch_apply]
    refine congrArg proj (Complex.ext ?_ ?_) <;> cases s a <;> simp <;> ring
  · rintro w' ⟨z, hz, e⟩
    obtain ⟨h1, h2, h3⟩ := hq z hz
    exact (Equiv.symm_apply_eq _).1 (hv _ _ h1 _ h2 (h3.symm.trans e))
  · rintro e t ht ⟨z, hz, e'⟩
    obtain ⟨h1, h2, h3⟩ := hq z hz
    obtain ⟨h0, a, ha, h4⟩ := he _ t ht _ h1 _ h2 (h3.symm.trans e')
    refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem ha), z, ?_, e'⟩
    have h0 : z.re = 1 / 2 := by
      have := (mul_eq_zero.1 h0).resolve_left hr0.ne'
      linarith
    generalize s a = i at h4
    cases i
    · have h4 : 0 ≤ -(d * (2 * z.im - 1)) := h4
      exact ⟨2 * z.im, 1 - 2 * z.im, by linarith [hz.2.1], by nlinarith, by ring,
        Complex.ext (by simp [h0]; ring) (by simp; ring)⟩
    · have h4 : 0 ≤ d * (2 * z.im - 1) := h4
      exact ⟨2 - 2 * z.im, 2 * z.im - 1, by linarith [hz.2.2], by nlinarith, by ring,
        Complex.ext (by simp [h0]; ring) (by simp; ring)⟩
  · exact (hs.nodup (by simp)).map fun i j h => by cases i <;> cases j <;> simp at h ⊢
  · exact IsCcwList.sublist (.cons (List.pairwise_singleton _ _) (List.triplewise_singleton _ _))
      (hs.map _)

variable [Preadditive C] [PivotalCategoryB C]

/-- Vertical strands from the height `l` to the height `u` with a vertex of two half-edges at the
height `m`. The edges run away from this vertex for `b = true` and towards it for `b = false`. The
edge above the vertex is `(i, true)`, the one below is `(i, false)`. -/
def nodeDrawing (b : Bool) (P : List (ℝ × C)) (l m u : ℝ) :
    Drawing C Cylinder (Fin P.length ⊕ Fin P.length × Bool) (Fin P.length × Bool) where
  vertex := Sum.elim (fun i => proj ⟨P[i].1, m⟩) fun e => proj ⟨P[e.1].1, cond e.2 u l⟩
  edge e t := proj ⟨P[e.1].1, AffineMap.lineMap (cond b m (cond e.2 u l))
    (cond b (cond e.2 u l) m) t⟩
  source e := cond b (.inl e.1) (.inr e)
  target e := cond b (.inr e) (.inl e.1)
  colour e := cond (e.2 == b) (P[e.1].2ᘁ : C) P[e.1].2
  halfEdges := Sum.elim (fun i => [((i, true), b), ((i, false), b)]) fun e => [(e, !b)]
  vertexColour
    | .inl i => match b with
      | true => turnOn (P[i].2, false)
      | false => turnOn ((P[i].2ᘁ : C), true)
    | .inr _ => 0

section Edges

variable (b : Bool) (P : List (ℝ × C)) (l m u : ℝ) (e : Fin P.length × Bool)

/-- The edges are vertical strands. -/
theorem nodeDrawing_edge : vertical (cond b m (cond e.2 u l)) (cond b (cond e.2 u l) m)
    (P[e.1].1, cond (e.2 == b) (P[e.1].2ᘁ : C) P[e.1].2) =
      ((nodeDrawing b P l m u).edge e, (nodeDrawing b P l m u).colour e) := by
  refine Prod.ext (funext fun t => congrArg proj (Complex.ext ?_ ?_)) rfl
  · simp [lineMap_re]
  · rw [lineMap_im, AffineMap.lineMap_apply_module']
    simp [add_comm]

/-- The edges as paths that start at the vertices halfway. -/
theorem nodeDrawing_edge_apply (t : ℝ) : (nodeDrawing b P l m u).edge e t =
    proj ⟨P[e.1].1, m + cond b t (1 - t) * (cond e.2 u l - m)⟩ := by
  refine congrArg (fun y => proj ⟨P[e.1].1, y⟩) ?_
  rw [AffineMap.lineMap_apply_module']
  cases b <;> simp <;> ring

end Edges

/-- The laws of a coloured graph for vertical strands with a vertex. -/
theorem isGraph_nodeDrawing (b : Bool) (V : CircleValue C) {l m u : ℝ} (hl : l < m) (hu : m < u) :
    (nodeDrawing b V.points l m u).IsGraph univ := by
  obtain ⟨r, hr0, -, hr⟩ := exists_column V
  have key : ∀ (i j : Fin V.points.length) (y y' : ℝ),
      proj ⟨V.points[i].1, y⟩ = proj ⟨V.points[j].1, y'⟩ → i = j ∧ y = y' := fun i j y y' h =>
    have h := hr i j 0 ⟨by linarith, hr0.le⟩ y y' (by rwa [add_zero])
    ⟨h.1, h.2.2⟩
  have hE : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, m + cond b t (1 - t) * (cond s u l - m) ∈
      cond s (Ioo m u) (Ioo l m) := fun s t ht => by
    have hT : cond b t (1 - t) ∈ Ioo (0 : ℝ) 1 := by
      cases b
      exacts [⟨by simpa using ht.2, by simpa using ht.1⟩, ht]
    cases s <;> constructor <;> simp only [cond_true, cond_false] <;> nlinarith [hT.1, hT.2]
  refine ⟨?_, fun _ => mem_univ _, fun e => ?_, fun e => ?_, fun e => ?_, fun e s hs t ht h => ?_,
    fun e t ht => ⟨mem_univ _, ?_⟩, ?_, ?_, ?_⟩
  · rintro (i | ⟨i, s⟩) (j | ⟨j, s'⟩) h <;> obtain ⟨rfl, h'⟩ := key _ _ _ _ h
    · rfl
    · cases s'
      exacts [(hl.ne' h').elim, (hu.ne h').elim]
    · cases s
      exacts [(hl.ne h').elim, (hu.ne' h').elim]
    · cases s <;> cases s'
      exacts [rfl, ((hl.trans hu).ne h').elim, ((hl.trans hu).ne' h').elim, rfl]
  · exact Eq.subst (motive := IsPLPath) (congrArg Prod.fst (nodeDrawing_edge b V.points l m u e))
      (isPLPath_proj _)
  · rw [nodeDrawing_edge_apply]
    cases b <;> simp [nodeDrawing]
  · rw [nodeDrawing_edge_apply]
    cases b <;> simp [nodeDrawing]
  · rw [nodeDrawing_edge_apply, nodeDrawing_edge_apply] at h
    have h := mul_right_cancel₀ (sub_ne_zero.2 (by cases e.2; exacts [hl.ne, hu.ne']))
      (add_left_cancel (key _ _ _ _ h).2)
    cases b
    exacts [sub_right_injective h, h]
  · obtain ⟨j, s'⟩ := e
    have h := hE s' t ht
    rintro (i | ⟨i, s⟩) hv <;> rw [nodeDrawing_edge_apply] at hv <;>
      rw [← (key _ _ _ _ hv).2] at h
    · cases s'
      exacts [lt_irrefl _ h.2, lt_irrefl _ h.1]
    · cases s' <;> cases s
      exacts [lt_irrefl _ h.1, lt_asymm hu h.2, lt_asymm hl h.1, lt_irrefl _ h.2]
  · rintro ⟨i, s⟩ ⟨j, s'⟩ he t ht t' ht' h
    rw [nodeDrawing_edge_apply, nodeDrawing_edge_apply] at h
    obtain ⟨rfl, h⟩ := key _ _ _ _ h
    have h1 := hE s t ht
    have h2 := hE s' t' ht'
    rw [← h] at h2
    cases s <;> cases s'
    exacts [he rfl, lt_asymm h1.2 h2.1, lt_asymm h1.1 h2.2, he rfl]
  · rintro (i | ⟨i, s⟩) <;> simp [nodeDrawing]
  · rintro (i | ⟨i, s⟩) ⟨⟨j, _ | _⟩, _ | _⟩ <;> cases b <;> simp [nodeDrawing]

/-- **Vertical strands with a vertex** are a coloured graph. -/
theorem exists_nodeGraph (b : Bool) (V : CircleValue C) {l m u : ℝ} (hl : l < m) (hu : m < u) :
    ∃ G : ColouredGraph C orientation (univ : Set Cylinder),
      G.toGraphData = (nodeDrawing b V.points l m u).toData := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_column V
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min (sub_pos.2 hl) (sub_pos.2 hu))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hd'
  have hc : ∀ s, ∃ c ∈ Ioc (0 : ℝ) 1, ∀ t, c * t * (cond s u l - m) = cond s t (-t) * d := by
    rintro (_ | _)
    · refine ⟨d / (m - l), ⟨div_pos hd (by linarith), (div_le_one (by linarith)).2 h1.le⟩,
        fun t => ?_⟩
      have : m - l ≠ 0 := by linarith
      simp only [cond_false]
      field_simp
      ring
    · refine ⟨d / (u - m), ⟨div_pos hd (by linarith), (div_le_one (by linarith)).2 h2.le⟩,
        fun t => ?_⟩
      have : u - m ≠ 0 := by linarith
      simp only [cond_true]
      field_simp
  have hT : ∀ t ∈ Icc (0 : ℝ) 1, cond b t (1 - t) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    cases b
    exacts [⟨by simpa using ht.2, by simpa using ht.1⟩, ht]
  refine ⟨(nodeDrawing b V.points l m u).toGraph (isGraph_nodeDrawing b V hl hu) ?_, rfl⟩
  rintro (i | ⟨i, s⟩)
  · refine exists_uprightStar _ hr0 hr1 hd (x := V.points[i].1) (y := m) rfl
      (s := fun a => a.1.2) (by simp [nodeDrawing]) (fun a ha => ?_) ?_ ?_
    · obtain ⟨s, rfl⟩ : ∃ s, a = ((i, s), b) := by
        rcases List.mem_pair.1 ha with rfl | rfl
        exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
      obtain ⟨c, hc, h⟩ := hc s
      refine ⟨c, hc, fun t => ?_⟩
      rw [nodeDrawing_edge_apply, ← h]
      cases b <;> simp
    · rintro (j | ⟨j, _ | _⟩) p hp q hq e <;> obtain ⟨rfl, -, e⟩ := hr _ _ p hp _ _ e
      · rfl
      · linarith [hq.1, show m + q = l from e]
      · linarith [hq.2, show m + q = u from e]
    · rintro ⟨j, s⟩ t ht p hp q hq e
      rw [nodeDrawing_edge_apply] at e
      obtain ⟨rfl, rfl, h⟩ := hr _ _ p hp _ _ e
      refine ⟨rfl, ((i, s), b), by cases s <;> simp [nodeDrawing], ?_⟩
      have hT := hT t ht
      cases s <;> simp at h ⊢ <;> nlinarith [hT.1]
  · refine exists_uprightStar _ hr0 hr1 hd (x := V.points[i].1) (y := cond s u l) rfl
      (s := fun a => !a.1.2) (by cases s <;> simp [nodeDrawing]) (fun a ha => ?_) ?_ ?_
    · obtain rfl := List.mem_singleton.1 ha
      obtain ⟨c, hc, h⟩ := hc s
      refine ⟨c, hc, fun t => ?_⟩
      rw [nodeDrawing_edge_apply]
      have h := h t
      congr 2
      cases b <;> cases s <;> simp at h ⊢ <;> linarith
    · rintro (j | ⟨j, s'⟩) p hp q hq e <;> obtain ⟨rfl, -, e⟩ := hr _ _ p hp _ _ e
      · cases s <;> simp at e <;> linarith [hq.1, hq.2]
      · cases s <;> cases s' <;> first | rfl | (simp at e; linarith [hq.1, hq.2])
    · rintro ⟨j, s'⟩ t ht p hp q hq e
      rw [nodeDrawing_edge_apply] at e
      obtain ⟨rfl, rfl, h⟩ := hr _ _ p hp _ _ e
      refine ⟨rfl, ((i, s), !b), List.mem_singleton_self _, ?_⟩
      have hT := hT t ht
      cases s <;> cases s' <;> simp at h ⊢ <;> nlinarith [hT.1, hT.2]

/-- On either side of the vertices there are only the edges of this side. -/
theorem nodeDrawing_agree (b s : Bool) (P : List (ℝ × C)) {l m u : ℝ} (hl : l < m) (hu : m < u) :
    (nodeDrawing b P l m u).toData.AgreeOutside (strands (P.map fun x =>
      vertical (cond b m (cond s u l)) (cond b (cond s u l) m)
        (x.1, cond (s == b) (x.2ᘁ : C) x.2))) {x | cond s (x.2 ≤ m) (m ≤ x.2)} := by
  set D := nodeDrawing b P l m u
  set L := P.map _
  obtain ⟨c, hi⟩ : ∃ c : Fin L.length ≃ Fin P.length,
      ∀ i, L[i] = (D.edge (c i, s), D.colour (c i, s)) :=
    ⟨finCongr (List.length_map _), fun i => (List.getElem_map _).trans
      (nodeDrawing_edge b P l m u (Fin.cast (List.length_map _) i, s))⟩
  have key : ∀ i, LooksAlike (strands L) D.toData (strandEnd L i (!b))
      (Fintype.equivFin _ (.inr (c i, s))) := fun i => by
    refine Drawing.looksAlike _ ?_ ?_ Limits.zero_comp fun n a a' ha ha' => ?_
    · rw [vertex_strandEnd, hi]
      cases b <;> simp [nodeDrawing, D]
    · rw [GraphData.ends, halfEdges_strandEnd]
      exact congrArg (fun x => [(Prod.snd x, !b)]) (hi i)
    · rw [halfEdges_strandEnd] at ha
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? ha)
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? ha')
      exact (congrArg Prod.fst (hi i)).symm
  refine ⟨occursOutside_of_looksAlike (fun e ⟨t, ht, he⟩ => ?_) fun v hv => ?_,
    occursOutside_of_looksAlike (fun i _ => ⟨Fintype.equivFin _ (c i, s), ?_, ?_⟩) fun v hv => ?_⟩
  · obtain ⟨⟨i, s'⟩, rfl⟩ := Drawing.exists_edge _ e
    obtain ⟨i, rfl⟩ := c.surjective i
    have e := Equiv.symm_apply_apply (Fintype.equivFin _) (c i, s')
    obtain rfl : s' = s := by
      have hT : 0 ≤ cond b t (1 - t) := by
        cases b
        exacts [sub_nonneg.2 ht.2, ht.1]
      by_contra hs
      refine he ?_
      change D.edge ((Fintype.equivFin _).symm _) t ∈ _
      rw [e, nodeDrawing_edge_apply]
      cases s <;> cases s'
      exacts [(hs rfl).elim, le_add_of_nonneg_right (mul_nonneg hT (sub_nonneg.2 hu.le)),
        add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hT (sub_nonpos.2 hl.le)),
        (hs rfl).elim]
    exact ⟨i, (congrArg Prod.snd (hi i)).trans (congrArg D.colour e).symm,
      (congrArg Prod.fst (hi i)).trans (congrArg D.edge e).symm⟩
  · obtain ⟨w, rfl⟩ := Drawing.exists_vertex _ v
    change D.vertex ((Fintype.equivFin _).symm _) ∉ _ at hv
    rw [Equiv.symm_apply_apply] at hv
    obtain i | ⟨i, s'⟩ := w
    · refine (hv ?_).elim
      cases s
      exacts [le_refl m, le_refl m]
    · obtain ⟨i, rfl⟩ := c.surjective i
      obtain rfl : s' = s := by
        by_contra hs
        refine hv ?_
        cases s <;> cases s'
        exacts [(hs rfl).elim, hu.le, hl.le, (hs rfl).elim]
      exact ⟨_, (key i).symm⟩
  · exact (congrArg D.colour (Equiv.symm_apply_apply _ _)).trans (congrArg Prod.snd (hi i)).symm
  · exact (congrArg D.edge (Equiv.symm_apply_apply _ _)).trans (congrArg Prod.fst (hi i)).symm
  · obtain ⟨i, b', rfl⟩ := exists_strandEnd L v
    obtain rfl : b' = !b := by
      by_contra hb
      obtain rfl : b' = b := by simpa using hb
      refine hv ?_
      rw [vertex_strandEnd, hi]
      change D.edge _ _ ∈ _
      rw [nodeDrawing_edge_apply, show cond b' (cond b' 0 1) (1 - cond b' 0 1) = (0 : ℝ) by
        cases b' <;> simp, zero_mul, add_zero]
      cases s
      exacts [le_refl m, le_refl m]
    exact ⟨_, key i⟩

/-- Below the vertices there are only the lower edges. -/
theorem nodeDrawing_agree_lower (b : Bool) (P : List (ℝ × C)) {l m u : ℝ} (hl : l < m)
    (hu : m < u) : (nodeDrawing b P l m u).toData.AgreeOutside
      (strands (P.map fun x => cond b (vertical m l x) (vertical l m (x.1, (x.2ᘁ : C)))))
        {x | m ≤ x.2} := by
  cases b
  exacts [nodeDrawing_agree false false P hl hu, nodeDrawing_agree true false P hl hu]

/-- Above the vertices there are only the upper edges. -/
theorem nodeDrawing_agree_upper (b : Bool) (P : List (ℝ × C)) {l m u : ℝ} (hl : l < m)
    (hu : m < u) : (nodeDrawing b P l m u).toData.AgreeOutside
      (strands (P.map fun x => cond b (vertical m u (x.1, (x.2ᘁ : C))) (vertical u m x)))
        {x | x.2 ≤ m} := by
  cases b
  exacts [nodeDrawing_agree false true P hl hu, nodeDrawing_agree true true P hl hu]

end Links5.StringNet

end
