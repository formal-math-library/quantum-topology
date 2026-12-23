/-
The graphs of a null combination become pictures in one piecewise-linear disc.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.CommonDisc
import Canon.Lemmas.Links5.Proofs.StringNet.Frozen
import Canon.Lemmas.Links5.Proofs.StringNet.Pictures

/-!
# Common pictures

The graphs of a null combination are pictures in topological discs with the same image and the same
sides. They are moved to graphs that are pictures in the upper half of one piecewise-linear disc,
continued by vertical strands to the bottom.

## Main results

* `Links5.StringNet.exists_isPicture_map`: a change of the square that makes room below a picture.
* `Links5.StringNet.exists_isPicture`: the graphs of a null combination become pictures in one disc.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc)
open BordismPresentation.StringNets (isCompact_unitSquare)
open Canon.StringNet (SlicedNet IsEmbeddedSquare unitSquare openUnitSquare
  path_mem_unitSquare bottomPoint_mem_unitSquare)
open Canon.StringNet.SlicedNet

universe s v u

namespace Collar

variable {C : Type u}

/-- The colour of the piece of an end. -/
theorem endSegment_colour (p q : ℂ) (a : C × Bool) : (endSegment p q a).colour = a.1 := by
  obtain ⟨X, _ | _⟩ := a <;> rfl

/-- The upper part of the square lies in the square. -/
theorem upperPart_subset : upperPart ⊆ unitSquare := fun _ hz =>
  ⟨Ioo_subset_Icc_self hz.1, (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hz.2.1, hz.2.2.le⟩

/-- A change of the square that fixes the sides carries the square onto itself. -/
theorem image_unitSquare {κ : ℂ ≃ₜ ℂ} (h : ∀ z ∉ openUnitSquare, κ z = z) :
    κ '' unitSquare = unitSquare := by
  have hsub := Canon.StringNet.openUnitSquare_subset_unitSquare
  refine Subset.antisymm ?_ fun z hz => ⟨κ.symm z, ?_, κ.apply_symm_apply z⟩
  · rintro _ ⟨z, hz, rfl⟩
    by_contra hne
    exact hne (by rwa [κ.injective (h _ fun h' => hne (hsub h'))])
  · by_contra hne
    have h' := h _ fun h' => hne (hsub h')
    rw [κ.apply_symm_apply] at h'
    exact hne (h' ▸ hz)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The pieces at a vertex of a picture leave the vertex. -/
theorem exists_segment_eq {L : List (C × Bool)} (N : SlicedNet C L) : ∀ w ∈ N.vertices, ∀ i,
    w.segment i ∈ N.segments ∧ ∃ q, w.segment i = endSegment w.point q (w.ends.get i) := by
  have old : ∀ {L : List (C × Bool)} {N : SlicedNet C L}, (∀ w ∈ N.vertices, ∀ i,
      w.segment i ∈ N.segments ∧ ∃ q, w.segment i = endSegment w.point q (w.ends.get i)) →
      ∀ w ∈ N.vertices.map PictureVertex.squeeze, ∀ i,
        w.segment i ∈ N.segments.map Segment.squeeze ∧
          ∃ q, w.segment i = endSegment w.point q (w.ends.get i) := by
    intro L N h w hw i
    obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
    obtain ⟨h1, q, h2⟩ := h w hw' i
    refine ⟨List.mem_map_of_mem h1, squeeze q, ?_⟩
    exact (congrArg Segment.squeeze h2).trans (squeeze_endSegment _ _ _)
  induction N with
  | empty => simp [vertices]
  | vertex l r N ends φ ih =>
    intro w hw i
    rcases List.mem_append.1 hw with hw | hw
    · exact ⟨List.mem_append_left _ (List.mem_append_left _ (old ih w hw i).1), (old ih w hw i).2⟩
    · obtain rfl := List.mem_singleton.1 hw
      exact ⟨List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩), _, rfl⟩
  | birth l r N a ih =>
    intro w hw i
    exact ⟨List.mem_append_left _ (List.mem_append_left _ (old ih w hw i).1), (old ih w hw i).2⟩
  | death l r a N ih =>
    intro w hw i
    exact ⟨List.mem_append_left _ (List.mem_append_left _ (old ih w hw i).1), (old ih w hw i).2⟩

end Collar

open Collar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : List (C × Bool)} {S : Type s}

/-- **Room below a picture**: a change of the square that fixes the sides carries every graph that
is the picture to a graph that is the picture in the upper half, continued by strands. -/
theorem exists_isPicture_map (N : SlicedNet C L) :
    ∃ κ : ℂ ≃ₜ ℂ, (∀ z ∉ openUnitSquare, κ z = z) ∧
      ∀ {B : Canon.StringNet.BoundaryValue S C} {G : Canon.StringNet.GraphData B} {h g : ℂ → S}
        {Φ : S → S}, G.Presents h N → Injective Φ → InjOn g unitSquare →
        (∀ z ∈ unitSquare, Φ (h z) = g (κ z)) → IsPicture (G.map Φ) g N := by
  obtain ⟨κ, h0, hv, hs, hb, hall⟩ := exists_collar N
  obtain ⟨top, ht, hbot, hseg, hpt⟩ := exists_bottom N
  refine ⟨κ, h0, fun {B G h g Φ} hG hΦ hg e => ?_⟩
  have hpath : ∀ s ∈ N.segments, ∀ t ∈ Icc (0 : ℝ) 1, s.path t ∈ unitSquare := by
    intro s hs' t ht'
    rcases hseg s hs' with h1 | ⟨i, rfl⟩
    · exact path_mem_unitSquare (upperPart_subset h1.1) (upperPart_subset h1.2) ht'
    · have h1 := endSegment_forall (P := fun z => z ∈ unitSquare)
        (upperPart_subset (ht i i.2)) (bottomPoint_mem_unitSquare i.2) (L.get i)
      exact path_mem_unitSquare h1.1 h1.2 ht'
  have hvert : ∀ v, ∀ w ∈ N.vertices, G.vertex v = h w.point →
      Φ (G.vertex v) = g (squeeze w.point) := fun v w hw h1 => by
    rw [h1, e _ (upperPart_subset (hpt w hw)), hv w hw]
  -- the pieces of the picture
  have hrun : ∀ s ∈ N.segments, ∀ a φ, G.RunsAlong h s a φ → ∃ ψ,
      (G.map Φ).RunsAlong (g ∘ squeeze) s a ψ ∧ (0 < s.start.im → φ 0 = 0 → ψ 0 = 0) ∧
        (0 < s.finish.im → φ 1 = 1 → ψ 1 = 1) := by
    intro s hs' a φ ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨χ, c1, c2, c3, c4, c5, c6⟩ := hs s hs'
    refine ⟨φ ∘ χ, ⟨h1, h2.comp c1 c3, h3.comp c2 c3, h4.comp c3, fun t ht => ?_⟩,
      fun h6 h7 => by rw [comp_apply, c4 h6, h7], fun h6 h7 => by rw [comp_apply, c5 h6, h7]⟩
    show Φ (G.edge a (φ (χ t))) = _
    rw [h5 _ (c3 ht), e _ (hpath s hs' _ (c3 ht)), c6 t ht]
    rfl
  -- the disc goes onto the disc
  have hin : ∀ x, Φ x ∈ g '' unitSquare → x ∈ h '' unitSquare := by
    rintro x ⟨y, hy, hyx⟩
    rw [← image_unitSquare h0] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, hz, hΦ ((e z hz).trans hyx)⟩
  have hsq : ∀ z ∈ unitSquare, squeeze z ∈ unitSquare := fun z hz =>
    ⟨hz.1, (by linarith [hz.2.1] : (0 : ℝ) ≤ (1 + z.im) / 2),
      (by linarith [hz.2.2] : (1 + z.im) / 2 ≤ 1)⟩
  have hup : ∀ x ∈ (g ∘ squeeze) '' unitSquare, x ∈ g '' unitSquare := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hsq z hz, rfl⟩
  have hedge : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, Φ (G.edge a t) ∈ g '' unitSquare →
      ∃ s ∈ N.segments, ∃ u ∈ Icc (0 : ℝ) 1, Φ (G.edge a t) = g (squeeze (s.path u)) ∨
        ∃ i, Φ (G.edge a t) = g ((strand L i).path u) := by
    intro a t ht h1
    obtain ⟨s, hs', u, hu, hus⟩ := hG.edge_mem a t ht (hin _ h1)
    obtain ⟨u', hu', h2⟩ := hall s hs' u hu
    rw [hus, e _ (hpath s hs' u hu)]
    exact ⟨s, hs', u', hu', h2.imp (congrArg g) fun ⟨i, hi⟩ => ⟨i, congrArg g hi⟩⟩
  refine ⟨⟨fun s hs' => ?_, fun a t ht h1 => ?_, fun w hw => ?_, fun v h1 => ?_⟩, fun i => ?_,
    fun a t ht h1 => ?_, fun v h1 => ?_⟩
  · obtain ⟨a, φ, h1⟩ := hG.segment s hs'
    obtain ⟨ψ, h2, -⟩ := hrun s hs' a φ h1
    exact ⟨a, ψ, h2⟩
  · obtain ⟨s, hs', u, hu, h2 | ⟨i, h2⟩⟩ := hedge a t ht (hup _ h1)
    · exact ⟨s, hs', u, hu, h2⟩
    -- a strand meets the upper half in its highest point
    obtain ⟨z, hz, hze⟩ := h1
    have hbi := bottomPoint_mem_unitSquare i.2
    have hm : squeeze (bottomPoint L.length i) = middlePoint L.length i := by
      simp [squeeze, bottomPoint, middlePoint]
    have h3 := endSegment_forall (P := fun z => z ∈ unitSquare) (hm ▸ hsq _ hbi) hbi
      (L.get i)
    have h4 : squeeze z = (strand L i).path u :=
      hg (hsq z hz) (path_mem_unitSquare h3.1 h3.2 hu) (hze.trans h2)
    obtain ⟨r, hr, h5⟩ := (exists_path_eq_iff _ _ _ _).1 ⟨u, hu, rfl⟩
    have hr0 : r = 0 := by
      have h6 := congrArg Complex.im (h5.trans h4.symm)
      have h7 : 0 ≤ z.im := hz.2.1
      simp [squeeze, middlePoint, bottomPoint] at h6
      linarith [hr.1]
    obtain ⟨u', hu', h6⟩ := (exists_path_eq_iff (top i) (bottomPoint L.length i) (L.get i)
      (bottomPoint L.length i)).2 ⟨1, by simp, by simp⟩
    refine ⟨_, hbot i, u', hu', ?_⟩
    show Φ (G.edge a t) = g (squeeze _)
    rw [h2, h6, hm, ← h5, hr0]
    simp
  · obtain ⟨v, hvw, he, hc, hi⟩ := hG.vertex w hw
    refine ⟨v, hvert v w hw hvw, he, hc, fun i => ?_⟩
    obtain ⟨a, φ, h1, h2, h3⟩ := hi i
    obtain ⟨h4, q, h5⟩ := exists_segment_eq N w hw i
    obtain ⟨ψ, h6, h7, h8⟩ := hrun _ h4 a.1 φ h2
    refine ⟨a, ψ, h1, h6, ?_⟩
    have ha : (w.ends.get i).2 = a.2 := by
      have h9 : w.ends[i.1]? = some (G.colour a.1, a.2) :=
        (congrArg (fun l => l[i.1]?) he).symm.trans (by rw [List.getElem?_map, h1]; rfl)
      rw [List.getElem?_eq_getElem i.2] at h9
      exact congrArg Prod.snd (Option.some.inj h9)
    have hw' : 0 < w.point.im := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (hpt w hw).2.1
    rw [h5] at h7 h8
    rcases h9 : w.ends.get i with ⟨X, _ | _⟩ <;> rw [h9] at ha h7 h8 <;> rw [← ha] at h3 ⊢
    · exact h8 hw' h3
    · exact h7 hw' h3
  · obtain ⟨w, hw, h2⟩ := hG.vertex_mem v (hin _ (hup _ h1))
    exact ⟨w, hw, hvert v w hw h2⟩
  · obtain ⟨s, hs', hc, χ, c1, c2, c3, c4⟩ := hb i
    obtain ⟨a, φ, h1, h2, h3, h4, h5⟩ := hG.segment s hs'
    refine ⟨a, φ ∘ χ, (endSegment_colour _ _ _).trans (hc.symm.trans h1), h2.comp c1 c3,
      h3.comp c2 c3, h4.comp c3, fun t ht => ?_⟩
    show Φ (G.edge a (φ (χ t))) = _
    rw [h5 _ (c3 ht), e _ (hpath s hs' _ (c3 ht)), c4 t ht]
  · obtain ⟨s, hs', u, hu, h2 | ⟨i, h2⟩⟩ := hedge a t ht h1
    · exact .inl ⟨_, hpath s hs' u hu, h2.symm⟩
    · exact .inr ⟨i, u, hu, h2⟩
  · obtain ⟨w, hw, h2⟩ := hG.vertex_mem v (hin _ h1)
    exact ⟨_, upperPart_subset (hpt w hw), (hvert v w hw h2).symm⟩

section Move

variable [TopologicalSpace S] {o : Canon.SurfaceOrientation S} {U K : Set S}
  {B : Canon.StringNet.BoundaryValue S C} {G G' : Canon.StringNet.ColouredGraph o U B} {Φ Ψ : S → S}

/-- What occurs outside a closed set occurs outside its image after moves that agree outside. -/
theorem occursOutside_map (hK : IsClosed K) (h : G.OccursOutside G'.toGraphData K)
    (e : ∀ x ∉ K, Ψ x = Φ x) :
    (G.toGraphData.map Φ).OccursOutside (G'.toGraphData.map Ψ) (Φ '' K) := by
  have hout : ∀ x, Φ x ∉ Φ '' K → x ∉ K := fun x hx h' => hx ⟨x, h', rfl⟩
  refine ⟨fun a r hr r' hr' hrr hav => ?_, fun v hv => ?_⟩
  · obtain ⟨a', ψ, h1, h2, h3, h4, h5⟩ := h.1 a r hr r' hr' hrr fun t ht => hout _ (hav t ht)
    refine ⟨a', ψ, h1, h2, h3, h4, fun t ht => ?_⟩
    show Ψ (G'.edge a' (ψ t)) = Φ (G.edge a t)
    rw [h5 t ht, e _ (hout _ (hav t ht))]
  · obtain ⟨v', h1, he, hc, h2⟩ := h.2 v (hout _ hv)
    refine ⟨v', (congrArg Ψ h1).trans (e _ (hout _ hv)), he, hc, fun i b hb => ?_⟩
    obtain ⟨b', hb', ε, hε, ψ, p0, p1, p2, p3, p4⟩ := h2 i b hb
    have hmap : MapsTo (fun t : ℝ => cond b.2 t (1 - t)) (Icc 0 1) (Icc 0 1) := fun t ht => by
      rcases b with ⟨a, _ | _⟩
      exacts [⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ht]
    have hc : ContinuousOn (G.germ b) (Icc 0 1) :=
      (G.continuousOn_edge b.1).comp (by rcases b with ⟨a, _ | _⟩ <;> dsimp <;> fun_prop) hmap
    have h0 : G.germ b 0 = G.vertex v := by
      have h3 := (G.mem_halfEdges v b).1 (List.mem_of_getElem? hb)
      rcases b with ⟨a, _ | _⟩
      · exact (congrArg (G.edge a) (sub_zero 1)).trans ((G.edge_one a).trans
          (congrArg (Sum.elim G.vertex B.point) h3))
      · exact (G.edge_zero a).trans (congrArg G.vertex h3)
    have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, G.germ b t ∉ K :=
      (hc 0 (left_mem_Icc.2 zero_le_one)).eventually_mem
        (hK.isOpen_compl.mem_nhds (h0 ▸ hout _ hv))
    rw [nhdsWithin_Icc_eq_nhdsGE one_pos] at hev
    obtain ⟨r, hr, hrK⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
    have hle : Icc 0 (min ε r) ⊆ Icc 0 ε := Icc_subset_Icc_right (min_le_left _ _)
    refine ⟨b', hb', min ε r, ⟨lt_min hε.1 hr, (min_le_left _ _).trans hε.2⟩, ψ, p0, p1.mono hle,
      p2.mono hle, p3.mono_left hle, fun t ht => ?_⟩
    show Ψ (G'.germ b' (ψ t)) = Φ (G.germ b t)
    rw [p4 t (hle ht), e _ (hrK ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)]

end Move

section Larger

variable [TopologicalSpace S] {o : Canon.SurfaceOrientation S} {U W Q : Set S}

/-- Moves that fix all points outside a part of `U` are moves of `U`. -/
theorem isMoveFamily_of_fix {H : ℝ → S → S} (hH : Canon.StringNet.IsMoveFamily o W Q H)
    (hWU : W ⊆ U) (hf : ∀ t, ∀ x ∉ W, H t x = x) : Canon.StringNet.IsMoveFamily o U Q H where
  continuous := hH.continuous
  isMove t :=
    { hH.isMove t with
      mapsTo := fun x hx => by
        by_cases h : x ∈ W
        exacts [hWU ((hH.isMove t).mapsTo h), (hf t x h).symm ▸ hx] }
  zero := hH.zero

end Larger

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U W : Set S}

/-- **Common pictures**: the graphs of a null combination are moved to pictures in the upper half of
one piecewise-linear disc. Nothing changes outside an open set that contains the old discs. -/
theorem exists_isPicture (hW : IsOpen W) (hWU : W ⊆ U) {n : ℕ} (i₀ : Fin n)
    {G : Fin n → Canon.StringNet.ColouredGraph (topOrientation σ) U
      (∅ : Canon.StringNet.BoundaryValue S C)} {h : Fin n → ℂ → S} {N : Fin n → SlicedNet C L}
    (hh : ∀ i, IsEmbeddedSquare (topOrientation σ) W (h i))
    (hp : ∀ i, (G i).Presents (h i) (N i))
    (hside : ∀ i j, EqOn (h i) (h j) (unitSquare \ openUnitSquare))
    (himage : ∀ i j, h i '' unitSquare = h j '' unitSquare)
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h i '' unitSquare)) :
    ∃ (g : ℂ → S) (Q : Fin n → Canon.StringNet.ColouredGraph (topOrientation σ) U
      (∅ : Canon.StringNet.BoundaryValue S C)), IsEmbeddedDisc σ W g ∧
      (∀ i, IsIsotopicRel Wᶜ (G i) (Q i)) ∧ (∀ i, IsPicture (Q i).toGraphData g (N i)) ∧
      ∀ i j, (Q i).AgreeOutside (Q j).toGraphData (g '' unitSquare) := by
  choose κ hκ hpic using fun i => exists_isPicture_map (S := S) (N i)
  obtain ⟨g, H, hg, hH, hHf, hgκ, hout⟩ := exists_common_disc hW i₀ hh hside himage hκ
  replace hH := fun i => isMoveFamily_of_fix (hH i) hWU (hHf i)
  have hB : (∅ : Set S) = range (∅ : Canon.StringNet.BoundaryValue S C).point :=
    (range_eq_empty (ι := Fin 0) _).symm
  rw [hB] at hH
  have key : ∀ i j, ((G i).toGraphData.map (H i 1)).OccursOutside ((G j).toGraphData.map (H j 1))
      (g '' unitSquare) := fun i j => by
    have h1 : H i 1 '' (h i '' unitSquare) = g '' unitSquare :=
      (image_image _ _ _).trans <| (image_congr (hgκ i)).trans <| (image_image _ _ _).symm.trans <|
        congrArg (image g) (image_unitSquare (hκ i))
    rw [← h1]
    exact occursOutside_map
      (isCompact_unitSquare.image_of_continuousOn (hh i).continuousOn).isClosed (ha i j).1
      fun x hx => hout j i x (himage i i₀ ▸ hx)
  exact ⟨g, fun i => (G i).mapMove ((hH i).isMove 1), hg, fun i =>
    isIsotopicRel_mapMove (G i) (hH i) (hHf i),
    fun i => hpic i (hp i) ((hH i).isMove 1).injective hg.injOn (hgκ i),
    fun i j => ⟨key i j, key j i⟩⟩

end Links5.StringNet

end
