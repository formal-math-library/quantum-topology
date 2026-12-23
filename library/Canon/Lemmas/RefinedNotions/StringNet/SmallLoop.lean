import Canon.Lemmas.RefinedNotions.StringNet.CrossingValue

/-!
# A small loop round a marked point on the collar

A small loop round a marked point that a straight leg leaves is a circle on the collar that crosses
the leg. It is below the vertex where the direction of the leg turns. Moved up it has the same value
in a box at the leg as a loop above this vertex.

## Main results

* `RefinedNotions.StringNet.IsFilling.hasValue_smallLoop`: the value in the box.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory ExactPairing Set Function Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s t v u

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] {c : Collars σ A} {τ : SurfaceOrientation T}
  {ι : S → T} {h : A → ℂ → T}
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

namespace IsFilling

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
/-- A small disc round a marked point is the part of the collar below a height. -/
theorem mem_shrunkDisc_iff (H : IsFilling c τ ι h) {f : A} {m : ℤ} (hm : m ≤ 0) {y : Cylinder} :
    ι (c.map f y) ∈ shrunkDisc (h f) (2 ^ m) '' unitSquare ↔ y.2 ≤ m := by
  have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
  rw [shrunkDisc, image_comp, ← radius_intCast, ← insert_image_polar]
  refine ⟨?_, fun hy => ⟨polar y, .inr ⟨y, hy, rfl⟩, (H.collar f y (hy.trans hm')).symm⟩⟩
  rintro ⟨_, rfl | ⟨x, hx, rfl⟩, e⟩
  · exact (H.apply_ne _ f e.symm).elim
  · rw [← H.collar f x (le_trans hx hm')] at e
    obtain rfl := (c.isSurfaceEmbedding f).injective (H.isSurfaceEmbedding.injective e)
    exact hx

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
/-- The rim of a small disc is a circle on the collar, run to the left. -/
theorem shrunkDisc_rim (H : IsFilling c τ ι h) (f : A) {m : ℤ} (hm : m ≤ 0) (t : ℝ) :
    shrunkDisc (h f) (2 ^ m) (rim (Int.fract (5 / 8 + t))) =
      ι (c.map f (proj ⟨1 / 2 - t, m⟩)) := by
  have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
  rw [H.collar f _ hm', polar_intCast, show 9 / 8 - (1 / 2 - t) = 5 / 8 + t by ring]
  rfl

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
/-- The line in a small disc from the marked point straight up. -/
theorem exists_shrunkDisc_line (H : IsFilling c τ ι h) (f : A) {m : ℤ} (hm : m ≤ 0) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : ∃ y ≤ (m : ℝ),
      shrunkDisc (h f) (2 ^ m) (AffineMap.lineMap squareCentre (rim (5 / 8)) t) =
        ι (c.map f (proj ⟨1 / 2, y⟩)) := by
  have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨y, hy⟩ := exists_radius_eq (mul_pos h2 ht.1)
  have hym : y ≤ m := strictMono_radius.le_iff_le.1 (by
    rw [hy, radius_intCast]
    exact mul_le_of_le_one_right h2.le ht.2)
  refine ⟨y, hym, ?_⟩
  rw [H.collar f _ (hym.trans hm'), polar_half, hy]
  refine congrArg (h f) ?_
  rw [AffineMap.homothety_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
  simp [mul_assoc]

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
theorem isClosed_shrunkDisc (H : IsFilling c τ ι h) (f : A) {m : ℤ} (hm : m ≤ 0) :
    IsClosed (shrunkDisc (h f) (2 ^ m) '' unitSquare) := by
  have := τ.t2Space
  refine (isCompact_unitSquare.image_of_continuousOn ((continuousOn_disc (H.disc f)).comp
    (AffineMap.homothety_continuous _ _).continuousOn fun z hz =>
      homothety_mem_unitSquare ⟨by positivity, ?_⟩ hz)).isClosed
  exact zpow_le_one_of_nonpos₀ one_le_two hm

variable (H : IsFilling c τ ι h) {Y : A → C}
  (Γ : GraphWithLegs σ c.interior (c.value fun a => legValue (Y a))) {f : A} {m : ℤ} {y : Center C}
  {B : C} {L : ColouredGraph C τ univ}

variable (hm : m ≤ -3)
  (hL : IsCrossLoop (h f) (5 / 8) (2 ^ m) y B (H.straight Γ).1.toGraphData L.toGraphData)

include hm hL

/-- On the collar the graph with the small loop is the leg and the loop. -/
theorem eq_of_mem_smallLoop {x : Cylinder} (hx : x.2 < 1 / 2) (hxL : ι (c.map f x) ∈ L.support) :
    x = proj ⟨1 / 2, x.2⟩ ∨ x.2 = m := by
  have hm0 : m ≤ 0 := by omega
  have hi : ∀ {z}, ι (c.map f z) = ι (c.map f x) → z = x := fun h =>
    (c.isSurfaceEmbedding f).injective (H.isSurfaceEmbedding.injective h)
  by_cases hxm : x.2 ≤ m
  · obtain ⟨z, hz | ⟨s, hs, rfl⟩, e⟩ := hL.support_subset ⟨hxL, (H.mem_shrunkDisc_iff hm0).2 hxm⟩
    · rw [segment_eq_image_lineMap] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      rcases ht.1.eq_or_lt with rfl | h0
      · rw [AffineMap.lineMap_apply_zero] at e
        exact (H.apply_ne _ f (by simpa using e.symm)).elim
      · obtain ⟨y, -, h⟩ := H.exists_shrunkDisc_line f hm0 ⟨h0, ht.2⟩
        obtain rfl := hi (h.symm.trans e)
        exact .inl rfl
    · obtain ⟨t, -, h⟩ := exists_rim_fract_eq (5 / 8) hs
      rw [← h, H.shrunkDisc_rim f hm0] at e
      obtain rfl := hi e
      exact .inr rfl
  · exact .inl (H.eq_of_mem_straight Γ hx (support_sdiff_subset (H.isClosed_shrunkDisc f hm0)
      hL.agree.2 ⟨hxL, fun h => hxm ((H.mem_shrunkDisc_iff hm0).1 h)⟩))

/-- On the collar this graph has two vertices. -/
theorem eq_of_vertex_smallLoop {x : Cylinder} (hx : x.2 < 1 / 2) {w : Fin L.numVertices}
    (hw : L.vertex w = ι (c.map f x)) : x = proj ⟨1 / 2, -2⟩ ∨ x = proj ⟨1 / 2, m⟩ := by
  have hm0 : m ≤ 0 := by omega
  by_cases hxm : x.2 ≤ m
  · obtain ⟨p, q, -, -, -, hp, hq, huniq, -⟩ := hL.exists_loop
    rcases huniq w (hw ▸ (H.mem_shrunkDisc_iff hm0).2 hxm) with rfl | rfl
    · exact (H.apply_ne _ f (hw.symm.trans hp)).elim
    · refine .inr ((c.isSurfaceEmbedding f).injective (H.isSurfaceEmbedding.injective
        (hw.symm.trans (hq.trans ?_))))
      have := H.shrunkDisc_rim f hm0 0
      rwa [add_zero, sub_zero, Int.fract_eq_self.2 (by norm_num)] at this
  · obtain ⟨v, hv, -⟩ := hL.agree.2.2 w fun h => hxm ((H.mem_shrunkDisc_iff hm0).1 (hw ▸ h))
    exact .inl (H.eq_of_vertex_straight Γ hx (hv.trans hw))

/-- The vertex where the direction of the leg turns. -/
theorem hasNode_turn : HasNode L.toGraphData (ι (c.map f (proj ⟨1 / 2, -2⟩)))
    ([0, 2].map fun i => (ι ∘ c.map f) '' crossArm (-2) i) [(Y f, false), ((Y f)ᘁ, false)]
    (turnOn ((Y f)ᘁ, true)) := by
  have hm0 : m ≤ 0 := by omega
  refine (H.hasNode_capped _ _ f).congr (.of_agreeOutside (H.isClosed_shrunkDisc f hm0) hL.agree
    fun h => ?_)
  have h1 : (-2 : ℝ) ≤ m := (H.mem_shrunkDisc_iff hm0).1 h
  have h2 : (m : ℝ) ≤ -3 := by exact_mod_cast hm
  linarith

/-- The crossing of the leg and the small loop. -/
theorem hasNode_smallLoop : HasNode L.toGraphData (ι (c.map f (proj ⟨1 / 2, m⟩)))
    ([2, 3, 0, 1].map fun i => (ι ∘ c.map f) '' crossArm m i)
    [(y.1, false), (B, false), (y.1, true), (B, true)] (letterCrossing y (B, false)) := by
  have hm0 : m ≤ 0 := by omega
  obtain ⟨p, q, e, l, e', hp, hq, -, hhp, hhq, hel, he, hc⟩ := hL.exists_loop
  have hqm : L.vertex q = ι (c.map f (proj ⟨1 / 2, m⟩)) := by
    have := H.shrunkDisc_rim f hm0 0
    rw [add_zero, sub_zero, Int.fract_eq_self.2 (by norm_num)] at this
    exact hq.trans this
  refine ⟨q, hqm, ⟨he, hc⟩, fun i a K ha hK => ?_⟩
  have h1 := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [hhq] at ha
  match i with
  | 0 =>
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hK
    filter_upwards [h1] with t ht
    obtain ⟨z, hz, h⟩ := H.exists_shrunkDisc_line f hm0 (t := 1 - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨_, ⟨⟨1 / 2, z⟩, ⟨rfl, hz⟩, rfl⟩, (h.symm.trans
      (hel (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1.symm)⟩
  | 1 =>
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hK
    filter_upwards [h1] with t ht
    refine ⟨_, ⟨⟨1 / 2 + t, m⟩, ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, rfl⟩, ?_⟩
    refine Eq.trans ?_ ((H.shrunkDisc_rim f hm0 (1 - t)).symm.trans
      (hel (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.symm)
    exact congrArg (ι ∘ c.map f) (proj_eq_iff.2 ⟨⟨1, by push_cast; ring⟩, rfl⟩)
  | 2 =>
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hK
    have he' : e' ≠ e := by
      rintro rfl
      have h2 : L.source e' = p := (L.mem_halfEdges p (e', true)).1 (by simp [hhp])
      have h3 : L.source e' = q := (L.mem_halfEdges q (e', true)).1 (by simp [hhq])
      exact H.apply_ne _ f (hqm.symm.trans ((congrArg L.vertex (h3.symm.trans h2)).trans hp))
    have hl' : e' ≠ l := by
      rintro rfl
      simpa [hhq] using L.nodup_halfEdges q
    have h0 : L.edge e' 0 = (ι ∘ c.map f) (proj ⟨1 / 2, m⟩) := (L.edge_zero e').trans
      ((congrArg L.vertex ((L.mem_halfEdges q (e', true)).1 (by simp [hhq]))).trans hqm)
    have hm1 : (m : ℝ) < 1 / 2 := lt_of_le_of_lt (b := 0) (by exact_mod_cast hm0) (by norm_num)
    have hO : (ι ∘ c.map f) '' {x | x.2 < 1 / 2} ∈ 𝓝 (L.edge e' 0) := h0 ▸
      (H.isSurfaceEmbedding.comp (c.isSurfaceEmbedding f)).isOpenMap.image_mem_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds hm1)
    have hev := (continuousOn_graph_edge L e' 0 ⟨le_rfl, zero_le_one⟩).mono_left
      (nhdsWithin_mono _ Ioo_subset_Icc_self) hO
    rw [mem_map, nhdsWithin_Ioo_eq_nhdsGT one_pos] at hev
    filter_upwards [hev, Ioo_mem_nhdsGT one_pos] with t ⟨x, hx, e₁⟩ ht
    have e₁ : ι (c.map f x) = L.edge e' t := e₁
    have hxL : ι (c.map f x) ∈ L.support :=
      e₁ ▸ edge_mem_support L.toGraphData e' (Ioo_subset_Icc_self ht)
    have hxm : ¬ x.2 ≤ m := fun hxm => (hL.eq_or_eq hel ht (i := e')
      (e₁ ▸ (H.mem_shrunkDisc_iff hm0).2 hxm)).elim he' hl'
    have hx1 := H.eq_of_mem_straight Γ hx (support_sdiff_subset (H.isClosed_shrunkDisc f hm0)
      hL.agree.2 ⟨hxL, fun h => hxm ((H.mem_shrunkDisc_iff hm0).1 h)⟩)
    exact ⟨x, ⟨⟨1 / 2, x.2⟩, ⟨rfl, (not_le.1 hxm).le⟩, hx1.symm⟩, e₁⟩
  | 3 =>
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hK
    filter_upwards [h1] with t ht
    exact ⟨_, ⟨⟨1 / 2 - t, m⟩, ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, rfl⟩,
      (H.shrunkDisc_rim f hm0 t).symm.trans (hel t ⟨ht.1.le, by linarith [ht.2]⟩).2.symm⟩
  | i + 4 => simp at hK

omit hm hL [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
/-- A point of the collar after a change of the height. -/
theorem eq_of_fill_eq (H : IsFilling c τ ι h) (g : A → ℝ ≃o ℝ) {p : T} {x : Cylinder}
    (h : fill ι (c.extend fun a => heightMap (g a)) p = ι (c.map f x)) :
    p = ι (c.map f (heightMap (g f).symm x)) := by
  have hι := H.isSurfaceEmbedding.injective
  have key := congrArg (fill ι (c.extend fun a => heightMap (g a).symm)) h
  rw [← comp_apply (f := fill ι _), fill_extend_comp hι] at key
  rw [show (fun a => ⇑(heightMap (g a).symm) ∘ ⇑(heightMap (g a))) = fun _ => id from
    funext fun a => (heightMap (g a)).symm_comp_self, c.extend_id, fill_id hι, id_eq,
    fill_apply hι, c.extend_map] at key
  exact key

omit hL in
/-- **The value of the graph with the small loop moved up** in a box at the leg. -/
theorem hasValue_smallLoop {β : HalfBraiding ((Y f)ᘁ : C)}
    (hL : IsCrossLoop (h f) (5 / 8) (2 ^ m) (⟨_, β⟩ : Center C) B (H.straight Γ).1.toGraphData
      L.toGraphData) {g : A → ℝ ≃o ℝ} {s : ℝ} (hs : ∀ y ∉ Icc s (7 / 16), g f y = y)
    (h₂ : g f (-2) = 3 / 8) (h₁ : g f m = 1 / 8) {L' : ColouredGraph C τ univ}
    (hL' : L'.toGraphData = mapData (fill ι (c.extend fun a => heightMap (g a))) L.toGraphData) :
    HasValue L'.toGraphData (loopBox c ι f) unitSquare [⟨⟨1 / 2, 0⟩, ((Y f)ᘁ, false)⟩,
        ⟨⟨1, 10 / 11⟩, (B, false)⟩, ⟨⟨1 / 2, 1⟩, (Y f, false)⟩, ⟨⟨0, 10 / 11⟩, (B, true)⟩]
      (letterCrossing (⟨_, β⟩ : Center C) (B, false)) := by
  have e₁ : (-3 + (7 / 16 - -3) * (54 / 55) : ℝ) = 3 / 8 := by norm_num
  have e₂ : (-3 + (7 / 16 - -3) * (10 / 11) : ℝ) = 1 / 8 := by norm_num
  have hψ : ∀ x, fill ι (c.extend fun a => heightMap (g a)) ((ι ∘ c.map f) x) =
      (ι ∘ c.map f) (heightMap (g f) x) := fun x =>
    (fill_apply H.isSurfaceEmbedding.injective _ _).trans (congrArg ι (c.extend_map _ f x))
  have hlt : ∀ {x : Cylinder}, x.2 ≤ 7 / 16 → (heightMap (g f).symm x).2 < 1 / 2 := fun hx =>
    (g f).symm_apply_lt.2 (by
      rw [hs _ fun h => by norm_num at h]
      linarith)
  have hback : ∀ {x : Cylinder} {r : ℝ}, heightMap (g f).symm x = proj ⟨1 / 2, r⟩ →
      x = proj ⟨1 / 2, g f r⟩ := fun {x r} e => by
    rw [← (heightMap (g f)).apply_symm_apply x]
    exact congrArg (heightMap (g f)) e
  refine hasValue_crossing_turn (φ := ι ∘ c.map f) (a := -3) (b := 7 / 16) (p := 54 / 55)
    (q := 10 / 11) (H.isSurfaceEmbedding.comp (c.isSurfaceEmbedding f)) L' (by norm_num)
    (fun x hx hxL => ?_) (fun w x hx hw => ?_) ?_ (by norm_num) (by norm_num) (by norm_num) ?_
  · rw [hL', support_mapData] at hxL
    obtain ⟨p, hp, e⟩ := hxL
    rw [H.eq_of_fill_eq g e] at hp
    refine (H.eq_of_mem_smallLoop Γ hm hL (hlt hx.2) hp).imp (fun e => ?_) fun e => ?_
    · exact (hback e).trans (congrArg (fun r => proj ⟨1 / 2, r⟩) ((g f).apply_symm_apply x.2))
    · rw [e₂, ← h₁, ← e]
      exact ((g f).apply_symm_apply x.2).symm
  · rw [e₁, e₂, ← h₁, ← h₂]
    obtain ⟨v, hv⟩ : ι (c.map f x) ∈
        range (mapData (fill ι (c.extend fun a => heightMap (g a))) L.toGraphData).vertex :=
      hL' ▸ ⟨w, hw⟩
    exact (H.eq_of_vertex_smallLoop Γ hm hL (hlt hx.2) (H.eq_of_fill_eq g hv)).imp hback hback
  · rw [e₁, ← h₂, hL']
    exact (H.hasNode_turn Γ hm hL).heightMap (φ := ι ∘ c.map f) hψ
  · rw [e₂, ← h₁, hL']
    exact (H.hasNode_smallLoop Γ hm hL).heightMap (φ := ι ∘ c.map f) hψ

end IsFilling

end RefinedNotions.StringNet
