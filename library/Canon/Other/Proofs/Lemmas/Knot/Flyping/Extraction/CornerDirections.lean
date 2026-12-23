import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CornerParity
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LinkNear

/-!
# The directions at a corner germ

Where a vertical arc ends with a corner germ and the link next to it is at height zero, the arc
sets off along the spoke and the two edges of the link along the two sides: these are the only
directions common to a white and a black triangle of the germ. So the parity next to an over end
needs no further data.

## Main results

* `Canon.Flyping.FrameCells.CornerGerm.exists_directions`
* `Canon.Flyping.FrameCells.CornerGerm.eventually_parity_over_of_height`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Topology

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of a triangle at the level zero of two of its corners is between them if the third is
not at this level. -/
private theorem mem_segment_of_apply_eq_zero {x p q y : E} {μ : E →ᴬ[ℝ] ℝ} (hx : μ x = 0)
    (hp : μ p = 0) (hq : μ q ≠ 0) (hy : μ y = 0) (h : y ∈ convexHull ℝ ({x, p, q} : Set E)) :
    y ∈ segment ℝ x p := by
  rw [show ({x, p, q} : Set E) = insert q {x, p} from by ext; simp; tauto,
    convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, convexJoin_singleton_left,
    Set.mem_iUnion₂] at h
  obtain ⟨z, hz, hyz⟩ := h
  have hμz : μ z = 0 := eq_zero_of_mem_segment hx hp hz
  rw [segment_eq_image'] at hyz
  obtain ⟨θ, -, rfl⟩ := hyz
  simp only [affine_apply_add_smul, affine_contLinear_sub, hμz, zero_sub] at hy
  have hθ : θ = 1 := by
    have : (1 - θ) * μ q = 0 := by linear_combination hy
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hq
  simpa [hθ] using hz

variable [DecidableEq E] {S : FrameCells F E}

/-- Two edges of the cells from one point in one direction are one edge. -/
private theorem pair_eq_of_sub_eq_smul {x u u' : E} (hu : ({x, u} : Finset E) ∈ edges S.triangles)
    (hu' : ({x, u'} : Finset E) ∈ edges S.triangles) {s : ℝ} (hs : 0 < s)
    (h : u' = x + s • (u - x)) : ({x, u} : Finset E) = {x, u'} := by
  by_contra hne
  have hxu : u - x ≠ 0 := fun h0 => by
    have h2 := (mem_edges.1 hu).1
    rw [sub_eq_zero.1 h0] at h2
    simp at h2
  set ε := min (1 / 2) (s / 2) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have h₁ : x + ε • (u - x) ∈ segment ℝ x u := by
    rw [segment_eq_image']
    exact ⟨ε, ⟨hε0.le, (min_le_left _ _).trans (by norm_num)⟩, rfl⟩
  have h₂ : x + ε • (u - x) ∈ segment ℝ x u' := by
    rw [segment_eq_image']
    refine ⟨ε / s, ⟨(div_pos hε0 hs).le, (div_le_one hs).2 ((min_le_right _ _).trans
      (by linarith))⟩, ?_⟩
    simp only [h, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs.ne']
  obtain ⟨hz, -⟩ := mem_of_mem_convexHull_inter (mem_edges.1 hu).1 (mem_edges.1 hu').1 hne
    (S.isEmbedded.edge_inter hu hu' (z := x + ε • (u - x))
      (by rw [coe_pair, convexHull_pair]; exact h₁) (by rw [coe_pair, convexHull_pair]; exact h₂))
  rcases Finset.mem_insert.1 hz with h | h
  · exact hε0.ne' ((smul_eq_zero.1 (add_left_cancel (h.trans (add_zero x).symm))).resolve_right hxu)
  · have : (1 - ε) • (u - x) = 0 := by
      linear_combination (norm := module) -(Finset.mem_singleton.1 h)
    have := (smul_eq_zero.1 this).resolve_right hxu
    linarith [min_le_left (1 / 2 : ℝ) (s / 2)]

/-- **The directions at a corner germ.** -/
theorem CornerGerm.exists_directions (hred : F.IsReduced) {c : C}
    (G : S.CornerGerm (S.axis c 0))
    (hlink : ∀ᶠ z in 𝓝 (S.axis c 0), z ∈ S.linkSet → G.height z = 0) :
    (∃ s : ℝ, 0 < s ∧ S.axis c 1 = S.axis c 0 + s • (G.spoke - S.axis c 0)) ∧
      ∃ b₁ : Bool, ∀ b, ∃ s : ℝ, 0 < s ∧ S.link (c, if b then b₁ else !b₁) 1 =
        S.axis c 0 + s • (G.core b - S.axis c 0) := by
  classical
  generalize hx : S.axis c 0 = x at G hlink ⊢
  have hax : ({x, S.axis c 1} : Finset E) ∈ chainEdges (S.axis c) (S.axisLength c) :=
    mem_image.2 ⟨0, mem_range.2 (S.axisLength_pos c), by simp [hx]⟩
  have hlk : ∀ b, ({x, S.link (c, b) 1} : Finset E) ∈
      chainEdges (S.link (c, b)) (S.linkLength (c, b)) := fun b =>
    mem_image.2 ⟨0, mem_range.2 (S.linkLength_pos _), by simp [S.link_zero, hx]⟩
  have hae : ({x, S.axis c 1} : Finset E) ∈ edges S.triangles := by
    obtain ⟨t, ht⟩ := card_pos.1 ((S.card_white_axis (c, true) _ hax).symm ▸ Nat.one_pos)
    exact mem_edges.2 ⟨card_of_mem_chainEdges (S.axis_injOn c) hax, t,
      S.white_subset _ (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
  -- a direction in white and black triangles
  have hdir : ∀ v : E, v ≠ x → (∀ z ∈ segment ℝ x v, ∃ k, ∃ t ∈ S.white k,
      z ∈ convexHull ℝ (t : Set E)) → (∀ z ∈ segment ℝ x v, ∃ k, ∃ t ∈ S.black k,
      z ∈ convexHull ℝ (t : Set E)) →
      (∃ s : ℝ, 0 < s ∧ v = x + s • (G.spoke - x)) ∨
        ∃ b, ∃ s : ℝ, 0 < s ∧ v = x + s • (G.core b - x) := by
    intro v hv hw hb
    obtain ⟨ε, ⟨hwε, hbε⟩, hε⟩ := ((eventually_nhdsGT_add_smul
      (G.white_iff.and G.black_iff) (v - x)).and
        (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    set y := x + ε • (v - x)
    have hys : y ∈ segment ℝ x v := by
      rw [segment_eq_image']
      exact ⟨ε, ⟨hε.1.le, hε.2.le⟩, rfl⟩
    have hμ : G.plane y = 0 := by
      obtain ⟨b, h | h⟩ := hwε.1 (hw y hys) <;>
        refine ((convex_singleton (0 : ℝ)).affine_preimage
          (G.plane : E →ᵃ[ℝ] ℝ)).convexHull_subset_iff.2
          ?_ h <;>
        rintro z (rfl | rfl | rfl) <;>
        simp [G.plane_self, G.plane_core, G.plane_straight, G.plane_spoke]
    have hbent : ∀ b, G.plane (G.bent b) ≠ 0 := by
      intro b; cases b
      exacts [G.plane_bent_false.ne, G.plane_bent_true.ne']
    have hto : ∀ {q : E}, y ∈ segment ℝ x q → ∃ s : ℝ, 0 < s ∧ v = x + s • (q - x) := by
      intro q hq
      rw [segment_eq_image'] at hq
      obtain ⟨θ, hθ, hθy⟩ := hq
      have hθ0 : θ ≠ 0 := fun h0 => by
        simp only [h0, zero_smul, add_zero, y] at hθy
        exact hv (sub_eq_zero.1 ((smul_eq_zero.1
          (add_left_cancel (hθy.symm.trans (add_zero x).symm))).resolve_left hε.1.ne'))
      refine ⟨θ / ε, div_pos (hθ.1.lt_of_ne hθ0.symm) hε.1, ?_⟩
      simp only [y] at hθy
      rw [div_eq_inv_mul, ← smul_smul, add_left_cancel hθy, smul_smul, inv_mul_cancel₀ hε.1.ne',
        one_smul, add_sub_cancel]
    obtain ⟨b, h | h⟩ := hbε.1 (hb y hys)
    · exact .inr ⟨b, hto
        (mem_segment_of_apply_eq_zero G.plane_self (G.plane_core b) (hbent b) hμ h)⟩
    · refine .inl (hto (mem_segment_of_apply_eq_zero G.plane_self G.plane_spoke (hbent b) hμ ?_))
      rwa [Set.pair_comm G.spoke]
  have hside : ∀ {e : Finset E} {t : Finset E}, e ⊆ t → ∀ {z}, z ∈ convexHull ℝ (e : Set E) →
      z ∈ convexHull ℝ (t : Set E) := fun h z hz => convexHull_mono (coe_subset.2 h) hz
  have hseg : ∀ {v z : E}, z ∈ segment ℝ x v → z ∈ convexHull ℝ (({x, v} : Finset E) : Set E) :=
    fun h => by rwa [coe_pair, convexHull_pair]
  have hne : ∀ b, ({x, S.link (c, b) 1} : Finset E) ≠ {x, S.axis c 1} := by
    intro b heq
    have hw : ∀ b', Relation.EqvGen (fun a b => F.whiteNext a = b) (c, b') (F.under (c, b)) := by
      intro b'
      obtain ⟨r, hr⟩ := card_pos.1 ((S.card_white_axis (c, b') _ hax).symm ▸ Nat.one_pos)
      obtain ⟨hr, hsub⟩ := mem_filter.1 hr
      rcases S.mem_of_mem_link (c, b) _ (hlk b) r (S.white_subset _ hr) (heq ▸ hsub) with h | h
      · exact S.white_apart _ _ r hr h
      · exact absurd h (disjoint_left.1 (S.disjoint_white_black _ _) hr)
    exact (hred (c, false)).2 (by simpa using (hw false).trans _ _ _ (hw true).symm)
  have hnex : ∀ {v}, ({x, v} : Finset E).card = 2 → v ≠ x := fun h e => by simp [e] at h
  have hlinkdir : ∀ b, ∃ b', ∃ s : ℝ, 0 < s ∧ S.link (c, b) 1 = x + s • (G.core b' - x) := by
    intro b
    set v := S.link (c, b) 1
    obtain ⟨t, ht⟩ := card_pos.1 ((S.card_white_link (c, b) _ (hlk b)).symm ▸ Nat.one_pos)
    obtain ⟨t', ht'⟩ := card_pos.1 ((S.card_black_link (c, b) _ (hlk b)).symm ▸ Nat.one_pos)
    rw [mem_filter] at ht ht'
    have hv := hnex (card_of_mem_chainEdges (S.link_injOn _) (hlk b))
    refine (hdir v hv (fun z hz => ⟨_, t, ht.1, hside ht.2 (hseg hz)⟩)
      (fun z hz => ⟨_, t', ht'.1, hside ht'.2 (hseg hz)⟩)).resolve_left fun ⟨s, hs, hvs⟩ => ?_
    obtain ⟨ε, hzero, hε⟩ := ((eventually_nhdsGT_add_smul hlink (v - x)).and
      (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    have h0 := hzero (Set.mem_iUnion.2 ⟨(c, b), Set.mem_biUnion (hlk b) (hseg (by
      rw [segment_eq_image']
      exact ⟨ε, ⟨hε.1.le, hε.2.le⟩, rfl⟩))⟩)
    rw [affine_apply_add_smul, G.height_self, zero_add, hvs, add_sub_cancel_left, map_smul,
      affine_contLinear_sub, G.height_self, sub_zero, smul_eq_mul] at h0
    exact (mul_pos hε.1 (mul_pos hs G.height_spoke)).ne' h0
  choose σ s hs hσ using hlinkdir
  have hsame : ∀ {v v' q : E} {a a' : ℝ}, 0 < a → 0 < a' → v = x + a • (q - x) →
      v' = x + a' • (q - x) → v' = x + (a' / a) • (v - x) := fun {v v' q a a'} ha ha' h h' => by
    rw [h, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ha.ne', h']
  have hle : ∀ b, ({x, S.link (c, b) 1} : Finset E) ∈ edges S.triangles := fun b =>
    S.link_mem_edges (hlk b)
  have hσinj : Function.Injective σ := fun b b' h => by
    have he := pair_eq_of_sub_eq_smul (hle b) (hle b') (div_pos (hs b') (hs b))
      (hsame (hs b) (hs b') (hσ b) (h ▸ hσ b'))
    exact (Prod.mk.inj (S.eq_of_mem_link _ _ _ (hlk b) (he ▸ hlk b'))).2
  have hσsurj : Function.Surjective σ := Finite.injective_iff_surjective.1 hσinj
  refine ⟨(hdir (S.axis c 1) (hnex (mem_edges.1 hae).1) (fun z hz => ?_) fun z hz => ?_
    ).resolve_right ?_, ?_⟩
  · obtain ⟨t, ht⟩ := card_pos.1 ((S.card_white_axis (c, true) _ hax).symm ▸ Nat.one_pos)
    exact ⟨_, t, (mem_filter.1 ht).1, hside (mem_filter.1 ht).2 (hseg hz)⟩
  · obtain ⟨t, ht⟩ := card_pos.1 ((S.card_black_axis (c, true) _ hax).symm ▸ Nat.one_pos)
    exact ⟨_, t, (mem_filter.1 ht).1, hside (mem_filter.1 ht).2 (hseg hz)⟩
  · rintro ⟨b', a, ha, hv⟩
    obtain ⟨b, rfl⟩ := hσsurj b'
    exact hne b (pair_eq_of_sub_eq_smul (hle b) hae (div_pos ha (hs b))
      (hsame (hs b) ha (hσ b) hv))
  obtain ⟨b₁, hb₁⟩ := hσsurj true
  refine ⟨b₁, fun b => ?_⟩
  cases b
  · have : σ (!b₁) = false := by
      rcases Bool.eq_false_or_eq_true (σ (!b₁)) with h | h
      · exact absurd (hσinj (h.trans hb₁.symm)) (by simp)
      · exact h
    simpa [this] using (⟨s _, hs _, hσ (!b₁)⟩ :
      ∃ a : ℝ, 0 < a ∧ S.link (c, !b₁) 1 = x + a • (G.core (σ (!b₁)) - x))
  · simpa [hb₁] using (⟨s _, hs _, hσ b₁⟩ :
      ∃ a : ℝ, 0 < a ∧ S.link (c, b₁) 1 = x + a • (G.core (σ b₁) - x))

/-- **The parity next to an over end with a germ.** -/
theorem CornerGerm.eventually_parity_over_of_height (hred : F.IsReduced) {c : C}
    (G : S.CornerGerm (S.axis c 0))
    (hlink : ∀ᶠ z in 𝓝 (S.axis c 0), z ∈ S.linkSet → G.height z = 0) :
    ∀ᶠ z in 𝓝 (S.axis c 0), G.height z ≤ 0 → z ∉ S.linkSet → S.parity z = 0 := by
  obtain ⟨hws, b₁, hvs⟩ := G.exists_directions hred hlink
  exact G.eventually_parity_over hws b₁ hvs

end Canon.Flyping.FrameCells
