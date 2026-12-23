/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Shrink.OctagonShrink
import Canon.Lemmas.NormalSurfaces.Shrink.TubeStart

/-!
# Both sides of the start at an edge shrink

The state round an edge with two vertices has connected sides.  Colouring the two points beside
the middle by short fills makes it open, so it shrinks to corner zones.  On the other side the
middle is a short gap, and filling it leaves the corners at the two vertices alone.

## Main results

* `NormalSurfaces.IsTubeEdge.conn_dual_start`: the other side is joined in each tetrahedron.
* `NormalSurfaces.exists_fills_of_vertex_ne`: both sides shrink to corner zones by fills.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing NormalSurface Metric

namespace NormalSurfaces

namespace IsTubeEdge

variable {τ : Type} {g : TetrahedralGluing τ} {t : τ} {a b d d' : Fin 4}
  (H : IsTubeEdge g t a b d d')

/-- A point strictly between the next but one. -/
theorem eq_point_of_strictBetween {i j k : Fin 5} (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) {z : Point 3} (h : Point.StrictBetween (H.point i) z (H.point k)) :
    z = H.point j := by
  obtain ⟨-, hib, hi⟩ := H.point_apply i
  obtain ⟨-, hkb, hk⟩ := H.point_apply k
  obtain ⟨hz, hlo, hhi⟩ := (Point.strictBetween_iff_of_lt H.nodup.1
    (fun c hca hcb => ⟨hi c hca hcb, hk c hca hcb⟩) (by rw [hib, hkb]; omega)).1 h
  refine Point.eq_of_edge H.nodup.1 hz (H.point_apply j).2.2 ?_
  rw [(H.point_apply j).2.1]
  omega

/-- Three successive points. -/
theorem strictBetween_succ {i j k : Fin 5} (hij : i.val + 1 = j.val) (hjk : j.val + 1 = k.val) :
    Point.StrictBetween (H.point i) (H.point j) (H.point k) := by
  refine ⟨a, b, H.nodup.1, fun c hca hcb => ⟨(H.point_apply i).2.2 c hca hcb,
    (H.point_apply j).2.2 c hca hcb, (H.point_apply k).2.2 c hca hcb⟩, ?_, ?_⟩ <;>
    simp only [(H.point_apply _).2.1] <;> omega

/-- The coloured points of the start, written out. -/
theorem mem_start {s : τ} {x : Point 3} :
    x ∈ H.start.pts s ↔ x ∈ weightPoints g H.ends 4 s ∨ x ∈ pointClass g (t, H.point 2) s := by
  rw [H.pts_start]
  exact H.mem_bornState

/-- The point next to the first end has weight three at the first vertex, and the point next to
the second end at the second. -/
theorem point_weights :
    H.point 1 ∈ weightPoints g {g.vertex t a} 3 t ∧
      H.point 3 ∈ weightPoints g {g.vertex t b} 3 t :=
  ⟨⟨a, (H.point_apply 1).1.trans rfl, rfl⟩, ⟨b, (H.point_apply 3).2.1.trans rfl, rfl⟩⟩

include H in
/-- No point has weight three at both vertices. -/
theorem notMem_weightPoints_three {s : τ} {x : Point 3}
    (h : x ∈ weightPoints g {g.vertex t a} 3 s) : x ∉ weightPoints g {g.vertex t b} 3 s := by
  rintro ⟨e, he, hw⟩
  obtain ⟨c, hc, hv⟩ := h
  have hce : c ≠ e := fun h => H.vertex_ne (by rw [← show g.vertex s c = g.vertex t a from hv, h,
    show g.vertex s e = g.vertex t b from hw])
  have hsum : x.1 c + x.1 e ≤ 4 := (Finset.sum_pair hce).symm.trans_le
    ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq x.2.1)
  omega

/-- An enclosed point next to the first end. -/
theorem eq_of_isEnclosed {f : τ × Fin 4} {x : Point 3} (h : H.IsEnclosed f x)
    (hx : x ∈ weightPoints g {g.vertex t a} 3 f.1) :
    (f = (t, d) ∧ x = H.point 1) ∨
      (f = g.partner (t, d) ∧ x = (H.point 1).map (g.vertexMap (t, d))) := by
  rcases h with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd H.point_weights.2 (H.notMem_weightPoints_three hx)
  · exact absurd ((isGlueInvariant_weightPoints {g.vertex t b} (by norm_num) (t, d') _
      (H.onFace_point 3).2).1 H.point_weights.2) (H.notMem_weightPoints_three hx)

/-- A point next to an end is not carried to itself. -/
theorem map_point_ne {e e' : Fin 4} (he : e = d ∨ e = d') (hs : g.partner (t, e) = (t, e'))
    {j : Fin 5} (hj : j = 1 ∨ j = 3) :
    (H.point j).map (g.vertexMap (t, e)) ≠ H.point j := by
  intro h
  set σ := g.vertexMap (t, e) with hσ
  have hw : ∀ c, (H.point j).1 (σ c) = (H.point j).1 c := fun c => by
    conv_lhs => rw [← h]
    exact Point.map_apply σ _ c
  have hends : ∀ c, (H.point j).1 c ≠ 0 → c = a ∨ c = b := fun c hc => by
    by_contra hn
    rw [not_or] at hn
    exact hc ((H.point_apply j).2.2 c hn.1 hn.2)
  have hja : (H.point j).1 a ≠ (H.point j).1 b := by
    rw [(H.point_apply j).1, (H.point_apply j).2.1]
    rcases hj with rfl | rfl <;> decide
  have hpos : (H.point j).1 a ≠ 0 ∧ (H.point j).1 b ≠ 0 := by
    rw [(H.point_apply j).1, (H.point_apply j).2.1]
    rcases hj with rfl | rfl <;> decide
  have hfixa : σ a = a := (hends (σ a) (by rw [hw]; exact hpos.1)).resolve_right fun h' =>
    hja (by rw [← hw a, h'])
  have hfixb : σ b = b := (hends (σ b) (by rw [hw]; exact hpos.2)).resolve_left fun h' =>
    hja (by rw [← hw b, h'])
  have he' : e' = σ e := ((g.vertexMap_self (t, e)).trans (congrArg Prod.snd hs)).symm
  obtain ⟨hab, had, had', hbd, hbd', hdd⟩ := H.nodup
  have hne : e' ≠ a ∧ e' ≠ b := by
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · have := σ.injective (hfixa.trans (h'.symm.trans he'))
      rcases he with rfl | rfl
      exacts [had this, had' this]
    · have := σ.injective (hfixb.trans (h'.symm.trans he'))
      rcases he with rfl | rfl
      exacts [hbd this, hbd' this]
  have hcases : e' = d ∨ e' = d' :=
    (by decide : ∀ a b d d' x : Fin 4, a ≠ b → a ≠ d → a ≠ d' → b ≠ d → b ≠ d' → d ≠ d' →
      x ≠ a → x ≠ b → x = d ∨ x = d') a b d d' e' hab had had' hbd hbd' hdd hne.1 hne.2
  rcases he with rfl | rfl <;> rcases hcases with rfl | rfl
  · exact g.partner_ne _ hs
  · exact H.unfolded ⟨hs, hfixa, hfixb⟩
  · refine H.unfolded ?_
    have hback : g.partner (t, e') = (t, e) := by rw [← hs, g.partner_partner]
    have hinv : g.vertexMap (t, e') = σ⁻¹ := by rw [← hs, g.vertexMap_partner]
    refine ⟨hback, ?_, ?_⟩ <;> rw [hinv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    exacts [hfixa.symm, hfixb.symm]
  · exact g.partner_ne _ hs

/-- In a tetrahedron a point is enclosed in one face at most. -/
theorem face_eq_of_isEnclosed {s : τ} {c c' : Fin 4} {x : Point 3} (h : H.IsEnclosed (s, c) x)
    (h' : H.IsEnclosed (s, c') x) : c = c' := by
  have hmap : ∀ {e : Fin 4}, e = d ∨ e = d' → ∀ {j : Fin 5}, j = 1 ∨ j = 3 → ∀ {c c' : Fin 4},
      (s, c) = (t, e) → x = H.point j → (s, c') = g.partner (t, e) →
      x = (H.point j).map (g.vertexMap (t, e)) → False := by
    intro e he j hj c c' hc hx hc' hx'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    exact H.map_point_ne he hc'.symm hj (hx'.symm.trans hx)
  have hmix : ∀ {f f' : τ × Fin 4}, f.1 = s → f'.1 = s →
      x ∈ weightPoints g {g.vertex t a} 3 f.1 → x ∈ weightPoints g {g.vertex t b} 3 f'.1 →
      False := fun hf hf' hxa hxb => H.notMem_weightPoints_three (hf ▸ hxa) (hf' ▸ hxb)
  have hua := H.point_weights.1
  have hub := H.point_weights.2
  have hua' := (isGlueInvariant_weightPoints {g.vertex t a} (by norm_num) (t, d) _
    (H.onFace_point 1).1).1 hua
  have hub' := (isGlueInvariant_weightPoints {g.vertex t b} (by norm_num) (t, d') _
    (H.onFace_point 3).2).1 hub
  have l : ∀ {u v : τ × Fin 4}, u = v → v.1 = u.1 := fun e => e ▸ rfl
  rcases h with ⟨e, hx⟩ | ⟨e, hx⟩ | ⟨e, hx⟩ | ⟨e, hx⟩ <;>
    rcases h' with ⟨e', hx'⟩ | ⟨e', hx'⟩ | ⟨e', hx'⟩ | ⟨e', hx'⟩
  · exact congrArg Prod.snd (e.trans e'.symm)
  · exact (hmap (Or.inl rfl) (Or.inl rfl) e hx e' hx').elim
  · exact (hmix (l e) (l e') (hx ▸ hua) (hx' ▸ hub)).elim
  · exact (hmix (l e) (l e') (hx ▸ hua) (hx' ▸ hub')).elim
  · exact (hmap (Or.inl rfl) (Or.inl rfl) e' hx' e hx).elim
  · exact congrArg Prod.snd (e.trans e'.symm)
  · exact (hmix (l e) (l e') (hx ▸ hua') (hx' ▸ hub)).elim
  · exact (hmix (l e) (l e') (hx ▸ hua') (hx' ▸ hub')).elim
  · exact (hmix (l e') (l e) (hx' ▸ hua) (hx ▸ hub)).elim
  · exact (hmix (l e') (l e) (hx' ▸ hua') (hx ▸ hub)).elim
  · exact congrArg Prod.snd (e.trans e'.symm)
  · exact (hmap (Or.inr rfl) (Or.inr rfl) e hx e' hx').elim
  · exact (hmix (l e') (l e) (hx' ▸ hua) (hx ▸ hub')).elim
  · exact (hmix (l e') (l e) (hx' ▸ hua') (hx ▸ hub')).elim
  · exact (hmap (Or.inr rfl) (Or.inr rfl) e' hx' e hx).elim
  · exact congrArg Prod.snd (e.trans e'.symm)

/-- The middle of an edge is uncoloured and not enclosed unless one of its ends alone is at the
first vertex. -/
theorem middle_free {s : τ} {i j : Fin 4} (hij : i ≠ j)
    (hcol : g.vertex s i = g.vertex t a ↔ g.vertex s j = g.vertex t a) {x : Point 3}
    (hx : x.OnEdge i j) (hxj : x.1 j = 2) :
    x ∉ H.start.pts s ∧ ∀ c, ¬ H.IsEnclosed (s, c) x := by
  have hxi : x.1 i = 2 := by have := hx.add_eq hij; omega
  have hat : ∀ {k}, 0 < k → ∀ e, x.1 e = k → (e = i ∨ e = j) ∧ k = 2 := fun {k} hk e he => by
    have : e = i ∨ e = j := by
      by_contra hn
      rw [not_or] at hn
      have := hx e hn.1 hn.2
      omega
    exact ⟨this, by rcases this with rfl | rfl <;> omega⟩
  refine ⟨fun h => ?_, fun c h => ?_⟩
  · rcases H.mem_start.1 h with ⟨e, he, -⟩ | h
    · exact absurd (hat (by norm_num) e he).2 (by decide)
    · obtain ⟨⟨e, he, hv⟩, ⟨e', he', hw⟩, -⟩ := H.middle_weights h
      have hv' : g.vertex s e = g.vertex t a := hv
      have hw' : g.vertex s e' = g.vertex t b := hw
      refine H.vertex_ne (Eq.trans ?_ hw')
      rcases (hat (by norm_num) e he).1 with rfl | rfl <;>
        rcases (hat (by norm_num) e' he').1 with rfl | rfl
      exacts [hv'.symm, (hcol.1 hv').symm, (hcol.2 hv').symm, hv'.symm]
  · have hinv := fun (u : Fin 4) (k : Fin 5) (hk : (H.point k).OnFace u) =>
      isGlueInvariant_weightPoints (g := g) (N := 3) {g.vertex t a, g.vertex t b} (k := 3)
        (by norm_num) (t, u) _ hk
    have hua : H.point 1 ∈ weightPoints g {g.vertex t a, g.vertex t b} 3 t :=
      ⟨a, (H.point_apply 1).1.trans rfl, Or.inl rfl⟩
    have hub : H.point 3 ∈ weightPoints g {g.vertex t a, g.vertex t b} 3 t :=
      ⟨b, (H.point_apply 3).2.1.trans rfl, Or.inr rfl⟩
    obtain ⟨e, he, -⟩ : x ∈ weightPoints g {g.vertex t a, g.vertex t b} 3 s := by
      rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
        rw [show s = _ from congrArg Prod.fst e]
      exacts [hua, (hinv d 1 (H.onFace_point 1).1).1 hua, hub,
        (hinv d' 3 (H.onFace_point 3).2).1 hub]
    exact absurd (hat (by norm_num) e he).2 (by decide)

/-- **Each tetrahedron has one component of the other side.** -/
theorem conn_dual_start {s : τ} {x y : Point 3} (hx : x ∉ H.start.pts s)
    (hy : y ∉ H.start.pts s) : H.start.dual.Conn s x y := by
  classical
  let col : Fin 4 → Bool := fun c => decide (g.vertex s c = g.vertex t a)
  let Good : Fin 4 → Point 3 → Prop := fun c z =>
    z.OnFace c ∧ z ∉ H.start.pts s ∧ ¬ H.IsEnclosed (s, c) z
  have hrel : ∀ {c z w}, Good c z → Good c w → H.start.dual.Conn s z w := fun {c z w} hz hw =>
    State.conn_of_rel (a := c) _ (H.dual_rel_start hz.1 hw.1 hz.2.1 hw.2.1 hz.2.2 hw.2.2)
  -- each face has a middle of an edge with ends on one side
  have hcore : ∀ c, ∃ z, Good c z := fun c => by
    obtain ⟨i, j, hij, hci, hcj, hcol⟩ := (by decide : ∀ (col : Fin 4 → Bool) (c : Fin 4),
      ∃ i j, i ≠ j ∧ c ≠ i ∧ c ≠ j ∧ col i = col j) col c
    obtain ⟨z, hz, hzj⟩ := Point.exists_onEdge (N := 3) hij (show 2 ≤ 3 + 1 by norm_num)
    obtain ⟨h, h'⟩ := H.middle_free hij (decide_eq_decide.1 hcol) hz hzj
    exact ⟨z, hz.onFace hci hcj, h, h' c⟩
  choose core hcore using hcore
  let G : Fin 4 → Fin 4 → Prop := fun c c' => H.start.dual.Conn s (core c) (core c')
  have htr : ∀ {i j k}, G i j → G j k → G i k := fun h h' => State.Conn.trans h h'
  have hsy : ∀ {i j}, G i j → G j i := fun h => h.symm
  have shared : ∀ {c c'} {z : Point 3}, Good c z → Good c' z → G c c' := fun hz hz' =>
    (hrel (hcore _) hz).trans (hrel hz' (hcore _))
  have same : ∀ {i j c c'}, i ≠ j → c ≠ i → c ≠ j → c' ≠ i → c' ≠ j → col i = col j → G c c' := by
    intro i j c c' hij hci hcj hci' hcj' hcol
    obtain ⟨z, hz, hzj⟩ := Point.exists_onEdge (N := 3) hij (show 2 ≤ 3 + 1 by norm_num)
    obtain ⟨h, h'⟩ := H.middle_free hij (decide_eq_decide.1 hcol) hz hzj
    exact shared ⟨hz.onFace hci hcj, h, h' c⟩ ⟨hz.onFace hci' hcj', h, h' c'⟩
  -- of three edges one has a point at the first vertex that no chord encloses
  have linker : ∀ {i j}, i ≠ j → col i ≠ col j → ∃ z : Point 3, z.OnEdge i j ∧ z.1 i ≠ 0 ∧
      z.1 j ≠ 0 ∧ z ∈ weightPoints g {g.vertex t a} 3 s ∧ z ∉ H.start.pts s := by
    intro i j hij hcol
    have key : ∀ {i j : Fin 4}, i ≠ j → col i = true → ∃ z : Point 3, z.OnEdge i j ∧ z.1 i ≠ 0 ∧
        z.1 j ≠ 0 ∧ z ∈ weightPoints g {g.vertex t a} 3 s ∧ z ∉ H.start.pts s := by
      intro i j hij hi
      obtain ⟨z, hz, hzj⟩ := Point.exists_onEdge (N := 3) hij (show 1 ≤ 3 + 1 by norm_num)
      have := hz.add_eq hij
      refine ⟨z, hz, by omega, by omega, ⟨i, by omega, of_decide_eq_true hi⟩, fun h => ?_⟩
      have := H.notMem_of_odd (V := H.ends) (s := s) (x := z) (c := j) (by omega)
      exact (H.mem_start.1 h).elim this.2 this.1
    rcases Bool.eq_false_or_eq_true (col i) with hi | hi
    · exact key hij hi
    · obtain ⟨z, hz, h1, h2, h3⟩ := key hij.symm (i := j) (by
        cases hj : col j
        · exact absurd (hi.trans hj.symm) hcol
        · rfl)
      exact ⟨z, hz.symm, h2, h1, h3⟩
  have enclosed : ∀ {c z}, z ∈ weightPoints g {g.vertex t a} 3 s → H.IsEnclosed (s, c) z →
      z = H.point 1 ∧ s = t ∨
        z = (H.point 1).map (g.vertexMap (t, d)) ∧ s = (g.partner (t, d)).1 := by
    intro c z hz h
    rcases H.eq_of_isEnclosed h hz with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact Or.inl ⟨rfl, congrArg Prod.fst e⟩
    · exact Or.inr ⟨rfl, congrArg Prod.fst e⟩
  have hG : ∀ c c', G c c' := by
    intro c c'
    rcases eq_or_ne c c' with rfl | hcc
    · exact H.start.dual.conn_refl (hcore c).2.1
    obtain ⟨p, q, hpq, hpc, hpc', hqc, hqc'⟩ := (by decide : ∀ c c' : Fin 4, c ≠ c' →
      ∃ p q, p ≠ q ∧ p ≠ c ∧ p ≠ c' ∧ q ≠ c ∧ q ≠ c') c c' hcc
    have one : ∀ {p q}, p ≠ q → p ≠ c → p ≠ c' → q ≠ c → q ≠ c' → col c = col c' →
        col p = col c → G c c' := fun {p q} hpq hpc hpc' hqc hqc' h1 h2 =>
      htr (same (i := c') (j := p) hpc'.symm hcc hpc.symm hqc' hpq.symm (h1.symm.trans h2.symm))
        (same (i := c) (j := p) hpc.symm hqc hpq.symm hcc.symm hpc'.symm h2.symm)
    have two : ∀ {p q}, p ≠ q → p ≠ c → p ≠ c' → q ≠ c → q ≠ c' → col c ≠ col c' →
        col p = col c → col q = col c' → G c c' := by
      intro p q hpq hpc hpc' hqc hqc' h1 h2 h3
      have g1 : G c' q := same (i := c) (j := p) hpc.symm hcc.symm hpc'.symm hqc hpq.symm h2.symm
      have g2 : G c p := same (i := c') (j := q) hqc'.symm hcc hqc.symm hpc' hpq h3.symm
      obtain ⟨z₁, hz₁, hp₁, hq₁, hw₁, hX₁⟩ := linker hpq (by rw [h2, h3]; exact h1)
      obtain ⟨z₂, hz₂, hp₂, hc₂, hw₂, hX₂⟩ := linker hpc' (by rw [h2]; exact h1)
      obtain ⟨z₃, hz₃, hc₃, hq₃, hw₃, hX₃⟩ := linker hqc.symm (by rw [h3]; exact h1)
      by_cases f₁ : ∀ e, ¬ H.IsEnclosed (s, e) z₁
      · exact shared ⟨hz₁.onFace hpc.symm hqc.symm, hX₁, f₁ c⟩
          ⟨hz₁.onFace hpc'.symm hqc'.symm, hX₁, f₁ c'⟩
      by_cases f₂ : ∀ e, ¬ H.IsEnclosed (s, e) z₂
      · exact htr (shared ⟨hz₂.onFace hpc.symm hcc, hX₂, f₂ c⟩
          ⟨hz₂.onFace hpq.symm hqc', hX₂, f₂ q⟩) (hsy g1)
      by_cases f₃ : ∀ e, ¬ H.IsEnclosed (s, e) z₃
      · exact htr g2 (hsy (shared ⟨hz₃.onFace hcc.symm hqc'.symm, hX₃, f₃ c'⟩
          ⟨hz₃.onFace hpc hpq, hX₃, f₃ p⟩))
      exfalso
      simp only [not_forall, not_not] at f₁ f₂ f₃
      obtain ⟨_, f₁⟩ := f₁
      obtain ⟨_, f₂⟩ := f₂
      obtain ⟨_, f₃⟩ := f₃
      have h12 : z₁ ≠ z₂ := fun e => hq₁ (by rw [e]; exact hz₂ q hpq.symm hqc')
      have h13 : z₁ ≠ z₃ := fun e => hp₁ (by rw [e]; exact hz₃ p hpc hpq)
      have h23 : z₂ ≠ z₃ := fun e => hp₂ (by rw [e]; exact hz₃ p hpc hpq)
      rcases enclosed hw₁ f₁ with ⟨e₁, -⟩ | ⟨e₁, -⟩ <;>
        rcases enclosed hw₂ f₂ with ⟨e₂, -⟩ | ⟨e₂, -⟩ <;>
        rcases enclosed hw₃ f₃ with ⟨e₃, -⟩ | ⟨e₃, -⟩
      all_goals first
        | exact h12 (e₁.trans e₂.symm)
        | exact h13 (e₁.trans e₃.symm)
        | exact h23 (e₂.trans e₃.symm)
    by_cases hpqc : col p = col q
    · exact same (i := p) (j := q) hpq hpc.symm hqc.symm hpc'.symm hqc'.symm hpqc
    by_cases hc : col c = col c'
    · by_cases hp : col p = col c
      · exact one hpq hpc hpc' hqc hqc' hc hp
      · refine one hpq.symm hqc hqc' hpc hpc' hc ?_
        revert hpqc hp
        cases col p <;> cases col q <;> cases col c <;> simp
    · by_cases hp : col p = col c
      · refine two hpq hpc hpc' hqc hqc' hc hp ?_
        revert hpqc hp hc
        cases col p <;> cases col q <;> cases col c <;> cases col c' <;> simp
      · refine two hpq.symm hqc hqc' hpc hpc' hc ?_ ?_ <;>
          (revert hpqc hp hc
           cases col p <;> cases col q <;> cases col c <;> cases col c' <;> simp)
  have hface : ∀ {z : Point 3}, z ∉ H.start.pts s → ∃ c, Good c z := fun {z} hz => by
    obtain ⟨i, j, hij⟩ := z.2.2
    obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := (by decide : ∀ i j : Fin 4,
      ∃ k l, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j) i j
    by_cases h : H.IsEnclosed (s, k) z
    · exact ⟨l, hij l hli hlj, hz, fun h' => hkl (H.face_eq_of_isEnclosed h h')⟩
    · exact ⟨k, hij k hki hkj, hz, h⟩
  obtain ⟨c, hc⟩ := hface hx
  obtain ⟨c', hc'⟩ := hface hy
  exact (hrel hc (hcore c)).trans ((hG c c').trans (hrel (hcore c') hc'))

/-- The two ends and the middle are joined in the tetrahedron. -/
theorem conn_start :
    H.start.Conn t (H.point 0) (H.point 2) ∧ H.start.Conn t (H.point 2) (H.point 4) :=
  ⟨H.start.conn_of_rel H.rel_start_ends.1, H.start.conn_of_rel H.rel_start_ends.2⟩

/-- Every coloured point is linked to the middle. -/
theorem linked_start {s : τ} {x : Point 3} (hx : x ∈ H.start.pts s) :
    H.start.Linked (t, H.point 2) (s, x) := by
  have hclass : ∀ {p : Point 3} {s : τ} {x : Point 3}, x ∈ pointClass g (t, p) s →
      H.start.Linked (t, p) (s, x) := fun h =>
    Relation.EqvGen.mono (fun _ _ e => Or.inr e) _ _ h
  rcases H.mem_start.1 hx with ⟨c, hc, hv⟩ | h
  · obtain ⟨h0, h4⟩ : H.point 0 = Point.corner 3 a ∧ H.point 4 = Point.corner 3 b :=
      ⟨Point.eq_corner (H.point_apply 0).1, Point.eq_corner (H.point_apply 4).2.1⟩
    rw [Point.eq_corner (N := 3) hc]
    rcases hv with hv | hv
    · refine Relation.EqvGen.trans _ (t, H.point 0) _
        (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, H.conn_start.1.symm⟩)) ?_
      rw [h0]
      exact hclass (corner_mem_pointClass hv)
    · refine Relation.EqvGen.trans _ (t, H.point 4) _
        (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, H.conn_start.2⟩)) ?_
      rw [h4]
      exact hclass (corner_mem_pointClass hv)
  · exact hclass h

/-- **The side of the edge is connected.** -/
theorem isConnected_start : H.start.IsConnected := fun _ _ hx hy =>
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (H.linked_start hx)) (H.linked_start hy)

/-- The points next to the ends are uncoloured. -/
theorem notMem_start_point {j : Fin 5} (hj : j = 1 ∨ j = 3) : H.point j ∉ H.start.pts t := by
  rw [H.pts_start]
  exact H.notMem_bornState_point hj t

/-- **The other side is connected.** -/
theorem isConnected_dual_start [ConnectedSpace g.space] : H.start.dual.IsConnected := by
  have hall : ∀ s x, x ∉ H.start.pts s → H.start.dual.Linked (t, H.point 1) (s, x) := fun s =>
    NormalSurfaces.forall_of_connectedSpace (g := g) (t₀ := t)
      (P := fun s => ∀ x, x ∉ H.start.pts s → H.start.dual.Linked (t, H.point 1) (s, x))
      (fun x hx => Relation.EqvGen.rel _ _
        (Or.inl ⟨rfl, H.conn_dual_start (H.notMem_start_point (Or.inl rfl)) hx⟩))
      (fun s c hs x hx => by
        obtain ⟨i, j, hij, hci, hcj, hcol⟩ := (by decide : ∀ (col : Fin 4 → Bool) (c : Fin 4),
          ∃ i j, i ≠ j ∧ c ≠ i ∧ c ≠ j ∧ col i = col j)
            (fun e => open scoped Classical in decide (g.vertex s e = g.vertex t a)) c
        obtain ⟨z, hz, hzj⟩ := Point.exists_onEdge (N := 3) hij (show 2 ≤ 3 + 1 by norm_num)
        have hzX := (H.middle_free hij (decide_eq_decide.1 hcol) hz hzj).1
        have hzc := hz.onFace hci hcj
        refine Relation.EqvGen.trans _ _ _ (hs z hzX) (Relation.EqvGen.trans _
          ((g.partner (s, c)).1, z.map (g.vertexMap (s, c))) _
          (Relation.EqvGen.rel _ _ (Or.inr ⟨c, hzc, rfl⟩))
          (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, H.conn_dual_start
            (fun e => hzX ((H.start.mem_map (s, c) z hzc).2 e)) hx⟩))) ) s
  exact fun x y hx hy => Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (hall x.1 x.2 hx)) (hall y.1 y.2 hy)

/-- The gap next to the first end is short. -/
theorem isShort_first : H.start.IsShort t (H.point 0) (H.point 2) := by
  refine ⟨⟨H.conn_start.1.1, H.conn_start.1.2.1, ⟨_, H.strictBetween_succ (j := 1) rfl rfl⟩,
    fun z hz => ?_⟩, H.conn_start.1⟩
  rw [H.eq_point_of_strictBetween (j := 1) rfl rfl hz]
  exact H.notMem_start_point (Or.inl rfl)

/-- The state with the point next to the first end coloured. -/
def firstFill : State g 3 :=
  H.start.fillGap t (H.point 0) (H.point 2)

/-- Its coloured points. -/
theorem mem_firstFill {s : τ} {x : Point 3} :
    x ∈ H.firstFill.pts s ↔ x ∈ H.start.pts s ∨ x ∈ pointClass g (t, H.point 1) s := by
  rw [firstFill]
  unfold State.fillGap
  rw [State.mem_fill_pts]
  refine or_congr_right ?_
  simp only [gapPoints, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨z, hz, hx⟩ => H.eq_point_of_strictBetween (j := 1) rfl rfl hz ▸ hx,
    fun hx => ⟨_, H.strictBetween_succ (j := 1) rfl rfl, hx⟩⟩

/-- The gap next to the second end is then short. -/
theorem isShort_second : H.firstFill.IsShort t (H.point 2) (H.point 4) := by
  have hle : H.start ≤ H.firstFill := H.start.le_fill _
  have hc := H.conn_start.2.mono hle
  refine ⟨⟨hc.1, hc.2.1, ⟨_, H.strictBetween_succ (j := 3) rfl rfl⟩, fun z hz => ?_⟩, hc⟩
  rw [H.eq_point_of_strictBetween (j := 3) rfl rfl hz, H.mem_firstFill]
  rintro (h | h)
  · exact H.notMem_start_point (Or.inr rfl) h
  · exact H.notMem_weightPoints_three (((isGlueInvariant_weightPoints {g.vertex t a}
      (by norm_num)).mem_iff_of_mem_pointClass h).2 H.point_weights.1) H.point_weights.2

/-- The first fill is connected. -/
theorem isConnected_firstFill : H.firstFill.IsConnected := by
  have hle : H.start ≤ H.firstFill := H.start.le_fill _
  have hlink : ∀ {s : τ} {x : Point 3}, x ∈ H.firstFill.pts s →
      H.firstFill.Linked (t, H.point 2) (s, x) := by
    intro s x hx
    have hmono : ∀ {u w : τ × Point 3}, H.start.Linked u w → H.firstFill.Linked u w := fun h =>
      Relation.EqvGen.mono (fun _ _ e => e.imp (fun e => ⟨e.1, e.2.mono hle⟩) id) _ _ h
    rcases H.mem_firstFill.1 hx with h | h
    · exact hmono (H.linked_start h)
    · refine Relation.EqvGen.trans _ (t, H.point 1) _ (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, ?_⟩))
        (Relation.EqvGen.mono (fun _ _ e => Or.inr e) _ _ h)
      exact (H.conn_start.1.mono hle).symm.trans (State.conn_of_adj _ (H.adj_point rfl)
        (hle.1 t H.conn_start.1.1) (H.mem_firstFill.2 (Or.inr (mem_pointClass_self _))))
  exact fun x y hx hy => Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (hlink hx)) (hlink hy)

/-- The first end is central. -/
theorem isCentral_firstFill : H.firstFill.IsCentral t (H.point 0) := by
  have hle : H.start ≤ H.firstFill := H.start.le_fill _
  refine ⟨hle.1 t H.conn_start.1.1, fun c => ?_⟩
  rcases eq_or_ne c a with rfl | hca
  · exact ⟨H.point 4, (H.conn_start.1.trans H.conn_start.2).mono hle, (H.point_apply 4).1⟩
  · refine ⟨H.point 0, H.firstFill.conn_refl (hle.1 t H.conn_start.1.1), ?_⟩
    rcases eq_or_ne c b with rfl | hcb
    · exact (H.point_apply 0).2.1
    · exact (H.point_apply 0).2.2 c hca hcb

/-- **With both points next to the ends coloured the state is open.** -/
theorem isOpen_secondFill : (H.firstFill.fillGap t (H.point 2) (H.point 4)).IsOpen := by
  set R := H.firstFill.fillGap t (H.point 2) (H.point 4)
  have hmem : ∀ {s : τ} {x : Point 3}, x ∈ R.pts s ↔
      x ∈ weightPoints g H.ends 4 s ∨ x ∈ pointClass g (t, H.point 2) s ∨
        x ∈ pointClass g (t, H.point 1) s ∨ x ∈ pointClass g (t, H.point 3) s := fun {s x} => by
    simp only [R]
    unfold State.fillGap
    rw [State.mem_fill_pts, H.mem_firstFill, H.mem_start, or_assoc, or_assoc]
    refine or_congr_right (or_congr_right (or_congr_right ?_))
    simp only [gapPoints, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨z, hz, hx⟩ => H.eq_point_of_strictBetween (j := 3) rfl rfl hz ▸ hx,
      fun hx => ⟨_, H.strictBetween_succ (j := 3) rfl rfl, hx⟩⟩
  have hedge : ∀ j : Fin 5, H.point j ∈ R.pts t := by
    intro j
    fin_cases j
    · exact hmem.2 (Or.inl ⟨a, (H.point_apply 0).1, Or.inl rfl⟩)
    · exact hmem.2 (Or.inr (Or.inr (Or.inl (mem_pointClass_self (t, H.point 1)))))
    · exact hmem.2 (Or.inr (Or.inl (mem_pointClass_self (t, H.point 2))))
    · exact hmem.2 (Or.inr (Or.inr (Or.inr (mem_pointClass_self (t, H.point 3)))))
    · exact hmem.2 (Or.inl ⟨b, (H.point_apply 4).2.1, Or.inr rfl⟩)
  intro s p q r hpr hb hq
  obtain ⟨i, j, hij, h0, hle, hle'⟩ := hb
  have hp : p ∉ R.pts s := hpr.1
  have hr : r ∉ R.pts s := hpr.2.1
  have hq0 : ∀ c, c ≠ i → c ≠ j → q.1 c = 0 := fun c h h' => (h0 c h h').2.1
  rcases hmem.1 hq with ⟨c, hc, hv⟩ | hclass
  · have h1 := Point.weight_add hij hq0
    have h2 := Point.weight_add hij fun c h h' => (h0 c h h').1
    have h3 := Point.weight_add hij fun c h h' => (h0 c h h').2.2
    rcases eq_or_ne c j with rfl | hcj
    · exact hr (hmem.2 (Or.inl ⟨c, by omega, hv⟩))
    rcases eq_or_ne c i with rfl | hci
    · exact hp (hmem.2 (Or.inl ⟨c, by omega, hv⟩))
    · have := hq0 c hci hcj
      omega
  obtain ⟨k, hk, hqk⟩ : ∃ k : Fin 5, (k = 1 ∨ k = 2 ∨ k = 3) ∧
      q ∈ pointClass g (t, H.point k) s := by
    rcases hclass with h | h | h
    exacts [⟨2, Or.inr (Or.inl rfl), h⟩, ⟨1, Or.inl rfl, h⟩, ⟨3, Or.inr (Or.inr rfl), h⟩]
  have hpos : (H.point k).1 a ≠ 0 ∧ (H.point k).1 b ≠ 0 := by
    rw [(H.point_apply k).1, (H.point_apply k).2.1]
    rcases hk with rfl | rfl | rfl <;> decide
  obtain ⟨σ, hσ, hw⟩ := exists_map_edge hpos.1 hpos.2 hqk
  have hsub : (σ a = i ∨ σ a = j) ∧ (σ b = i ∨ σ b = j) := by
    constructor <;> by_contra hn <;> rw [not_or] at hn <;> have h := hq0 _ hn.1 hn.2 <;>
      rw [hσ, Point.map_apply] at h
    exacts [hpos.1 h, hpos.2 h]
  have hp0 : ∀ c, c ≠ a → c ≠ b → (p.map σ⁻¹).1 c = 0 := fun c hca hcb => by
    change p.1 (σ⁻¹.symm c) = 0
    rw [show σ⁻¹.symm c = σ c from rfl]
    refine (h0 _ (fun e => ?_) fun e => ?_).1
    · rcases hsub.1 with h | h
      · exact hca (σ.injective (e.trans h.symm))
      · rcases hsub.2 with h' | h'
        · exact hcb (σ.injective (e.trans h'.symm))
        · exact H.nodup.1 (σ.injective (h.trans h'.symm))
    · rcases hsub.1 with h | h
      · rcases hsub.2 with h' | h'
        · exact H.nodup.1 (σ.injective (h.trans h'.symm))
        · exact hcb (σ.injective (e.trans h'.symm))
      · exact hca (σ.injective (e.trans h.symm))
  have hlt : (p.map σ⁻¹).1 b < 5 := Nat.lt_succ_of_le (Point.le_succ _ b)
  have he : p.map σ⁻¹ = H.point ⟨_, hlt⟩ :=
    Point.eq_of_edge H.nodup.1 hp0 (H.point_apply ⟨_, hlt⟩).2.2 (H.point_apply ⟨_, hlt⟩).2.1.symm
  refine hp ?_
  have hcopy := hw (p.map σ⁻¹) hp0
  rw [← Point.map_mul, mul_inv_cancel, Point.map_one] at hcopy
  exact (R.mem_iff_of_mem_pointClass hcopy).2 (he ▸ hedge _)

/-- The middle is a short gap of the other side. -/
theorem isShort_dual_start : H.start.dual.IsShort t (H.point 1) (H.point 3) :=
  ⟨⟨H.notMem_start_point (Or.inl rfl), H.notMem_start_point (Or.inr rfl),
    ⟨_, H.strictBetween_point⟩, fun _ hz e => e (H.eq_middle hz ▸ H.conn_start.1.2.1)⟩,
    H.conn_dual_start (H.notMem_start_point (Or.inl rfl)) (H.notMem_start_point (Or.inr rfl))⟩

/-- **Filling the middle on the other side leaves corner zones.** -/
theorem hasCornerZones_dualFill :
    (H.start.dual.fillGap t (H.point 1) (H.point 3)).HasCornerZones := by
  set W := H.start.dual.fillGap t (H.point 1) (H.point 3)
  have hP := isGlueInvariant_gapPoints (g := g) t (H.point 1) (H.point 3)
  have hout : ∀ {s x}, x ∉ W.pts s → x ∈ weightPoints g H.ends 4 s := fun {s x} hx => by
    simp only [W] at hx
    unfold State.fillGap at hx
    rw [State.mem_fill_pts, not_or, State.mem_dual_pts, not_not,
      H.gapPoints_eq, H.mem_start] at hx
    exact hx.1.resolve_right hx.2
  have hzone : ∀ {s x}, x ∉ W.pts s → ∃ c, W.InCornerGap s c x := fun {s x} hx => by
    obtain ⟨c, hc, -⟩ := hout hx
    refine ⟨c, by omega, fun q hq => ?_⟩
    obtain ⟨i, j, hij, h0, hle, hle'⟩ := hq
    rw [Point.eq_corner (N := 3) hc] at hle' hx h0
    rw [Point.eq_of_edge hij (fun e h h' => (h0 e h h').2.1) (fun e h h' => (h0 e h h').1)
      (le_antisymm hle' hle)]
    exact hx
  refine ⟨fun s x hx => hzone hx, fun f p q h => ?_⟩
  simp only [W] at h
  unfold State.fillGap at h
  rw [State.dual_fill, State.dual_dual] at h
  obtain ⟨hpq, hp, hq⟩ := h
  rw [H.gapPoints_eq] at hp hq
  have hc2 : ∀ {e : Fin 4}, e = d ∨ e = d' →
      (H.point 2).map (g.vertexMap (t, e)) ∈ pointClass g (t, H.point 2) (g.partner (t, e)).1 := by
    intro e he
    refine Relation.EqvGen.rel _ _ ⟨e, ?_, rfl⟩
    rcases he with rfl | rfl
    exacts [(H.onFace_point 2).1, (H.onFace_point 2).2]
  have hchord : ∀ {p q : Point 3}, H.IsChord f p q →
      p ∈ pointClass g (t, H.point 2) f.1 ∨ q ∈ pointClass g (t, H.point 2) f.1 := by
    rintro p q (⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩)
    exacts [Or.inr (mem_pointClass_self (t, H.point 2)), Or.inr (hc2 (Or.inl rfl)),
      Or.inl (mem_pointClass_self (t, H.point 2)), Or.inl (hc2 (Or.inr rfl))]
  rcases H.rel_start hpq with rfl | e | e
  · obtain ⟨c, hc⟩ := hzone (s := f.1) (x := p) (fun e => by
      rcases (H.start.dual.mem_fill_pts hP).1 e with e | e
      · exact e (H.start.rel_mem _ _ _ hpq).2
      · rw [H.gapPoints_eq] at e
        exact hp e)
    exact ⟨c, hc, hc⟩
  · exact ((hchord e).elim hp hq).elim
  · exact ((hchord e).elim hq hp).elim

end IsTubeEdge

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- **Both sides of a sphere round an edge with two vertices shrink to corner zones by short
fills.** -/
theorem exists_fills_of_vertex_ne [ConnectedSpace g.space] (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    (hχ : ∀ t c, g.HasEulerCharacteristic (g.linkCoordinates (g.vertex t c)) 2)
    {t : Fin n} {a b : Fin 4} (hne : g.vertex t a ≠ g.vertex t b) :
    ∃ (N : ℕ) (Z W W' : State g N), Z.IsSpherical ∧ Z.IsConnected ∧ Z.dual.IsConnected ∧
      (∃ t p, p ∈ Z.pts t) ∧ (∃ t p, p ∉ Z.pts t) ∧
      Relation.ReflTransGen (fun P P' : State g N => P.IsSpherical ∧ P.ShortFill P') Z W ∧
      W.HasCornerZones ∧
      Relation.ReflTransGen (fun P P' : State g N => P.IsSpherical ∧ P.ShortFill P') Z.dual W' ∧
      W'.HasCornerZones := by
  obtain ⟨s, p, q, e, e', H⟩ := exists_isTubeEdge hne
  have hs := H.isSpherical_start hrev (hχ s)
  have hs₁ : H.firstFill.IsSpherical :=
    State.isSpherical_fillGap_of_isShort hrev hs H.isShort_first
  obtain ⟨W, hW, hWz⟩ := State.exists_fills hrev hN hs₁ H.isConnected_firstFill H.isShort_second
    H.isOpen_secondFill H.isCentral_firstFill
  exact ⟨3, H.start, W, _, hs, H.isConnected_start, H.isConnected_dual_start,
    ⟨s, _, H.conn_start.1.1⟩, ⟨s, _, H.notMem_start_point (Or.inl rfl)⟩,
    Relation.ReflTransGen.head ⟨hs, s, _, _, H.isShort_first, rfl⟩ hW, hWz,
    Relation.ReflTransGen.single
      ⟨H.start.isSpherical_dual_iff.2 hs, s, _, _, H.isShort_dual_start, rfl⟩,
    H.hasCornerZones_dualFill⟩

end NormalSurfaces
