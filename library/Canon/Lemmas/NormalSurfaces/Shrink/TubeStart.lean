/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.BandMove
import Canon.Lemmas.NormalSurfaces.Shrink.CornerState

/-!
# The start at an edge with two vertices

On an edge with two different vertices colour the middle point, besides the corners at the two
vertices, and join the middle to one end in one face at the edge and to the other end in the other
face.  The surface of this state is a sphere round the edge.  In every tetrahedron the points of
the other side are joined.

## Main definitions

* `NormalSurfaces.IsTubeEdge`: such an edge, not folded on itself.
* `NormalSurfaces.IsTubeEdge.start`: the state.

## Main results

* `NormalSurfaces.exists_isTubeEdge`: an edge with two vertices gives one that is not folded.
* `NormalSurfaces.IsTubeEdge.rel_start`, `isSpherical_start`, `dual_rel_start`.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ}

/-- An edge with two different vertices and the two faces at it, which are not glued to each
other fixing the edge. -/
structure IsTubeEdge (g : TetrahedralGluing τ) (t : τ) (a b d d' : Fin 4) : Prop where
  /-- The corners are different. -/
  nodup : a ≠ b ∧ a ≠ d ∧ a ≠ d' ∧ b ≠ d ∧ b ≠ d' ∧ d ≠ d'
  /-- The ends are at different vertices. -/
  vertex_ne : g.vertex t a ≠ g.vertex t b
  /-- The edge is not folded. -/
  unfolded : ¬(g.partner (t, d) = (t, d') ∧ g.vertexMap (t, d) a = a ∧ g.vertexMap (t, d) b = b)

/-- **An edge with two different vertices gives one that is not folded.** -/
theorem exists_isTubeEdge {t : τ} {a b : Fin 4} (h : g.vertex t a ≠ g.vertex t b) :
    ∃ s p q e e', IsTubeEdge g s p q e e' := by
  have hab : a ≠ b := fun e => h (congrArg (g.vertex t) e)
  obtain ⟨d, d', hd⟩ := (by decide : ∀ a b : Fin 4, a ≠ b →
    ∃ d d', a ≠ d ∧ a ≠ d' ∧ b ≠ d ∧ b ≠ d' ∧ d ≠ d') a b hab
  by_cases hfold : g.partner (t, d) = (t, d') ∧ g.vertexMap (t, d) a = a ∧
      g.vertexMap (t, d) b = b
  swap
  · exact ⟨t, a, b, d, d', ⟨hab, hd⟩, h, hfold⟩
  have hne : ∀ c, c ≠ d' → g.partner (t, c) = (t, d') → c = d := fun c _ e => by
    have := congrArg g.partner (e.trans hfold.1.symm)
    rw [g.partner_partner, g.partner_partner] at this
    exact (Prod.mk.inj this).2
  obtain ⟨had, had', hbd, hbd', hdd⟩ := hd
  by_cases hv : g.vertex t a = g.vertex t d
  · exact ⟨t, d, b, a, d', ⟨hbd.symm, had.symm, hdd, hab.symm, hbd', had'⟩,
      fun e => h (hv.trans e), fun e => had (hne a had' e.1)⟩
  · exact ⟨t, a, d, b, d', ⟨had, hab, had', hbd.symm, hdd, hbd'⟩, hv,
      fun e => hbd (hne b hbd' e.1)⟩

/-- A band on a state whose two regions are single points adds just this pair and its image. -/
theorem State.IsBandAt.rel_cases {N : ℕ} {Q R : State g N} {f : τ × Fin 4} {p r : Point N}
    (h : State.IsBandAt Q R f p r) (hp : ∀ x, Q.rel f x p → x = p)
    (hr : ∀ x, Q.rel f x r → x = r) {k : τ × Fin 4} {x y : Point N} (e : R.rel k x y) :
    Q.rel k x y ∨ (k = f ∧ (x = p ∧ y = r ∨ x = r ∧ y = p)) ∨
      (k = g.partner f ∧ (x = p.map (g.vertexMap f) ∧ y = r.map (g.vertexMap f) ∨
        x = r.map (g.vertexMap f) ∧ y = p.map (g.vertexMap f))) := by
  have main : ∀ x y, R.rel f x y → Q.rel f x y ∨ (x = p ∧ y = r ∨ x = r ∧ y = p) := fun x y e => by
    rcases (h.rel_iff x y).1 e with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨hp x e, hr y (Q.rel_symm _ _ _ e')⟩)
    · exact Or.inr (Or.inr ⟨hr x e, hp y (Q.rel_symm _ _ _ e')⟩)
  by_cases hk : k = f
  · subst hk
    exact (main x y e).imp_right fun h => Or.inl ⟨rfl, h⟩
  by_cases hk' : k = g.partner f
  swap
  · exact Or.inl (h.rel_eq k hk hk' ▸ e)
  subst hk'
  have hback := R.rel_map _ x y e
  rw [g.partner_partner, g.vertexMap_partner] at hback
  have hxy : ∀ {z : Point N} {u}, z.map (g.vertexMap f)⁻¹ = u → z = u.map (g.vertexMap f) :=
    fun {z u} h => by simp [← h, ← Point.map_mul]
  rcases main _ _ hback with e' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine Or.inl ?_
    simpa [← Point.map_mul] using Q.rel_map f _ _ e'
  · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨hxy h₁, hxy h₂⟩⟩)
  · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨hxy h₁, hxy h₂⟩⟩)

/-- A chord over one point has the other points of the rim on one side. -/
theorem sameSide_of_short_chord {K p z q x y : ℕ} (hpz : Neighbours K p z)
    (hzq : Neighbours K z q) (hpq : p ≠ q) (hx : x < K) (hy : y < K) (hxp : x ≠ p) (hxz : x ≠ z)
    (hxq : x ≠ q) (hyp : y ≠ p) (hyz : y ≠ z) (hyq : y ≠ q) : SameSide p q x y := by
  unfold Neighbours at hpz hzq
  unfold SameSide
  omega

namespace IsTubeEdge

variable {t : τ} {a b d d' : Fin 4} (H : IsTubeEdge g t a b d d')

/-- The point of the edge with the given weight at its second end. -/
def point (j : Fin 5) : Point 3 :=
  edgePoint 3 a b H.nodup.1 j

/-- The weights of these points. -/
theorem point_apply (j : Fin 5) :
    (H.point j).1 a = 4 - j.val ∧ (H.point j).1 b = j.val ∧
      ∀ c, c ≠ a → c ≠ b → (H.point j).1 c = 0 :=
  edgePoint_apply H.nodup.1 j

/-- The points lie on the two faces at the edge. -/
theorem onFace_point (j : Fin 5) : (H.point j).OnFace d ∧ (H.point j).OnFace d' := by
  obtain ⟨-, had, had', hbd, hbd', -⟩ := H.nodup
  exact ⟨(H.point_apply j).2.2 d had.symm hbd.symm, (H.point_apply j).2.2 d' had'.symm hbd'.symm⟩

/-- Successive points are neighbours. -/
theorem adj_point {i j : Fin 5} (h : i.val + 1 = j.val) : (H.point i).Adj (H.point j) := by
  obtain ⟨hia, hib, hi⟩ := H.point_apply i
  obtain ⟨hja, hjb, hj⟩ := H.point_apply j
  exact ⟨a, b, H.nodup.1, fun c hca hcb => ⟨hi c hca hcb, hj c hca hcb⟩, by omega, by omega⟩

/-- Points with different weights differ. -/
theorem point_injective : Function.Injective H.point := fun i j e => by
  have := (H.point_apply i).2.1
  rw [e, (H.point_apply j).2.1] at this
  exact Fin.ext this.symm

/-- The image of a point lies at the image of the end. -/
theorem map_point_apply (σ : Equiv.Perm (Fin 4)) (j : Fin 5) :
    ((H.point j).map σ).1 (σ a) = 4 - j.val ∧ ((H.point j).map σ).1 (σ b) = j.val :=
  ⟨by simpa using (H.point_apply j).1, by simpa using (H.point_apply j).2.1⟩

/-- The only point strictly between the two points next to the ends is the middle. -/
theorem eq_middle {z : Point 3} (h : Point.StrictBetween (H.point 1) z (H.point 3)) :
    z = H.point 2 := by
  obtain ⟨h1a, h1b, h1⟩ := H.point_apply 1
  obtain ⟨h3a, h3b, h3⟩ := H.point_apply 3
  obtain ⟨hz, hlo, hhi⟩ := (Point.strictBetween_iff_of_lt H.nodup.1
    (fun c hca hcb => ⟨h1 c hca hcb, h3 c hca hcb⟩) (by rw [h1b, h3b]; decide)).1 h
  refine Point.eq_of_edge H.nodup.1 hz (H.point_apply 2).2.2 ?_
  rw [(H.point_apply 2).2.1]
  rw [h1b] at hlo
  rw [h3b] at hhi
  simp only [Fin.val_one] at hlo
  change z.1 b = 2
  have : ((3 : Fin 5) : ℕ) = 3 := rfl
  omega

/-- The middle lies strictly between the points next to the ends. -/
theorem strictBetween_point :
    Point.StrictBetween (H.point 1) (H.point 2) (H.point 3) := by
  refine ⟨a, b, H.nodup.1, fun c hca hcb => ⟨(H.point_apply 1).2.2 c hca hcb,
    (H.point_apply 2).2.2 c hca hcb, (H.point_apply 3).2.2 c hca hcb⟩, ?_, ?_⟩ <;>
    simp only [(H.point_apply _).2.1] <;> decide

/-- The points of the gap are the copies of the middle. -/
theorem gapPoints_eq (s : τ) :
    gapPoints g t (H.point 1) (H.point 3) s = pointClass g (t, H.point 2) s := by
  ext x
  simp only [gapPoints, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨z, hz, hx⟩ => H.eq_middle hz ▸ hx, fun hx => ⟨_, H.strictBetween_point, hx⟩⟩

/-- A copy of the middle has weight two at corners at both vertices, and all weights even. -/
theorem middle_weights {s : τ} {x : Point 3} (hx : x ∈ pointClass g (t, H.point 2) s) :
    x ∈ weightPoints g {g.vertex t a} 2 s ∧ x ∈ weightPoints g {g.vertex t b} 2 s ∧
      ∀ c, 2 ∣ x.1 c := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((isGlueInvariant_weightPoints {g.vertex t a} (k := 2)
      (by norm_num)).mem_iff_of_mem_pointClass
      hx).2 ⟨a, by simp [(H.point_apply 2).1], rfl⟩
  · exact ((isGlueInvariant_weightPoints {g.vertex t b} (k := 2)
      (by norm_num)).mem_iff_of_mem_pointClass
      hx).2 ⟨b, by simp [(H.point_apply 2).2.1], rfl⟩
  · have hinv : IsGlueInvariant g fun _ => {p : Point 3 | ∀ c, 2 ∣ p.1 c} := fun f p _ =>
      ⟨fun h c => h _, fun h c => by
        have := h (g.vertexMap f c)
        rwa [Point.map_apply] at this⟩
    refine (hinv.mem_iff_of_mem_pointClass hx).2 fun c => ?_
    rcases eq_or_ne c a with rfl | hca
    · simp [(H.point_apply 2).1]
    rcases eq_or_ne c b with rfl | hcb
    · simp [(H.point_apply 2).2.1]
    · simp [(H.point_apply 2).2.2 c hca hcb]

/-- A point with an odd weight at a corner has no other weight above it and is no copy of the
middle nor a corner. -/
theorem notMem_of_odd {V : Set g.space} {s : τ} {x : Point 3} {c : Fin 4} (hc : ¬ 2 ∣ x.1 c) :
    x ∉ pointClass g (t, H.point 2) s ∧ x ∉ weightPoints g V 4 s := by
  refine ⟨fun h => hc ((H.middle_weights h).2.2 c), fun ⟨e, he, _⟩ => hc ?_⟩
  rw [Point.eq_corner (N := 3) he]
  rcases eq_or_ne c e with rfl | hne
  · simp [Point.corner]
  · simp [Point.corner, hne]

/-- The two vertices. -/
def ends (_ : IsTubeEdge g t a b d d') : Set g.space :=
  {g.vertex t a, g.vertex t b}

include H in
/-- The middle can be born. -/
theorem isBirth :
    (cornerState g (show 0 < 3 by norm_num) H.ends).IsBirth t (H.point 1) (H.point 3) := by
  have hodd : ∀ {j : Fin 5}, ¬ 2 ∣ j.val → ¬ 2 ∣ (H.point j).1 b := fun {j} h => by
    rwa [(H.point_apply j).2.1]
  refine ⟨⟨_, H.strictBetween_point⟩, (H.notMem_of_odd (hodd (by decide))).2,
    (H.notMem_of_odd (hodd (by decide))).2, fun z hz => ?_, ?_, ?_, ?_⟩
  · rw [H.eq_middle hz]
    rintro ⟨c, hc, -⟩
    rcases eq_or_ne c a with rfl | hca
    · rw [(H.point_apply 2).1] at hc
      exact absurd hc (by decide)
    rcases eq_or_ne c b with rfl | hcb
    · rw [(H.point_apply 2).2.1] at hc
      exact absurd hc (by decide)
    · rw [(H.point_apply 2).2.2 c hca hcb] at hc
      omega
  · rw [H.gapPoints_eq]
    exact (H.notMem_of_odd (V := H.ends) (hodd (by decide))).1
  · rw [H.gapPoints_eq]
    exact (H.notMem_of_odd (V := H.ends) (hodd (by decide))).1
  · intro h
    obtain ⟨c, hc, hv⟩ := ((isGlueInvariant_weightPoints {g.vertex t a} (k := 3)
      (by norm_num)).mem_iff_of_mem_pointClass h).2 ⟨a, by rw [(H.point_apply 1).1]; rfl, rfl⟩
    obtain ⟨h3a, h3b, h3⟩ := H.point_apply 3
    rcases eq_or_ne c b with rfl | hcb
    · exact H.vertex_ne hv.symm
    rcases eq_or_ne c a with rfl | hca
    · rw [h3a] at hc
      exact absurd hc (by decide)
    · rw [h3 c hca hcb] at hc
      exact absurd hc (by decide)

/-- The middle coloured beside the corners. -/
def bornState : State g 3 :=
  (cornerState g (show 0 < 3 by norm_num) H.ends).fillGap t (H.point 1) (H.point 3)

/-- Its coloured points are the corners and the copies of the middle. -/
theorem mem_bornState {s : τ} {x : Point 3} :
    x ∈ H.bornState.pts s ↔
      x ∈ weightPoints g H.ends 4 s ∨ x ∈ pointClass g (t, H.point 2) s := by
  rw [bornState, State.fillGap, State.mem_fill_pts, H.gapPoints_eq]
  rfl

/-- Its coloured points have even weights. -/
theorem even_of_mem {s : τ} {x : Point 3} (h : x ∈ H.bornState.pts s) (c : Fin 4) :
    2 ∣ x.1 c := by
  by_contra hc
  exact (H.mem_bornState.1 h).elim (H.notMem_of_odd hc).2 (H.notMem_of_odd (V := H.ends) hc).1

/-- Each coloured point is alone in its regions. -/
theorem eq_of_rel_bornState {f : τ × Fin 4} {x y : Point 3} (h : H.bornState.rel f x y) :
    x = y := by
  obtain ⟨-, -, h'⟩ := ((cornerState g (show 0 < 3 by norm_num) H.ends).rel_fill_iff _).1 h
  clear h
  induction h' with
  | rel x y e =>
    rcases e with e | ⟨-, -, ⟨p, q, -, -, hp, -⟩, hx, hy⟩
    · exact e.1
    · have h₁ := H.even_of_mem (((cornerState g _ H.ends).mem_fill_pts _).2 hx) p
      have h₂ := H.even_of_mem (((cornerState g _ H.ends).mem_fill_pts _).2 hy) p
      omega
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The ends and the middle are coloured on both faces at the edge. -/
theorem rel_self_bornState {j : Fin 5} (hj : j = 0 ∨ j = 2 ∨ j = 4) {c : Fin 4}
    (hc : c = d ∨ c = d') : H.bornState.rel (t, c) (H.point j) (H.point j) := by
  refine H.bornState.rel_refl _ _ ?_ (H.mem_bornState.2 ?_)
  · rcases hc with rfl | rfl
    exacts [(H.onFace_point j).1, (H.onFace_point j).2]
  rcases hj with rfl | rfl | rfl
  · exact Or.inl ⟨a, by rw [(H.point_apply 0).1]; rfl, Or.inl rfl⟩
  · exact Or.inr (mem_pointClass_self (t, H.point 2))
  · exact Or.inl ⟨b, by rw [(H.point_apply 4).2.1]; rfl, Or.inr rfl⟩

/-- The point next to an end is uncoloured. -/
theorem notMem_bornState_point {j : Fin 5} (hj : j = 1 ∨ j = 3) (s : τ) :
    H.point j ∉ H.bornState.pts s := fun h => by
  have := H.even_of_mem h b
  rw [(H.point_apply j).2.1] at this
  rcases hj with rfl | rfl <;> exact absurd this (by decide)

/-- The first end faces the middle. -/
theorem facing_first : H.bornState.Facing (t, d) (H.point 0) (H.point 2) :=
  ⟨H.rel_self_bornState (Or.inl rfl) (Or.inl rfl),
    H.rel_self_bornState (Or.inr (Or.inl rfl)) (Or.inl rfl),
    H.point 1, H.point 1, H.adj_point rfl, (H.adj_point rfl).symm,
    H.bornState.dual.rel_refl _ _ (H.onFace_point 1).1 (H.notMem_bornState_point (Or.inl rfl) t)⟩

/-- The middle joined to the first end in the first face. -/
def firstBand : State g 3 :=
  H.bornState.band H.facing_first

/-- It is a band. -/
theorem isBandAt_firstBand :
    State.IsBandAt H.bornState H.firstBand (t, d) (H.point 0) (H.point 2) :=
  State.isBandAt_band H.facing_first fun e =>
    absurd (H.point_injective (H.eq_of_rel_bornState e)) (by decide)

/-- The regions after the first band. -/
theorem rel_firstBand {f : τ × Fin 4} {x y : Point 3} (h : H.firstBand.rel f x y) :
    x = y ∨ (f = (t, d) ∧ (x = H.point 0 ∧ y = H.point 2 ∨ x = H.point 2 ∧ y = H.point 0)) ∨
      (f = g.partner (t, d) ∧
        (x = (H.point 0).map (g.vertexMap (t, d)) ∧ y = (H.point 2).map (g.vertexMap (t, d)) ∨
          x = (H.point 2).map (g.vertexMap (t, d)) ∧ y = (H.point 0).map (g.vertexMap (t, d)))) :=
  (H.isBandAt_firstBand.rel_cases (fun _ => H.eq_of_rel_bornState)
    (fun _ => H.eq_of_rel_bornState) h).imp_left H.eq_of_rel_bornState

include H in
/-- The vertex at the image of an end. -/
theorem vertex_map {c : Fin 4} (hc : c = a ∨ c = b) {e : Fin 4} (he : e = d ∨ e = d') :
    g.vertex (g.partner (t, e)).1 (g.vertexMap (t, e) c) = g.vertex t c := by
  obtain ⟨-, had, had', hbd, hbd', -⟩ := H.nodup
  refine vertex_vertexMap g ?_
  rcases hc with rfl | rfl <;> rcases he with rfl | rfl
  exacts [had.symm, had'.symm, hbd.symm, hbd'.symm]

/-- A corner at one vertex is no image of the other end. -/
theorem point_ne_map_end {e : Fin 4} (he : e = d ∨ e = d') (hs : (g.partner (t, e)).1 = t) :
    H.point 4 ≠ (H.point 0).map (g.vertexMap (t, e)) := fun h => by
  have h₁ := (H.map_point_apply (g.vertexMap (t, e)) 0).1
  rw [← h] at h₁
  have hσ : g.vertexMap (t, e) a = b := by
    by_contra hne
    rcases eq_or_ne (g.vertexMap (t, e) a) a with h₂ | h₂
    · rw [h₂, (H.point_apply 4).1] at h₁
      exact absurd h₁ (by decide)
    · rw [(H.point_apply 4).2.2 _ h₂ hne] at h₁
      exact absurd h₁ (by decide)
  have hv := H.vertex_map (Or.inl rfl) he
  rw [hs, hσ] at hv
  exact H.vertex_ne hv.symm

/-- In the second face the second end and the middle are still alone. -/
theorem eq_of_rel_firstBand {j : Fin 5} (hj : j = 2 ∨ j = 4) {x : Point 3}
    (h : H.firstBand.rel (t, d') x (H.point j)) : x = H.point j := by
  rcases H.rel_firstBand h with e | ⟨e, -⟩ | ⟨e, hxy⟩
  · exact e
  · exact absurd (congrArg Prod.snd e).symm H.nodup.2.2.2.2.2
  exfalso
  have hs : (g.partner (t, d)).1 = t := (congrArg Prod.fst e).symm
  rcases hj with rfl | rfl
  · rcases hxy with ⟨-, h'⟩ | ⟨-, h'⟩
    · -- the middle is carried to itself
      refine H.unfolded ⟨e.symm, ?_, ?_⟩
      all_goals
        obtain ⟨ha, hb⟩ := H.map_point_apply (g.vertexMap (t, d)) 2
        rw [← h'] at ha hb
      · have hne : g.vertexMap (t, d) a = a ∨ g.vertexMap (t, d) a = b := by
          by_contra hn
          rw [not_or] at hn
          rw [(H.point_apply 2).2.2 _ hn.1 hn.2] at ha
          exact absurd ha (by decide)
        refine hne.resolve_right fun hσ => H.vertex_ne ?_
        have hv := H.vertex_map (Or.inl rfl) (Or.inl rfl)
        rw [hs, hσ] at hv
        exact hv.symm
      · have hne : g.vertexMap (t, d) b = a ∨ g.vertexMap (t, d) b = b := by
          by_contra hn
          rw [not_or] at hn
          rw [(H.point_apply 2).2.2 _ hn.1 hn.2] at hb
          exact absurd hb (by decide)
        refine hne.resolve_left fun hσ => H.vertex_ne ?_
        have hv := H.vertex_map (Or.inr rfl) (Or.inl rfl)
        rw [hs, hσ] at hv
        exact hv
    · obtain ⟨ha, -⟩ := H.map_point_apply (g.vertexMap (t, d)) 0
      rw [← h'] at ha
      have := (H.point 2).le_succ (g.vertexMap (t, d) a)
      rcases eq_or_ne (g.vertexMap (t, d) a) a with hσ | hσ
      · rw [hσ, (H.point_apply 2).1] at ha
        exact absurd ha (by decide)
      rcases eq_or_ne (g.vertexMap (t, d) a) b with hσ' | hσ'
      · rw [hσ', (H.point_apply 2).2.1] at ha
        exact absurd ha (by decide)
      · rw [(H.point_apply 2).2.2 _ hσ hσ'] at ha
        exact absurd ha (by decide)
  · rcases hxy with ⟨-, h'⟩ | ⟨-, h'⟩
    · have hb := (H.map_point_apply (g.vertexMap (t, d)) 2).2
      have hd := H.even_of_mem (s := t) (x := H.point 4)
      rw [← h'] at hb
      rcases eq_or_ne (g.vertexMap (t, d) b) b with hσ | hσ
      · rw [hσ, (H.point_apply 4).2.1] at hb
        exact absurd hb (by decide)
      rcases eq_or_ne (g.vertexMap (t, d) b) a with hσ' | hσ'
      · rw [hσ', (H.point_apply 4).1] at hb
        exact absurd hb (by decide)
      · rw [(H.point_apply 4).2.2 _ hσ' hσ] at hb
        exact absurd hb (by decide)
    · exact H.point_ne_map_end (Or.inl rfl) hs h'

/-- The middle faces the second end. -/
theorem facing_second : H.firstBand.Facing (t, d') (H.point 2) (H.point 4) := by
  have hle := H.isBandAt_firstBand.le
  refine ⟨hle.2 _ _ _ (H.rel_self_bornState (Or.inr (Or.inl rfl)) (Or.inr rfl)),
    hle.2 _ _ _ (H.rel_self_bornState (Or.inr (Or.inr rfl)) (Or.inr rfl)),
    H.point 3, H.point 3, H.adj_point rfl, (H.adj_point rfl).symm,
    H.firstBand.dual.rel_refl _ _ (H.onFace_point 3).2 ?_⟩
  change H.point 3 ∉ H.firstBand.pts t
  rw [H.isBandAt_firstBand.pts_eq]
  exact H.notMem_bornState_point (Or.inr rfl) t

/-- **The state round the edge.** -/
def start : State g 3 :=
  H.firstBand.band H.facing_second

/-- It is a band. -/
theorem isBandAt_start :
    State.IsBandAt H.firstBand H.start (t, d') (H.point 2) (H.point 4) :=
  State.isBandAt_band H.facing_second fun e =>
    absurd (H.point_injective (H.eq_of_rel_firstBand (Or.inr rfl) e)) (by decide)

/-- Its coloured points. -/
theorem pts_start : H.start.pts = H.bornState.pts :=
  H.isBandAt_start.pts_eq.trans H.isBandAt_firstBand.pts_eq

/-- The ends are joined to the middle. -/
theorem rel_start_ends :
    H.start.rel (t, d) (H.point 0) (H.point 2) ∧ H.start.rel (t, d') (H.point 2) (H.point 4) :=
  ⟨H.isBandAt_start.le.2 _ _ _ ((H.isBandAt_firstBand.rel_iff _ _).2
      (Or.inr (Or.inl ⟨H.isBandAt_firstBand.rel_left, H.isBandAt_firstBand.rel_right⟩))),
    (H.isBandAt_start.rel_iff _ _).2
      (Or.inr (Or.inl ⟨H.isBandAt_start.rel_left, H.isBandAt_start.rel_right⟩))⟩

/-- The pairs that the two bands join: in the first face and its partner the first end and the
middle, in the second face and its partner the middle and the second end. -/
def IsChord (f : τ × Fin 4) (x y : Point 3) : Prop :=
  (f = (t, d) ∧ x = H.point 0 ∧ y = H.point 2) ∨
    (f = g.partner (t, d) ∧ x = (H.point 0).map (g.vertexMap (t, d)) ∧
      y = (H.point 2).map (g.vertexMap (t, d))) ∨
    (f = (t, d') ∧ x = H.point 2 ∧ y = H.point 4) ∨
    (f = g.partner (t, d') ∧ x = (H.point 2).map (g.vertexMap (t, d')) ∧
      y = (H.point 4).map (g.vertexMap (t, d')))

/-- **The regions of the state round the edge.** -/
theorem rel_start {f : τ × Fin 4} {x y : Point 3} (h : H.start.rel f x y) :
    x = y ∨ H.IsChord f x y ∨ H.IsChord f y x := by
  unfold IsChord
  rcases H.isBandAt_start.rel_cases (fun x => H.eq_of_rel_firstBand (Or.inl rfl))
    (fun x => H.eq_of_rel_firstBand (Or.inr rfl)) h with e | ⟨hf, e | e⟩ | ⟨hf, e | e⟩
  · rcases H.rel_firstBand e with e | ⟨hf, e | e⟩ | ⟨hf, e | e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl (Or.inl ⟨hf, e⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hf, e.2, e.1⟩))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hf, e⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, e.2, e.1⟩)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hf, e⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, e.2, e.1⟩))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hf, e⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, e.2, e.1⟩))))

/-- **The state is spherical.** -/
theorem isSpherical_start [Fintype τ] (hrev : g.HasNoReversedEdge)
    (hχ : ∀ c, g.HasEulerCharacteristic (g.linkCoordinates (g.vertex t c)) 2) :
    H.start.IsSpherical := by
  have hB : H.bornState.IsSpherical :=
    H.isBirth.isSpherical (isSpherical_cornerState_pair _ hrev H.vertex_ne hχ)
  -- the sphere at the middle
  have hfirst : H.firstBand.IsSpherical := by
    refine H.isBandAt_firstBand.isSpherical hB (Or.inr (Or.inr fun φ ψ hφ hψ hpφ hrψ e => ?_))
    have hle : H.bornState.componentSetoid ≤ Setoid.ker fun χ =>
        χ ∈ State.IsBirth.newCrossings (cornerState g _ H.ends) t (H.point 1) (H.point 3) :=
      FlagSurface.flagSetoid_le (fun χ => propext (H.isBirth.endPerm_mem χ).symm)
        (fun χ => propext Iff.rfl) fun χ => propext (State.IsBirth.sheetPerm_mem χ).symm
    have hψm : ψ.near = H.point 2 := (H.eq_of_rel_bornState hrψ).symm
    have hψK : ψ ∈
        State.IsBirth.newCrossings (cornerState g _ H.ends) t (H.point 1) (H.point 3) := by
      change ψ.near ∈ gapPoints g t _ _ ψ.tetrahedron
      rw [H.gapPoints_eq, hψm, show ψ.tetrahedron = t from congrArg Prod.fst hψ]
      exact mem_pointClass_self (t, H.point 2)
    have hφK : φ.near ∈ gapPoints g t (H.point 1) (H.point 3) φ.tetrahedron := cast (hle e).symm hψK
    rw [H.gapPoints_eq, ← H.eq_of_rel_bornState hpφ] at hφK
    obtain ⟨c, hc, -⟩ := (H.middle_weights hφK).1
    rcases eq_or_ne c a with rfl | hca
    · rw [(H.point_apply 0).1] at hc
      exact absurd hc (by decide)
    rcases eq_or_ne c b with rfl | hcb
    · rw [(H.point_apply 0).2.1] at hc
      exact absurd hc (by decide)
    · rw [(H.point_apply 0).2.2 c hca hcb] at hc
      omega
  -- the sphere at the second end
  refine H.isBandAt_start.isSpherical hfirst (Or.inr (Or.inr fun φ ψ hφ hψ hpφ hrψ e => ?_))
  set K : Set H.firstBand.Crossing :=
    {χ | χ.near ∈ weightPoints g {g.vertex t b} 4 χ.tetrahedron}
  have hno : ∀ {s : τ} {x : Point 3}, (x = H.point 0 ∧ s = t ∨ x = H.point 2 ∧ s = t ∨
      x = (H.point 0).map (g.vertexMap (t, d)) ∧ s = (g.partner (t, d)).1 ∨
      x = (H.point 2).map (g.vertexMap (t, d)) ∧ s = (g.partner (t, d)).1) →
      x ∉ weightPoints g {g.vertex t b} 4 s := by
    have base : ∀ j : Fin 5, j = 0 ∨ j = 2 → H.point j ∉ weightPoints g {g.vertex t b} 4 t := by
      rintro j hj ⟨c, hc, hv⟩
      rcases eq_or_ne c a with rfl | hca
      · exact H.vertex_ne hv
      rcases eq_or_ne c b with rfl | hcb
      · rw [(H.point_apply j).2.1] at hc
        rcases hj with rfl | rfl <;> exact absurd hc (by decide)
      · rw [(H.point_apply j).2.2 c hca hcb] at hc
        omega
    have hinv := isGlueInvariant_weightPoints (g := g) (N := 3) {g.vertex t b} (k := 4)
      (by norm_num)
    rintro s x (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact base 0 (Or.inl rfl)
    · exact base 2 (Or.inr rfl)
    · exact fun h => base 0 (Or.inl rfl) ((hinv (t, d) _ (H.onFace_point 0).1).2 h)
    · exact fun h => base 2 (Or.inr rfl) ((hinv (t, d) _ (H.onFace_point 2).1).2 h)
  have hle : H.firstBand.componentSetoid ≤ Setoid.ker fun χ => χ ∈ K := by
    refine FlagSurface.flagSetoid_le (fun χ => propext ?_) (fun χ => propext Iff.rfl) fun χ =>
      propext (isGlueInvariant_weightPoints {g.vertex t b} (by norm_num)
        (χ.tetrahedron, χ.face) _ χ.onFace_near)
    obtain ⟨-, ht, -, hrel, -⟩ := χ.isOtherEnd_endFlip
    change χ.near ∈ weightPoints g _ 4 χ.tetrahedron ↔
      χ.endFlip.near ∈ weightPoints g _ 4 χ.endFlip.tetrahedron
    rw [ht]
    rcases H.rel_firstBand hrel with e | ⟨hf, hxy⟩ | ⟨hf, hxy⟩
    · rw [e]
    all_goals
      have hft := congrArg Prod.fst hf
      refine iff_of_false (hno ?_) (hno ?_) <;> tauto
  have hψK : ψ ∈ K := by
    refine ⟨b, ?_, ?_⟩
    · rw [H.eq_of_rel_firstBand (Or.inr rfl) (H.firstBand.rel_symm _ _ _ hrψ),
        (H.point_apply 4).2.1]
      rfl
    · rw [show ψ.tetrahedron = t from congrArg Prod.fst hψ]
      rfl
  have hφK : φ.near ∈ weightPoints g {g.vertex t b} 4 φ.tetrahedron := cast (hle e).symm hψK
  refine hno ?_ hφK
  exact Or.inr (Or.inl ⟨H.eq_of_rel_firstBand (Or.inl rfl) (H.firstBand.rel_symm _ _ _ hpφ),
    congrArg Prod.fst hφ⟩)

/-- The point next to an end, over which a chord passes. -/
def IsEnclosed (f : τ × Fin 4) (z : Point 3) : Prop :=
  (f = (t, d) ∧ z = H.point 1) ∨
    (f = g.partner (t, d) ∧ z = (H.point 1).map (g.vertexMap (t, d))) ∨
    (f = (t, d') ∧ z = H.point 3) ∨
    (f = g.partner (t, d') ∧ z = (H.point 3).map (g.vertexMap (t, d')))

/-- Uncoloured points of a face over which no chord passes lie in one region. -/
theorem dual_rel_start {f : τ × Fin 4} {x y : Point 3} (hx : x.OnFace f.2) (hy : y.OnFace f.2)
    (hxX : x ∉ H.start.pts f.1) (hyX : y ∉ H.start.pts f.1) (hxe : ¬ H.IsEnclosed f x)
    (hye : ¬ H.IsEnclosed f y) : H.start.dual.rel f x y := by
  refine ⟨hx, hy, hxX, hyX, fun p q hpq => ?_⟩
  obtain ⟨hp, hq, hpY, hqY⟩ := H.start.rel_mem' hpq
  have hne : ∀ {u}, u = x ∨ u = y → ∀ {w}, w ∈ H.start.pts f.1 → u ≠ w := by
    rintro u (rfl | rfl) w hw rfl
    · exact hxX hw
    · exact hyX hw
  have key : ∀ {u w : Point 3}, u.OnFace f.2 → w.OnFace f.2 → u ≠ w →
      u.key f.2 ≠ w.key f.2 := fun hu hw hne e => hne (Point.key_injective hu hw e)
  have main : ∀ {p q z : Point 3}, p.OnFace f.2 → q.OnFace f.2 → p ∈ H.start.pts f.1 →
      q ∈ H.start.pts f.1 → p.Adj z → z.Adj q → p ≠ q → z.OnFace f.2 → H.IsEnclosed f z →
      SameSide (p.key f.2) (q.key f.2) (x.key f.2) (y.key f.2) := fun hp hq hpY hqY hpz hzq hpq
      hz hze =>
    sameSide_of_short_chord (Point.neighbours_key hp hz hpz) (Point.neighbours_key hz hq hzq)
      (key hp hq hpq) (Point.key_lt hx) (Point.key_lt hy)
      (key hx hp (hne (Or.inl rfl) hpY)) (key hx hz fun e => hxe (e ▸ hze))
      (key hx hq (hne (Or.inl rfl) hqY)) (key hy hp (hne (Or.inr rfl) hpY))
      (key hy hz fun e => hye (e ▸ hze)) (key hy hq (hne (Or.inr rfl) hqY))
  have chord : ∀ {p q : Point 3}, p.OnFace f.2 → q.OnFace f.2 → p ∈ H.start.pts f.1 →
      q ∈ H.start.pts f.1 → H.IsChord f p q →
      SameSide (p.key f.2) (q.key f.2) (x.key f.2) (y.key f.2) := by
    intro p q hp hq hpY hqY h
    have hface : ∀ {e : Fin 4}, e = d ∨ e = d' → ∀ j,
        ((H.point j).map (g.vertexMap (t, e))).OnFace (g.partner (t, e)).2 := by
      intro e he j
      rw [← g.vertexMap_self (t, e)]
      refine Point.onFace_map_iff.2 ?_
      rcases he with rfl | rfl
      exacts [(H.onFace_point j).1, (H.onFace_point j).2]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact main hp hq hpY hqY (H.adj_point rfl) (H.adj_point rfl)
        (H.point_injective.ne (by decide)) (H.onFace_point 1).1 (Or.inl ⟨rfl, rfl⟩)
    · exact main hp hq hpY hqY ((H.adj_point rfl).map _) ((H.adj_point rfl).map _)
        ((Point.map_injective _).ne (H.point_injective.ne (by decide))) (hface (Or.inl rfl) 1)
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact main hp hq hpY hqY (H.adj_point rfl) (H.adj_point rfl)
        (H.point_injective.ne (by decide)) (H.onFace_point 3).2
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact main hp hq hpY hqY ((H.adj_point rfl).map _) ((H.adj_point rfl).map _)
        ((Point.map_injective _).ne (H.point_injective.ne (by decide))) (hface (Or.inr rfl) 3)
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  rcases H.rel_start hpq with rfl | h | h
  · exact sameSide_self _ _ _
  · exact chord hp hq hpY hqY h
  · exact (chord hq hp hqY hpY h).swap

end IsTubeEdge

end NormalSurfaces
