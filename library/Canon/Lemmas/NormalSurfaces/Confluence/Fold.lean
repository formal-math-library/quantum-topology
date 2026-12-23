/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Exchange
import Canon.Lemmas.NormalSurfaces.Pattern.EndRuns

/-!
# A bigon at a folded edge

An edge in one tetrahedron whose two faces are glued fixing it carries no other point.  A bigon of
the other side beside a gap of the edge is then turned into the filled gap by moving one end.

* `NormalSurfaces.eq_of_mem_pointClass_of_fixed`: the points of a folded edge.
* `NormalSurfaces.State.linkedBelow_of_fold`: the bigon and the gap fill alike.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A point between two points of an edge is inside that edge. -/
theorem Point.StrictBetween.inner_of_edge {u x v : Point N} {a b : Fin 4}
    (h : Point.StrictBetween u x v) (hu : u.OnEdge a b) (hv : v.OnEdge a b) :
    x.OnEdge a b ∧ x.1 a ≠ 0 ∧ x.1 b ≠ 0 := by
  obtain ⟨i, j, hij, h0, h1, h2⟩ := h
  have hsu := Point.weight_add hij fun c hi hj => (h0 c hi hj).1
  have hsx := Point.weight_add hij fun c hi hj => (h0 c hi hj).2.1
  have hsv := Point.weight_add hij fun c hi hj => (h0 c hi hj).2.2
  have hi : i = a ∨ i = b := by
    by_contra e
    rw [not_or] at e
    have := hu i e.1 e.2
    have := hv i e.1 e.2
    omega
  have hj : j = a ∨ j = b := by
    by_contra e
    rw [not_or] at e
    have := hu j e.1 e.2
    have := hv j e.1 e.2
    omega
  refine ⟨fun c ha hb => (h0 c (fun e => ?_) fun e => ?_).2.1, ?_⟩
  · exact hi.elim (fun e' => ha (e.trans e')) fun e' => hb (e.trans e')
  · exact hj.elim (fun e' => ha (e.trans e')) fun e' => hb (e.trans e')
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | exact absurd rfl hij | exact ⟨by omega, by omega⟩

/-- An edge of an inner point holds the ends around it. -/
theorem Point.StrictBetween.onEdge_of_mid {u x v : Point N} {a b : Fin 4}
    (h : Point.StrictBetween u x v) (hx : x.OnEdge a b) : u.OnEdge a b ∧ v.OnEdge a b := by
  obtain ⟨i, j, hij, h0, h1, h2⟩ := h
  have hsx := Point.weight_add hij fun c hi hj => (h0 c hi hj).2.1
  have := v.le_succ j
  have hne : ∀ c, c ≠ a → c ≠ b → c ≠ i ∧ c ≠ j := fun c ha hb => by
    have := hx c ha hb
    constructor <;> rintro rfl <;> omega
  exact ⟨fun c ha hb => (h0 c (hne c ha hb).1 (hne c ha hb).2).1,
    fun c ha hb => (h0 c (hne c ha hb).1 (hne c ha hb).2).2.2⟩

/-- **The points inside a folded edge are glued to nothing.** -/
theorem eq_of_mem_pointClass_of_fixed {t s : τ} {c c' a b : Fin 4} {x y : Point N} (hab : a ≠ b)
    (hcc : ∀ d, d ≠ a → d ≠ b → d = c ∨ d = c') (hpart : g.partner (t, c) = (t, c'))
    (ha : g.vertexMap (t, c) a = a) (hb : g.vertexMap (t, c) b = b) (hx : x.OnEdge a b)
    (hxa : x.1 a ≠ 0) (hxb : x.1 b ≠ 0) (hy : y ∈ pointClass g (t, x) s) : s = t ∧ y = x := by
  have hfix : x.map (g.vertexMap (t, c)) = x := by
    refine Point.eq_of_edge hab (by
      have := hx.map (g.vertexMap (t, c))
      rwa [ha, hb] at this) hx ?_
    conv_lhs => rw [← hb]
    exact Point.map_apply _ x b
  have hpart' : g.partner (t, c') = (t, c) := by rw [← hpart, g.partner_partner]
  have hfix' : x.map (g.vertexMap (t, c')) = x := by
    rw [← hpart, g.vertexMap_partner]
    conv_lhs => rw [← hfix]
    exact Point.map_inv_map _ x
  have hface : ∀ {d}, x.OnFace d → d = c ∨ d = c' := fun {d} hd =>
    hcc d (fun e => hxa (e ▸ hd)) fun e => hxb (e ▸ hd)
  have hS : IsGlueInvariant g fun s => {y : Point N | s = t ∧ y = x} := by
    rintro ⟨s, d⟩ p hp
    constructor
    · rintro ⟨e₁, e₂⟩
      dsimp only at e₁ e₂ hp
      subst e₁ e₂
      rcases hface hp with rfl | rfl
      · exact ⟨congrArg Prod.fst hpart, hfix⟩
      · exact ⟨congrArg Prod.fst hpart', hfix'⟩
    · rintro ⟨h₁, h₂⟩
      have hd : x.OnFace (g.partner (s, d)).2 := by
        rw [← h₂]
        exact g.vertexMap_self (s, d) ▸ Point.onFace_map_iff.2 hp
      have e : g.partner (s, d) = (t, (g.partner (s, d)).2) := Prod.ext h₁ rfl
      rcases hface hd with e' | e' <;> rw [e'] at e <;>
        have hf := congrArg g.partner e <;> rw [g.partner_partner] at hf
      · rw [hpart] at hf
        cases hf
        exact ⟨rfl, Point.map_injective _ (h₂.trans hfix'.symm)⟩
      · rw [hpart'] at hf
        cases hf
        exact ⟨rfl, Point.map_injective _ (h₂.trans hfix.symm)⟩
  exact (hS.mem_iff_of_mem_pointClass hy).2 ⟨rfl, rfl⟩

namespace State

variable {Q : State g N}

/-- When the points strictly between the ends have singleton classes, they are the points of the
gap. -/
private theorem mem_gapPoints_iff_of_single {t : τ} {u v : Point N}
    (h : ∀ {s x y}, Point.StrictBetween u x v → y ∈ pointClass g (t, x) s → s = t ∧ y = x)
    {s : τ} {x : Point N} : x ∈ gapPoints g t u v s ↔ s = t ∧ Point.StrictBetween u x v := by
  simp only [gapPoints, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨z, hz, hx⟩ => ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := h hz hx
    exact ⟨rfl, hz⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, mem_pointClass_self (s, x)⟩

/-- The run of a folded bigon ends within the gap. -/
private theorem lt_of_gaps {t : τ} {p r u v : Point N} {i j : Fin 4} (hij : i ≠ j)
    (hgap : Q.IsGap t p r) (hrun : Q.dual.IsGap t u v) (hr0 : r.OnEdge i j)
    (hp0 : p.OnEdge i j) (hu0 : u.OnEdge i j) (hv0 : v.OnEdge i j) (h1 : r.1 j < p.1 j)
    (h2 : p.1 j < u.1 j) (hpin : Point.StrictBetween u p v) : r.1 j ≤ v.1 j ∧ v.1 j < p.1 j := by
  have hbt : ∀ {w x y : Point N}, w.OnEdge i j → y.OnEdge i j → w.1 j < y.1 j →
      (Point.StrictBetween w x y ↔ x.OnEdge i j ∧ w.1 j < x.1 j ∧ x.1 j < y.1 j) := fun hw hy h =>
    Point.strictBetween_iff_of_lt hij (fun c hi hj => ⟨hw c hi hj, hy c hi hj⟩) h
  have hvp : v.1 j < p.1 j := by
    rcases lt_trichotomy (v.1 j) (u.1 j) with h | h | h
    · exact ((hbt hv0 hu0 h).1 hpin.symm).2.1
    · obtain rfl := Point.eq_of_edge hij hv0 hu0 h
      obtain ⟨_, _, _, _, e₁, e₂⟩ := hpin
      omega
    · have := ((hbt hu0 hv0 h).1 hpin).2.1
      omega
  have hrv : r.1 j ≤ v.1 j := by
    by_contra e
    obtain ⟨q, hq⟩ := hgap.exists_between
    obtain ⟨hq0, hq1, hq2⟩ := (hbt hr0 hp0 h1).1 hq.symm
    exact hgap.notMem_of_between q hq (not_not.1 (hrun.notMem_of_between q
      ((hbt hv0 hu0 (by omega)).2 ⟨hq0, by omega, by omega⟩).symm))
  exact ⟨hrv, hvp⟩

/-- Moving one end from the far side of a gap turns the removed run beside it into the filled
gap. -/
theorem reflTransGen_endMove_restrict {t : τ} {p r u v : Point N} (hgap : Q.IsGap t p r)
    (hrun : Q.dual.IsGap t u v) (hru : Point.StrictBetween r p u)
    (hpin : Point.StrictBetween u p v)
    (hone : ∀ {s x y}, Point.StrictBetween r x u → y ∈ pointClass g (t, x) s → s = t ∧ y = x)
    (hiso : ∀ {d x y}, Q.rel (t, d) x y → Point.StrictBetween u x v → Point.StrictBetween u y v) :
    ReflTransGen (fun R R' : State g N => ∃ (P : τ → Set (Point N)) (h : R.IsEndMove P),
      R' = R.fill P h.1) (Q.dual.fillGap t u v).dual (Q.fillGap t p r) := by
  obtain ⟨i, j, hij, h0, h1, h2⟩ := id hru
  have hr0 : r.OnEdge i j := fun c hi hj => (h0 c hi hj).1
  have hp0 : p.OnEdge i j := fun c hi hj => (h0 c hi hj).2.1
  have hu0 : u.OnEdge i j := fun c hi hj => (h0 c hi hj).2.2
  have hv0 : v.OnEdge i j := (hpin.onEdge_of_mid hp0).2
  have hbt : ∀ {w x y : Point N}, w.OnEdge i j → y.OnEdge i j → w.1 j < y.1 j →
      (Point.StrictBetween w x y ↔ x.OnEdge i j ∧ w.1 j < x.1 j ∧ x.1 j < y.1 j) := fun hw hy h =>
    Point.strictBetween_iff_of_lt hij (fun c hi hj => ⟨hw c hi hj, hy c hi hj⟩) h
  obtain ⟨hrv, hvp⟩ := lt_of_gaps hij hgap hrun hr0 hp0 hu0 hv0 h1 h2 hpin
  have hsub : ∀ {x}, Point.StrictBetween u x v → Point.StrictBetween r x u := fun {x} hx => by
    obtain ⟨hx0, hx1, hx2⟩ := (hbt hv0 hu0 (by omega)).1 hx.symm
    exact (hbt hr0 hu0 (by omega)).2 ⟨hx0, by omega, by omega⟩
  have hP : ∀ {s x}, x ∈ gapPoints g t u v s ↔ s = t ∧ Point.StrictBetween u x v :=
    mem_gapPoints_iff_of_single fun hz => hone (hsub hz)
  have hU : ∀ {s x}, x ∈ gapPoints g t r u s ↔ s = t ∧ Point.StrictBetween r x u :=
    mem_gapPoints_iff_of_single fun hz => hone hz
  rw [show (Q.dual.fillGap t u v).dual = Q.restrict _ (isGlueInvariant_gapPoints t u v) by
    rw [fillGap, dual_fill, dual_dual]]
  set A := Q.restrict _ (isGlueInvariant_gapPoints (g := g) t u v)
  have hrY : r ∈ A.pts t := ⟨hgap.right_mem, fun e => by
    obtain ⟨-, hx1, -⟩ := (hbt hv0 hu0 (by omega)).1 (hP.1 e).2.symm
    omega⟩
  have huX : u ∉ A.pts t := fun e => hrun.left_mem e.1
  have hbet : ∀ x, Point.StrictBetween r x u → x ∉ A.pts t := by
    rintro x hx ⟨hxY, hxP⟩
    obtain ⟨hx0, hx1, hx2⟩ := (hbt hr0 hu0 (by omega)).1 hx
    rcases lt_or_ge (x.1 j) (p.1 j) with h | h
    · exact hgap.notMem_of_between x ((hbt hr0 hp0 h1).2 ⟨hx0, hx1, h⟩).symm hxY
    · exact hxP (hP.2 ⟨rfl, ((hbt hv0 hu0 (by omega)).2 ⟨hx0, by omega, hx2⟩).symm⟩)
  have key := A.reflTransGen_endMove hij (fun c hi hj => ⟨hr0 c hi hj, hu0 c hi hj⟩) (by omega)
    hrY huX hbet (fun x y hx _ hy => (hone hx hy).2) fun e => by
      obtain ⟨-, -, hx2⟩ := (hbt hr0 hu0 (by omega)).1 (hU.1 e).2
      omega
  convert key using 1
  set F := A.fill _ (isGlueInvariant_gapPoints (g := g) t r u)
  have hAF : A ≤ F := A.le_fill _
  have hUF : ∀ {x}, Point.StrictBetween r x u → x ∈ F.pts t := fun hx =>
    (A.mem_fill_pts _).2 (Or.inr (hU.2 ⟨rfl, hx⟩))
  refine le_antisymm ((Q.fill_le_iff _).2 ⟨⟨fun s x hx => ?_, fun k x y hxy => ?_⟩,
    fun s x hx => ?_⟩) ((A.fill_le_iff _).2
      ⟨(Q.restrict_le _).trans (Q.le_fill _), fun s x hx => ?_⟩)
  · by_cases e : x ∈ gapPoints g t u v s
    · exact (A.mem_fill_pts _).2 (Or.inr (hU.2 ((hP.1 e).imp_right hsub)))
    · exact hAF.1 s ⟨hx, e⟩
  · obtain ⟨hxF, hyF, hxY, hyY⟩ := Q.rel_mem' hxy
    by_cases hx : x ∈ gapPoints g t u v k.1
    · obtain ⟨s, d⟩ := k
      obtain ⟨e, hxu⟩ := hP.1 hx
      dsimp only at e
      subst e
      obtain ⟨hx0, hx1, hx2⟩ := (hbt hv0 hu0 (by omega)).1 hxu.symm
      obtain ⟨hy0, hy1, hy2⟩ := (hbt hv0 hu0 (by omega)).1 (hiso hxy hxu).symm
      have hd : d ≠ i ∧ d ≠ j := by
        have hxd : x.1 d = 0 := hxF
        have := hx0.add_eq hij
        have := u.le_succ j
        constructor <;> rintro rfl <;> omega
      have hmem : ∀ z : Point N, z.OnEdge i j → v.1 j < z.1 j → z.1 j < u.1 j → z ∈ F.pts s :=
        fun z hz h h' => hUF ((hbt hr0 hu0 (by omega)).2 ⟨hz, by omega, h'⟩)
      rcases le_total (x.1 j) (y.1 j) with h | h
      · exact rel_of_edge (f := (s, d)) hij hd.1 hd.2 hx0 hy0 h
          fun z hz h₁ h₂ => hmem z hz (by omega) (by omega)
      · exact F.rel_symm _ _ _ (rel_of_edge (f := (s, d)) hij hd.1 hd.2 hy0 hx0 h
          fun z hz h₁ h₂ => hmem z hz (by omega) (by omega))
    · refine hAF.2 k x y ⟨hxy, hx, fun hy => hx ?_⟩
      obtain ⟨s, d⟩ := k
      obtain ⟨e, hyu⟩ := hP.1 hy
      dsimp only at e
      subst e
      exact hP.2 ⟨rfl, hiso (Q.rel_symm _ _ _ hxy) hyu⟩
  · simp only [gapPoints, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨z, hz, hx⟩ := hx
    obtain ⟨hz0, hz1, hz2⟩ := (hbt hr0 hp0 h1).1 hz.symm
    exact (A.mem_fill_pts _).2 (Or.inr (Set.mem_iUnion₂.2
      ⟨z, (hbt hr0 hu0 (by omega)).2 ⟨hz0, hz1, by omega⟩, hx⟩))
  · obtain ⟨rfl, hxu⟩ := hU.1 hx
    obtain ⟨hx0, hx1, hx2⟩ := (hbt hr0 hu0 (by omega)).1 hxu
    refine (Q.mem_fill_pts _).2 ?_
    rcases lt_or_ge (x.1 j) (p.1 j) with h | h
    · exact Or.inr (IsGap.mem_gapPoints ((hbt hr0 hp0 h1).2 ⟨hx0, hx1, h⟩).symm)
    · exact Or.inl (not_not.1 (hrun.notMem_of_between x
        ((hbt hv0 hu0 (by omega)).2 ⟨hx0, by omega, hx2⟩).symm))

/-- **A bigon of the other side at a folded edge** fills as the gap beside it. -/
theorem linkedBelow_of_fold [Finite τ] (hrev : g.HasNoReversedEdge) {t : τ} {c c' a b : Fin 4}
    {p r u v : Point N} (hQ : Q.IsSpherical) (hab : a ≠ b) (hc : c ≠ a ∧ c ≠ b)
    (hc' : c' ≠ a ∧ c' ≠ b) (hne : c' ≠ c) (hpart : g.partner (t, c) = (t, c'))
    (ha : g.vertexMap (t, c) a = a) (hb : g.vertexMap (t, c) b = b)
    (hp0 : p.OnEdge a b) (hr0 : r.OnEdge a b) (hgap : Q.IsGap t p r)
    (hd : Q.dual.IsBigon (t, c) u v) (hpin : Point.StrictBetween u p v) :
    LinkedBelow Q.weight (Q.dual.fillGap t u v).dual (Q.fillGap t p r) := by
  suffices key : ∀ u v, Q.dual.IsBigon (t, c) u v → Point.StrictBetween u p v →
      Point.StrictBetween r p u →
      LinkedBelow Q.weight (Q.dual.fillGap t u v).dual (Q.fillGap t p r) by
    obtain ⟨hu0, hv0⟩ := hpin.onEdge_of_mid hp0
    have hbt : ∀ {w x y : Point N}, w.OnEdge a b → y.OnEdge a b → w.1 b < y.1 b →
        (Point.StrictBetween w x y ↔ x.OnEdge a b ∧ w.1 b < x.1 b ∧ x.1 b < y.1 b) := fun hw hy h =>
      Point.strictBetween_iff_of_lt hab (fun c hi hj => ⟨hw c hi hj, hy c hi hj⟩) h
    by_cases h : Point.StrictBetween r p u
    · exact key u v hd hpin h
    have := key v u hd.symm hpin.symm ?_
    · simpa only [fillGap, gapPoints_symm t v u] using this
    have hrp : r.1 b ≠ p.1 b := fun e => by
      obtain ⟨q, _, _, _, _, e₁, e₂⟩ := hgap.exists_between
      rw [Point.eq_of_edge hab hr0 hp0 e] at e₂
      omega
    rcases lt_trichotomy (u.1 b) (v.1 b) with e | e | e
    · obtain ⟨-, e₁, e₂⟩ := (hbt hu0 hv0 e).1 hpin
      rcases hrp.lt_or_gt with e' | e'
      · exact (hbt hr0 hv0 (by omega)).2 ⟨hp0, e', e₂⟩
      · exact absurd ((hbt hu0 hr0 (by omega)).2 ⟨hp0, e₁, e'⟩).symm h
    · obtain rfl := Point.eq_of_edge hab hu0 hv0 e
      obtain ⟨_, _, _, _, e₁, e₂⟩ := hpin
      omega
    · obtain ⟨-, e₁, e₂⟩ := (hbt hv0 hu0 e).1 hpin.symm
      rcases hrp.lt_or_gt with e' | e'
      · exact absurd ((hbt hr0 hu0 (by omega)).2 ⟨hp0, e', e₂⟩) h
      · exact ((hbt hv0 hr0 (by omega)).2 ⟨hp0, e₁, e'⟩).symm
  intro u v hd hpin hru
  have hcc : ∀ d, d ≠ a → d ≠ b → d = c ∨ d = c' := by
    intro d h h'
    omega
  have hu0 : u.OnEdge a b := (hru.onEdge_of_mid hp0).2
  have hv0 : v.OnEdge a b := (hpin.onEdge_of_mid hp0).2
  have hfix : ∀ {x : Point N}, x.OnEdge a b → x.map (g.vertexMap (t, c)) = x := fun {x} hx => by
    refine Point.eq_of_edge hab (by
      have := hx.map (g.vertexMap (t, c))
      rwa [ha, hb] at this) hx ?_
    conv_lhs => rw [← hb]
    exact Point.map_apply _ x b
  have hmove := reflTransGen_endMove_restrict hgap hd.isGap hru hpin
    (fun hx hy => by
      obtain ⟨hx0, hxa, hxb⟩ := hx.inner_of_edge hr0 hu0
      exact eq_of_mem_pointClass_of_fixed hab hcc hpart ha hb hx0 hxa hxb hy)
    (fun {d x y} hxy hx => by
      obtain ⟨hx0, hxa, hxb⟩ := hx.inner_of_edge hu0 hv0
      have iff_of := fun {w z : Point N} => strictBetween_iff_of_dualRel (Q := Q) (a := w) (b := z)
        hd.rel hd.isGap.exists_between
      rcases hcc d (fun e => hxa (e ▸ (Q.rel_mem' hxy).1)) (fun e => hxb (e ▸ (Q.rel_mem' hxy).1))
        with rfl | rfl
      · exact (iff_of hxy).1 hx
      have e := Q.rel_map _ x y hxy
      rw [← hpart, g.partner_partner, g.vertexMap_partner] at e
      have hx' : x.map (g.vertexMap (t, c))⁻¹ = x := by
        conv_lhs => rw [← hfix hx0]
        exact Point.map_inv_map _ x
      rw [hx'] at e
      have hy' := (iff_of e).1 hx
      have := hfix (hy'.inner_of_edge hu0 hv0).1
      rw [← Point.map_mul, mul_inv_cancel, Point.map_one] at this
      exact this ▸ hy')
  have hA : BigonFill Q (Q.dual.fillGap t u v).dual :=
    Or.inr ⟨(t, c), u, v, hd, dual_dual _⟩
  have hw := weight_lt_of_step hA.step
  have hs := hA.isSpherical hrev hQ
  generalize (Q.dual.fillGap t u v).dual = A at hmove hw hs ⊢
  induction hmove using ReflTransGen.head_induction_on with
  | refl => exact EqvGen.refl _
  | @head A' A'' h _ ih =>
    obtain ⟨P, hP, rfl⟩ := h
    exact EqvGen.trans _ _ _ (EqvGen.rel _ _ ⟨hs, hP.isSpherical_iff.2 hs, hw, hP.weight_eq ▸ hw,
      Or.inr (Or.inr ⟨P, hP, rfl⟩)⟩) (ih (hP.weight_eq ▸ hw) (hP.isSpherical_iff.2 hs))

end State

end NormalSurfaces
