/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bands
import Canon.Lemmas.NormalSurfaces.Confluence.Modulo
import Canon.Lemmas.NormalSurfaces.Pattern.FaceArcs
import Canon.Lemmas.NormalSurfaces.Pattern.FillRel
import Canon.Lemmas.NormalSurfaces.Pattern.MoveSpherical

/-!
# Gaps along a moved end

Moving the ends of runs changes neither the regions nor the short gaps, up to the moved points.
So the fills of gaps of a state and of the moved state correspond, and their results again differ
by moving ends.

* `NormalSurfaces.State.IsEndMove.settle`: a moved point is sent to its coloured neighbour.
* `NormalSurfaces.State.IsEndMove.rel_iff_settle`: the regions after the move.
* `NormalSurfaces.State.IsEndMove.fillGap_eq`: the fills correspond.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace Point

/-- Lying strictly between two points of a given edge is lying on it with a weight between. -/
theorem strictBetween_iff_of_lt {p q r : Point N} {a b : Fin 4} (hab : a ≠ b)
    (h0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 ∧ r.1 c = 0) (hlt : p.1 b < r.1 b) :
    StrictBetween p q r ↔
      (∀ c, c ≠ a → c ≠ b → q.1 c = 0) ∧ p.1 b < q.1 b ∧ q.1 b < r.1 b := by
  refine ⟨fun ⟨u, v, huv, h0', h1, h2⟩ => ?_, fun ⟨hq, h1, h2⟩ =>
    ⟨a, b, hab, fun c hca hcb => ⟨(h0 c hca hcb).1, hq c hca hcb, (h0 c hca hcb).2⟩, h1, h2⟩⟩
  have hp := weight_add hab fun c hca hcb => (h0 c hca hcb).1
  have hr := weight_add hab fun c hca hcb => (h0 c hca hcb).2
  have hp' := weight_add huv fun c hca hcb => (h0' c hca hcb).1
  have hq' := weight_add huv fun c hca hcb => (h0' c hca hcb).2.1
  have hu : u = a ∨ u = b := by
    by_contra e
    rw [not_or] at e
    have := (h0 u e.1 e.2).1
    omega
  have hv : v = a ∨ v = b := by
    by_contra e
    rw [not_or] at e
    have := (h0 v e.1 e.2).2
    omega
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact ⟨fun c hca hcb => (h0' c hca hcb).2.1, h1, h2⟩
  · omega
  · exact absurd rfl huv

end Point

/-- A family that respects the gluing contains every point glued to one of its points. -/
theorem IsGlueInvariant.mem_iff_of_mem_pointClass {P : τ → Set (Point N)}
    (hP : IsGlueInvariant g P) {t s : τ} {p x : Point N} (h : x ∈ pointClass g (t, p) s) :
    x ∈ P s ↔ p ∈ P t := by
  have key : ∀ u v : τ × Point N, EqvGen (PointGlued g) u v → (v.2 ∈ P v.1 ↔ u.2 ∈ P u.1) := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨a, ha, rfl⟩ := h
      exact (hP (u.1, a) u.2 ha).symm
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₂.trans h₁
  exact key _ _ h

/-- The part of one family outside another respects the gluing. -/
theorem IsGlueInvariant.diff {P R : τ → Set (Point N)} (hP : IsGlueInvariant g P)
    (hR : IsGlueInvariant g R) : IsGlueInvariant g fun t => P t \ R t :=
  fun f p hp => and_congr (hP f p hp) (not_congr (hR f p hp))

namespace State

variable {Q : State g N}

/-- Filling twice depends only on all the points filled. -/
theorem fill_fill_congr {P R P' R' : τ → Set (Point N)} (hP : IsGlueInvariant g P)
    (hR : IsGlueInvariant g R) (hP' : IsGlueInvariant g P') (hR' : IsGlueInvariant g R')
    (h : ∀ t p, p ∈ Q.pts t ∨ p ∈ P t ∨ p ∈ R t ↔ p ∈ Q.pts t ∨ p ∈ P' t ∨ p ∈ R' t) :
    (Q.fill P hP).fill R hR = (Q.fill P' hP').fill R' hR' := by
  have key : ∀ {P R P' R' : τ → Set (Point N)} (hP : IsGlueInvariant g P)
      (hR : IsGlueInvariant g R) (hP' : IsGlueInvariant g P') (hR' : IsGlueInvariant g R'),
      (∀ t p, p ∈ P t ∨ p ∈ R t → p ∈ Q.pts t ∨ p ∈ P' t ∨ p ∈ R' t) →
      (Q.fill P hP).fill R hR ≤ (Q.fill P' hP').fill R' hR' := by
    intro P R P' R' hP hR hP' hR' hsub
    have hpts : ∀ t p, p ∈ P t ∨ p ∈ R t → p ∈ ((Q.fill P' hP').fill R' hR').pts t :=
      fun t p hp => (mem_fill_pts _ hR').2 ((hsub t p hp).elim
        (fun e => Or.inl ((mem_fill_pts _ hP').2 (Or.inl e)))
        (Or.imp_left fun e => (mem_fill_pts _ hP').2 (Or.inr e)))
    refine (fill_le_iff _ hR).2 ⟨(fill_le_iff _ hP).2 ⟨(Q.le_fill hP').trans (le_fill _ hR'), ?_⟩,
      fun t p hp => hpts t p (Or.inr hp)⟩
    exact fun t p hp => hpts t p (Or.inl hp)
  exact le_antisymm (key hP hR hP' hR' fun t p hp => (h t p).1 (Or.inr hp))
    (key hP' hR' hP hR fun t p hp => (h t p).2 (Or.inr hp))

variable {P : τ → Set (Point N)}

namespace IsEndMove

variable (h : Q.IsEndMove P)

open scoped Classical in
/-- A moved point is sent to its coloured neighbour, every other point to itself. -/
noncomputable def settle (t : τ) (p : Point N) : Point N :=
  if hp : p ∈ P t then (h.exists_behind hp).choose else p

/-- Points that are not moved stay. -/
theorem settle_of_notMem {t : τ} {p : Point N} (hp : p ∉ P t) : h.settle t p = p :=
  dif_neg hp

/-- A moved point goes to a coloured neighbour. -/
theorem settle_spec {t : τ} {p : Point N} (hp : p ∈ P t) :
    p.Adj (h.settle t p) ∧ h.settle t p ∈ Q.pts t := by
  rw [settle, dif_pos hp]
  exact (h.exists_behind hp).choose_spec

/-- A coloured neighbour of a moved point is where it goes. -/
theorem settle_eq {t : τ} {p u : Point N} (hp : p ∈ P t) (hu : p.Adj u) (huY : u ∈ Q.pts t) :
    h.settle t p = u :=
  h.eq_of_coloured hp (h.settle_spec hp).1 hu (h.settle_spec hp).2 huY

/-- Points coloured after the move go to coloured points. -/
theorem settle_mem {t : τ} {p : Point N} (hp : p ∈ (Q.fill P h.1).pts t) :
    h.settle t p ∈ Q.pts t := by
  by_cases hP : p ∈ P t
  · exact (h.settle_spec hP).2
  · rw [h.settle_of_notMem hP]
    exact ((mem_fill_pts _ h.1).1 hp).resolve_right hP

/-- Points of a face go to points of the face. -/
theorem settle_onFace {t : τ} {a : Fin 4} {p : Point N} (hp : p.OnFace a) :
    (h.settle t p).OnFace a := by
  by_cases hP : p ∈ P t
  · exact hp.of_adj (h.settle_spec hP).1 (h.2 t p hP).2.1
  · rwa [h.settle_of_notMem hP]

/-- A coloured point lies in the region of the point it goes to. -/
theorem rel_settle {f : τ × Fin 4} {p : Point N} (hp : p.OnFace f.2)
    (hpY : p ∈ (Q.fill P h.1).pts f.1) :
    (Q.fill P h.1).rel f p (h.settle f.1 p) := by
  by_cases hP : p ∈ P f.1
  · exact (Q.fill P h.1).rel_adj f _ _ hp (h.settle_onFace hp) (h.settle_spec hP).1 hpY
      ((mem_fill_pts _ h.1).2 (Or.inl (h.settle_spec hP).2))
  · rw [h.settle_of_notMem hP]
    exact (Q.fill P h.1).rel_refl f p hp hpY

/-- **The regions after the move** are those before, read through `settle`. -/
theorem rel_iff_settle {f : τ × Fin 4} {p r : Point N} :
    (Q.fill P h.1).rel f p r ↔ p.OnFace f.2 ∧ r.OnFace f.2 ∧ p ∈ (Q.fill P h.1).pts f.1 ∧
      r ∈ (Q.fill P h.1).pts f.1 ∧ Q.rel f (h.settle f.1 p) (h.settle f.1 r) := by
  constructor
  · intro hpr
    obtain ⟨hp, hr, hpY, hrY⟩ := (Q.fill P h.1).rel_mem' hpr
    refine ⟨hp, hr, hpY, hrY, ?_⟩
    have key : ∀ {x y}, EqvGen (Q.FillStep P f) x y →
        h.settle f.1 x = h.settle f.1 y ∨ Q.rel f (h.settle f.1 x) (h.settle f.1 y) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        rcases hxy with hxy | ⟨hx, hy, hadj, hxm, hym⟩
        · obtain ⟨-, -, hxY, hyY⟩ := Q.rel_mem' hxy
          rw [h.settle_of_notMem (h.notMem_of_mem hxY), h.settle_of_notMem (h.notMem_of_mem hyY)]
          exact Or.inr hxy
        by_cases hxP : x ∈ P f.1
        · rcases hym with hyY | hyP
          · rw [h.settle_eq hxP hadj hyY, h.settle_of_notMem (h.notMem_of_mem hyY)]
            exact Or.inl rfl
          · -- two moved points are no neighbours
            obtain ⟨v, hv, hvY, hvP⟩ := h.exists_beyond hxP
            exact absurd (h.eq_of_uncoloured hxP hv hadj hvY (h.2 _ _ hyP).1 ▸ hyP) hvP
        · have hxY := hxm.resolve_right hxP
          rw [h.settle_of_notMem hxP]
          rcases hym with hyY | hyP
          · rw [h.settle_of_notMem (h.notMem_of_mem hyY)]
            exact Or.inr (Q.rel_adj f x y hx hy hadj hxY hyY)
          · exact Or.inl (h.settle_eq hyP hadj.symm hxY).symm
      | refl x => exact Or.inl rfl
      | symm x y _ ih => exact ih.imp Eq.symm (Q.rel_symm f _ _)
      | trans x y z _ _ ih ih' =>
        rcases ih with e | e
        · rwa [e]
        · rcases ih' with e' | e'
          · exact Or.inr (e' ▸ e)
          · exact Or.inr (Q.rel_trans f _ _ _ e e')
    rcases key ((Q.rel_fill_iff h.1).1 hpr).2.2 with e | e
    · rw [← e]
      exact Q.rel_refl f _ (h.settle_onFace hp) (h.settle_mem hpY)
    · exact e
  · rintro ⟨hp, hr, hpY, hrY, e⟩
    exact (Q.fill P h.1).rel_trans f _ _ _ (h.rel_settle hp hpY) ((Q.fill P h.1).rel_trans f _ _ _
      ((Q.le_fill h.1).2 _ _ _ e) ((Q.fill P h.1).rel_symm f _ _ (h.rel_settle hr hrY)))

include h in
/-- The move may be undone on the other side. -/
theorem dual : (Q.fill P h.1).dual.IsEndMove P := by
  refine ⟨h.1, fun t p hp => ⟨fun e => e ((mem_fill_pts _ h.1).2 (Or.inr hp)), (h.2 t p hp).2.1,
    ?_⟩⟩
  obtain ⟨-, -, u, v, hu, hv, huY, hvY, hvP⟩ := h.2 t p hp
  exact ⟨v, u, hv, hu, fun e => ((mem_fill_pts _ h.1).1 e).elim hvY hvP,
    fun e => e ((mem_fill_pts _ h.1).2 (Or.inl huY)), h.notMem_of_mem huY⟩

include h in
/-- Undoing the move on the other side gives the other side back. -/
theorem fill_dual : (Q.fill P h.1).dual.fill P h.1 = Q.dual := by
  set R := (Q.fill P h.1).dual.fill P h.1
  have hpts : ∀ t p, p ∈ R.pts t ↔ p ∉ Q.pts t := by
    intro t p
    rw [mem_fill_pts, mem_dual_pts, mem_fill_pts]
    constructor
    · rintro (e | e)
      · exact fun e' => e (Or.inl e')
      · exact (h.2 t p e).1
    · intro e
      by_cases hP : p ∈ P t
      · exact Or.inr hP
      · exact Or.inl fun e' => e'.elim e hP
  refine le_antisymm ((fill_le_iff _ h.1).2
    ⟨dual_anti (Q.le_fill h.1), fun t p hp => (h.2 t p hp).1⟩)
    ⟨fun t p hp => (hpts t p).2 hp, fun f x y hxy => ?_⟩
  -- every uncoloured point has one in its region that is not moved
  have out : ∀ z : Point N, z.OnFace f.2 → z ∉ Q.pts f.1 → ∃ w : Point N, w.OnFace f.2 ∧
      w ∉ P f.1 ∧ R.rel f z w ∧ Q.dual.rel f z w := by
    intro z hz hzY
    by_cases hP : z ∈ P f.1
    · obtain ⟨v, hv, hvY, hvP⟩ := h.exists_beyond hP
      have hvf := hz.of_adj hv (h.2 _ _ hP).2.1
      exact ⟨v, hvf, hvP, R.rel_adj f z v hz hvf hv ((hpts _ _).2 hzY) ((hpts _ _).2 hvY),
        Q.dual.rel_adj f z v hz hvf hv hzY hvY⟩
    · exact ⟨z, hz, hP, R.rel_refl f z hz ((hpts _ _).2 hzY), Q.dual.rel_refl f z hz hzY⟩
  obtain ⟨hx, hy, hxY, hyY⟩ := Q.dual.rel_mem' hxy
  obtain ⟨x', -, hxP, hxR, hxQ⟩ := out x hx hxY
  obtain ⟨y', -, hyP, hyR, hyQ⟩ := out y hy hyY
  refine R.rel_trans f _ _ _ hxR (R.rel_trans f _ _ _ ?_ (R.rel_symm f _ _ hyR))
  refine (le_fill _ h.1).2 f x' y' ?_
  rw [Q.dual_fill]
  exact ⟨Q.dual.rel_trans f _ _ _ (Q.dual.rel_symm f _ _ hxQ)
    (Q.dual.rel_trans f _ _ _ hxy hyQ), hxP, hyP⟩

/-- **A gap after the move** for a gap before: the same points up to the moved ones. -/
theorem exists_gap_after {t : τ} {p r : Point N} (hg : Q.IsGap t p r) :
    ∃ p' r', (Q.fill P h.1).IsGap t p' r' ∧ h.settle t p' = p ∧ h.settle t r' = r ∧
      (∀ z, Point.StrictBetween p' z r' → Point.StrictBetween p z r) ∧
      ∀ z, Point.StrictBetween p z r → Point.StrictBetween p' z r' ∨ z ∈ P t := by
  classical
  obtain ⟨q, a, b, hab, h0, hpq, hqr⟩ := hg.exists_between
  have hp0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 := fun c hca hcb => (h0 c hca hcb).1
  have hr0 : ∀ c, c ≠ a → c ≠ b → r.1 c = 0 := fun c hca hcb => (h0 c hca hcb).2.2
  have hin : ∀ z, Point.StrictBetween p z r ↔
      (∀ c, c ≠ a → c ≠ b → z.1 c = 0) ∧ p.1 b < z.1 b ∧ z.1 b < r.1 b := fun z =>
    Point.strictBetween_iff_of_lt hab (fun c hca hcb => ⟨hp0 c hca hcb, hr0 c hca hcb⟩)
      (hpq.trans hqr)
  have hrN := r.le_succ b
  obtain ⟨u, hu0, hub⟩ := Point.exists_of_weight (N := N) hab
    (show p.1 b + 1 ≤ N + 1 by omega)
  obtain ⟨w, hw0, hwb⟩ := Point.exists_of_weight (N := N) hab
    (show r.1 b - 1 ≤ N + 1 by omega)
  have hpu : p.Adj u := Point.adj_of_weight hab hp0 hu0 (by omega)
  have hwr : w.Adj r := Point.adj_of_weight hab hw0 hr0 (by omega)
  -- a moved point of the gap is next to an end
  have hmoved : ∀ z, Point.StrictBetween p z r → z ∈ P t →
      z = u ∧ h.settle t z = p ∨ z = w ∧ h.settle t z = r := by
    intro z hz hzP
    obtain ⟨hz0, hz1, hz2⟩ := (hin z).1 hz
    obtain ⟨hadj, hY⟩ := h.settle_spec hzP
    have hstep := (Point.weight_of_adj hab hz0 (h.2 t z hzP).2.1 hadj).2
    rcases hg.eq_or_eq_of_adj hz hadj hY with e | e <;> rw [e] at hstep
    · exact Or.inl ⟨Point.eq_of_edge hab hz0 hu0 (by omega), e⟩
    · exact Or.inr ⟨Point.eq_of_edge hab hz0 hw0 (by omega), e⟩
  -- not every point of the gap is moved
  obtain ⟨v, hv, hvP⟩ : ∃ v, Point.StrictBetween p v r ∧ v ∉ P t := by
    by_cases hqP : q ∈ P t
    · obtain ⟨v, hadj, hvY, hvP⟩ := h.exists_beyond hqP
      obtain ⟨hv0, hv1, hv2⟩ := hadj.onEdge hab h0 hpq hqr
      refine ⟨v, (hin v).2 ⟨hv0, lt_of_le_of_ne hv1 fun e => hvY ?_,
        lt_of_le_of_ne hv2 fun e => hvY ?_⟩, hvP⟩
      · exact Point.eq_of_edge hab hp0 hv0 e ▸ hg.left_mem
      · exact Point.eq_of_edge hab hv0 hr0 e ▸ hg.right_mem
    · exact ⟨q, ⟨a, b, hab, h0, hpq, hqr⟩, hqP⟩
  obtain ⟨hv0, hv1, hv2⟩ := (hin v).1 hv
  -- the ends
  obtain ⟨p', hp'⟩ : ∃ x, x = if u ∈ P t then u else p := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ x, x = if w ∈ P t then w else r := ⟨_, rfl⟩
  have hP' : (∀ c, c ≠ a → c ≠ b → p'.1 c = 0) ∧ p' ∈ (Q.fill P h.1).pts t ∧
      h.settle t p' = p ∧ p.1 b ≤ p'.1 b ∧ p'.1 b < v.1 b ∧
        (u ∈ P t → p' = u) ∧ (∀ z : Point N, p'.1 b < z.1 b → u ∈ P t → z ≠ u) := by
    by_cases hu : u ∈ P t
    · rw [hp', if_pos hu]
      have hne : v.1 b ≠ u.1 b := fun e => hvP (Point.eq_of_edge hab hv0 hu0 e ▸ hu)
      exact ⟨hu0, (mem_fill_pts _ h.1).2 (Or.inr hu), h.settle_eq hu hpu.symm hg.left_mem,
        by omega, by omega, fun _ => rfl, fun z hz _ e => by rw [e] at hz; omega⟩
    · rw [hp', if_neg hu]
      exact ⟨hp0, (mem_fill_pts _ h.1).2 (Or.inl hg.left_mem),
        h.settle_of_notMem (h.notMem_of_mem hg.left_mem), le_rfl, hv1, fun e => absurd e hu,
        fun z _ e => absurd e hu⟩
  have hR' : (∀ c, c ≠ a → c ≠ b → r'.1 c = 0) ∧ r' ∈ (Q.fill P h.1).pts t ∧
      h.settle t r' = r ∧ r'.1 b ≤ r.1 b ∧ v.1 b < r'.1 b ∧
        (w ∈ P t → r' = w) ∧ (∀ z : Point N, z.1 b < r'.1 b → w ∈ P t → z ≠ w) := by
    by_cases hw : w ∈ P t
    · rw [hr', if_pos hw]
      have hne : v.1 b ≠ w.1 b := fun e => hvP (Point.eq_of_edge hab hv0 hw0 e ▸ hw)
      exact ⟨hw0, (mem_fill_pts _ h.1).2 (Or.inr hw), h.settle_eq hw hwr hg.right_mem,
        by omega, by omega, fun _ => rfl, fun z hz _ e => by rw [e] at hz; omega⟩
    · rw [hr', if_neg hw]
      exact ⟨hr0, (mem_fill_pts _ h.1).2 (Or.inl hg.right_mem),
        h.settle_of_notMem (h.notMem_of_mem hg.right_mem), le_rfl, hv2, fun e => absurd e hw,
        fun z _ e => absurd e hw⟩
  obtain ⟨hp'0, hp'Y, hp's, hp'b, hp'v, hp'u, hnu⟩ := hP'
  obtain ⟨hr'0, hr'Y, hr's, hr'b, hr'v, hr'w, hnw⟩ := hR'
  have hin' : ∀ z, Point.StrictBetween p' z r' ↔
      (∀ c, c ≠ a → c ≠ b → z.1 c = 0) ∧ p'.1 b < z.1 b ∧ z.1 b < r'.1 b := fun z =>
    Point.strictBetween_iff_of_lt hab (fun c hca hcb => ⟨hp'0 c hca hcb, hr'0 c hca hcb⟩)
      (hp'v.trans hr'v)
  have hsub : ∀ z, Point.StrictBetween p' z r' → Point.StrictBetween p z r := fun z hz => by
    obtain ⟨hz0, hz1, hz2⟩ := (hin' z).1 hz
    exact (hin z).2 ⟨hz0, by omega, by omega⟩
  refine ⟨p', r', ⟨hp'Y, hr'Y, ⟨v, (hin' v).2 ⟨hv0, hp'v, hr'v⟩⟩, fun z hz e => ?_⟩, hp's, hr's,
    hsub, fun z hz => ?_⟩
  · rcases (mem_fill_pts _ h.1).1 e with e | e
    · exact hg.notMem_of_between z (hsub z hz) e
    obtain ⟨-, hz1, hz2⟩ := (hin' z).1 hz
    rcases hmoved z (hsub z hz) e with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hnu z hz1 e rfl
    · exact hnw z hz2 e rfl
  · refine or_iff_not_imp_right.2 fun hzP => ?_
    obtain ⟨hz0, hz1, hz2⟩ := (hin z).1 hz
    refine (hin' z).2 ⟨hz0, ?_, ?_⟩
    · by_cases hu : u ∈ P t
      · have hne : z.1 b ≠ u.1 b := fun e => hzP (Point.eq_of_edge hab hz0 hu0 e ▸ hu)
        rw [hp'u hu]
        omega
      · rwa [hp', if_neg hu]
    · by_cases hw : w ∈ P t
      · have hne : z.1 b ≠ w.1 b := fun e => hzP (Point.eq_of_edge hab hz0 hw0 e ▸ hw)
        rw [hr'w hw]
        omega
      · rwa [hr', if_neg hw]

/-- **A gap before the move** for a gap after: between the points the ends go to. -/
theorem exists_gap_before {t : τ} {p r : Point N} (hg : (Q.fill P h.1).IsGap t p r) :
    Q.IsGap t (h.settle t p) (h.settle t r) ∧
      (∀ z, Point.StrictBetween p z r →
        Point.StrictBetween (h.settle t p) z (h.settle t r)) ∧
      ∀ z, Point.StrictBetween (h.settle t p) z (h.settle t r) →
        Point.StrictBetween p z r ∨ z ∈ P t := by
  classical
  obtain ⟨q, a, b, hab, h0, hpq, hqr⟩ := hg.exists_between
  have hp0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 := fun c hca hcb => (h0 c hca hcb).1
  have hr0 : ∀ c, c ≠ a → c ≠ b → r.1 c = 0 := fun c hca hcb => (h0 c hca hcb).2.2
  have hin : ∀ z, Point.StrictBetween p z r ↔
      (∀ c, c ≠ a → c ≠ b → z.1 c = 0) ∧ p.1 b < z.1 b ∧ z.1 b < r.1 b := fun z =>
    Point.strictBetween_iff_of_lt hab (fun c hca hcb => ⟨hp0 c hca hcb, hr0 c hca hcb⟩)
      (hpq.trans hqr)
  have hout : ∀ x, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) → x ∈ Q.pts t →
      ¬ (p.1 b < x.1 b ∧ x.1 b < r.1 b) := fun x hx0 hxY e =>
    hg.notMem_of_between x ((hin x).2 ⟨hx0, e⟩) ((mem_fill_pts _ h.1).2 (Or.inl hxY))
  -- the ends go outwards
  have hp' : (∀ c, c ≠ a → c ≠ b → (h.settle t p).1 c = 0) ∧
      (p ∈ P t ∧ (h.settle t p).1 b + 1 = p.1 b ∨ h.settle t p = p) := by
    by_cases hP : p ∈ P t
    · obtain ⟨hadj, hY⟩ := h.settle_spec hP
      obtain ⟨e0, e⟩ := Point.weight_of_adj hab hp0 (h.2 t p hP).2.1 hadj
      exact ⟨e0, Or.inl ⟨hP, e.resolve_left fun e' => hout _ e0 hY ⟨by omega, by omega⟩⟩⟩
    · rw [h.settle_of_notMem hP]
      exact ⟨hp0, Or.inr rfl⟩
  have hr' : (∀ c, c ≠ a → c ≠ b → (h.settle t r).1 c = 0) ∧
      (r ∈ P t ∧ (h.settle t r).1 b = r.1 b + 1 ∨ h.settle t r = r) := by
    by_cases hP : r ∈ P t
    · obtain ⟨hadj, hY⟩ := h.settle_spec hP
      obtain ⟨e0, e⟩ := Point.weight_of_adj hab hr0 (h.2 t r hP).2.1 hadj
      exact ⟨e0, Or.inl ⟨hP, e.resolve_right fun e' => hout _ e0 hY ⟨by omega, by omega⟩⟩⟩
    · rw [h.settle_of_notMem hP]
      exact ⟨hr0, Or.inr rfl⟩
  obtain ⟨hp'0, hp'⟩ := hp'
  obtain ⟨hr'0, hr'⟩ := hr'
  have hp'b : (h.settle t p).1 b ≤ p.1 b := by
    rcases hp' with ⟨-, e⟩ | e
    · omega
    · rw [e]
  have hr'b : r.1 b ≤ (h.settle t r).1 b := by
    rcases hr' with ⟨-, e⟩ | e
    · omega
    · rw [e]
  have hin' : ∀ z, Point.StrictBetween (h.settle t p) z (h.settle t r) ↔
      (∀ c, c ≠ a → c ≠ b → z.1 c = 0) ∧ (h.settle t p).1 b < z.1 b ∧
        z.1 b < (h.settle t r).1 b := fun z =>
    Point.strictBetween_iff_of_lt hab (fun c hca hcb => ⟨hp'0 c hca hcb, hr'0 c hca hcb⟩)
      (by omega)
  have hsub : ∀ z, Point.StrictBetween p z r →
      Point.StrictBetween (h.settle t p) z (h.settle t r) := fun z hz => by
    obtain ⟨hz0, hz1, hz2⟩ := (hin z).1 hz
    exact (hin' z).2 ⟨hz0, by omega, by omega⟩
  have hsplit : ∀ z, Point.StrictBetween (h.settle t p) z (h.settle t r) →
      Point.StrictBetween p z r ∨ z ∈ P t := fun z hz => by
    obtain ⟨hz0, hz1, hz2⟩ := (hin' z).1 hz
    by_cases e1 : z.1 b ≤ p.1 b
    · rcases hp' with ⟨hP, e⟩ | e
      · exact Or.inr (Point.eq_of_edge hab hp0 hz0 (by omega) ▸ hP)
      · rw [e] at hz1
        omega
    by_cases e2 : r.1 b ≤ z.1 b
    · rcases hr' with ⟨hP, e⟩ | e
      · exact Or.inr (Point.eq_of_edge hab hr0 hz0 (by omega) ▸ hP)
      · rw [e] at hz2
        omega
    exact Or.inl ((hin z).2 ⟨hz0, by omega, by omega⟩)
  refine ⟨⟨h.settle_mem hg.left_mem, h.settle_mem hg.right_mem,
    ⟨q, hsub q ⟨a, b, hab, h0, hpq, hqr⟩⟩, fun z hz e => ?_⟩, hsub, hsplit⟩
  rcases hsplit z hz with e' | e'
  · exact hg.notMem_of_between z e' ((mem_fill_pts _ h.1).2 (Or.inl e))
  · exact (h.2 t z e').1 e

/-- Corresponding gaps lead to states that differ by moving ends. -/
theorem fillGap_eq {t : τ} {p r p' r' : Point N} (hg : Q.IsGap t p r)
    (hsub : ∀ z, Point.StrictBetween p' z r' → Point.StrictBetween p z r)
    (hsplit : ∀ z, Point.StrictBetween p z r → Point.StrictBetween p' z r' ∨ z ∈ P t) :
    ∃ hQ : (Q.fillGap t p r).IsEndMove fun s => P s \ gapPoints g t p r s,
      (Q.fill P h.1).fillGap t p' r' = (Q.fillGap t p r).fill _ hQ.1 := by
  have hQ : (Q.fillGap t p r).IsEndMove fun s => P s \ gapPoints g t p r s := by
    refine ⟨h.1.diff (isGlueInvariant_gapPoints t p r), fun s x ⟨hxP, hxG⟩ =>
      ⟨fun e => ((mem_fill_pts _ _).1 e).elim (h.2 s x hxP).1 hxG, (h.2 s x hxP).2.1, ?_⟩⟩
    obtain ⟨-, -, u, v, hu, hv, huY, hvY, hvP⟩ := h.2 s x hxP
    refine ⟨u, v, hu, hv, (mem_fill_pts _ _).2 (Or.inl huY), fun e => ?_, fun e => hvP e.1⟩
    refine ((mem_fill_pts _ _).1 e).elim hvY fun e' => ?_
    exact ((mem_fill_pts _ _).1 (hg.mem_fillGap_of_adj e' hv.symm)).elim (h.2 s x hxP).1 hxG
  refine ⟨hQ, ?_⟩
  have hmem : ∀ {p r : Point N} (s : τ) (x : Point N), x ∈ gapPoints g t p r s ↔
      ∃ z, Point.StrictBetween p z r ∧ x ∈ pointClass g (t, z) s := by
    simp only [gapPoints, Set.mem_iUnion, exists_prop, implies_true]
  refine fill_fill_congr _ _ _ _ fun s x => ?_
  simp only [hmem, Set.mem_sdiff]
  constructor
  · rintro (e | e | ⟨z, hz, e⟩)
    · exact Or.inl e
    · by_cases hG : ∃ z, Point.StrictBetween p z r ∧ x ∈ pointClass g (t, z) s
      · exact Or.inr (Or.inl hG)
      · exact Or.inr (Or.inr ⟨e, hG⟩)
    · exact Or.inr (Or.inl ⟨z, hsub z hz, e⟩)
  · rintro (e | ⟨z, hz, e⟩ | ⟨e, -⟩)
    · exact Or.inl e
    · rcases hsplit z hz with e' | e'
      · exact Or.inr (Or.inr ⟨z, e', e⟩)
      · exact Or.inr (Or.inl ((h.1.mem_iff_of_mem_pointClass e).2 e'))
    · exact Or.inr (Or.inl e)

end IsEndMove

end State

end NormalSurfaces
