/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bigons
import Canon.Lemmas.NormalSurfaces.Confluence.ForkSame
import Canon.Lemmas.NormalSurfaces.Confluence.GapBand
import Canon.Lemmas.NormalSurfaces.Confluence.Slide
import Canon.Lemmas.NormalSurfaces.Pattern.BandEnds

/-!
# Bigons across a flip

A bigon may be read from the other side of its face.  The run inside a bigon of the other side is
a region by itself, so a band kills the bigon only by joining that run.  A bigon that a band makes
can be made in the next face as well, as its ends can be joined before the band.

* `NormalSurfaces.State.IsBigon.partner`: a bigon from the other side of its face.
* `NormalSurfaces.State.IsBigon.strictBetween_of_band`: the band that kills a bigon.
* `NormalSurfaces.State.exists_flip_of_bigon_band`: the same bigon in the next face.
* `NormalSurfaces.State.LinkedBelow.dual`: linking has no colour.

This file contains lemmas and auxiliary definitions only.
-/

open Relation StateCircles FlagSurface

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- A gap of a face may be read from the other side of the face, with the same points. -/
theorem IsGap.partner {f : τ × Fin 4} {p r : Point N} (h : Q.IsGap f.1 p r) (hp : p.OnFace f.2)
    (hr : r.OnFace f.2) :
    Q.IsGap (g.partner f).1 (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) ∧
      gapPoints g (g.partner f).1 (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) =
        gapPoints g f.1 p r := by
  have back : ∀ x : Point N, (x.map (g.vertexMap f)).map (g.vertexMap (g.partner f)) = x :=
    fun x => by rw [g.vertexMap_partner, Point.map_inv_map]
  have fwd : ∀ x : Point N, (x.map (g.vertexMap (g.partner f))).map (g.vertexMap f) = x :=
    fun x => by rw [g.vertexMap_partner, ← Point.map_mul, mul_inv_cancel, Point.map_one]
  have hon : ∀ {q : Point N}, Point.StrictBetween p q r → q.OnFace f.2 := by
    rintro q ⟨a, b, hab, h0, h1, h2⟩
    have hs := Point.weight_add hab fun c ha hb => (h0 c ha hb).1
    have hp' : p.1 f.2 = 0 := hp
    have hr' : r.1 f.2 = 0 := hr
    exact (h0 f.2 (fun e => by have := r.le_succ b; rw [e] at hp' hr'; omega)
      fun e => by rw [e] at hp' hr'; omega).2.1
  have hgap : Q.IsGap (g.partner f).1 (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) := by
    refine ⟨(Q.mem_map f p hp).1 h.left_mem, (Q.mem_map f r hr).1 h.right_mem,
      h.exists_between.imp' (Point.map (g.vertexMap f)) fun q hq => hq.map _, fun q hq hqY => ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w : Point N, w.map (g.vertexMap f) = q := ⟨_, fwd q⟩
    have hw : Point.StrictBetween p w r := by
      simpa [back] using hq.map (g.vertexMap (g.partner f))
    exact h.notMem_of_between w hw ((Q.mem_map f w (hon hw)).2 hqY)
  refine ⟨hgap, ?_⟩
  obtain ⟨q, hq⟩ := h.exists_between
  rcases hgap.gapPoints_eq_or_disjoint h with e | e
  · exact e
  · exact absurd ((isGlueInvariant_gapPoints f.1 p r f q (hon hq)).1 (IsGap.mem_gapPoints hq))
      (Set.disjoint_left.1 (e _) (IsGap.mem_gapPoints (hq.map (g.vertexMap f))))

/-- **A bigon may be read from the other side of its face.** -/
theorem IsBigon.partner {f : τ × Fin 4} {p r : Point N} (h : Q.IsBigon f p r) :
    Q.IsBigon (g.partner f) (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) ∧
      Q.fillGap (g.partner f).1 (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) =
        Q.fillGap f.1 p r := by
  obtain ⟨hgap, e⟩ := h.isGap.partner (Q.rel_mem' h.rel).1 (Q.rel_mem' h.rel).2.1
  exact ⟨⟨hgap, Q.rel_map f p r h.rel⟩, by simp only [fillGap, e]⟩

/-- Regions of the other points stay outside the run inside a bigon of the other side. -/
theorem strictBetween_iff_of_dualRel {f : τ × Fin 4} {u v a b : Point N}
    (huv : Q.dualRel f u v) (hd : ∃ q, Point.StrictBetween u q v) (hab : Q.rel f a b) :
    Point.StrictBetween u a v ↔ Point.StrictBetween u b v := by
  obtain ⟨q, i, j, hij, h0, h1, h2⟩ := hd
  obtain ⟨hu, hv, huX, hvX, hs⟩ := huv
  have hu' : u.1 f.2 = 0 := hu
  have hv' : v.1 f.2 = 0 := hv
  have hsu := Point.weight_add hij fun c hc hc' => (h0 c hc hc').1
  have := v.le_succ j
  obtain ⟨haF, hbF, haY, hbY⟩ := Q.rel_mem' hab
  refine (Point.sameSide_edge_iff hij (fun e => by rw [e] at hu' hv'; omega)
    (fun e => by rw [e] at hu' hv'; omega) (fun c hc hc' => (h0 c hc hc').1)
    (fun c hc hc' => (h0 c hc hc').2.2) (by omega) haF hbF (fun e => huX (e ▸ haY))
    (fun e => hvX (e ▸ haY)) (fun e => huX (e ▸ hbY)) fun e => hvX (e ▸ hbY)).1 (hs a b hab)

/-- **A band that kills a bigon of the other side joins the run inside it.** -/
theorem IsBigon.strictBetween_of_band {f : τ × Fin 4} {u v x y : Point N}
    (h : Q.dual.IsBigon f u v) (hR : IsBandAt Q R f x y) (hkill : ¬ R.dual.rel f u v) :
    Point.StrictBetween u x v ∨ Point.StrictBetween u y v := by
  obtain ⟨hu, hv, huX, hvX, -⟩ : Q.dualRel f u v := h.rel
  by_contra hno
  rw [not_or] at hno
  refine hkill ⟨hu, hv, hR.pts_eq ▸ huX, hR.pts_eq ▸ hvX, fun a b hab => ?_⟩
  have iff_of := fun {a b : Point N} => strictBetween_iff_of_dualRel (Q := Q) (a := a) (b := b)
    h.rel h.isGap.exists_between
  have hiff : Point.StrictBetween u a v ↔ Point.StrictBetween u b v := by
    rcases (hR.rel_iff a b).1 hab with e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact iff_of e
    · exact iff_of_false (fun e => hno.1 ((iff_of e₁).1 e)) fun e => hno.2 ((iff_of e₂).2 e)
    · exact iff_of_false (fun e => hno.2 ((iff_of e₁).1 e)) fun e => hno.1 ((iff_of e₂).2 e)
  obtain ⟨haF, hbF, haY, hbY⟩ := R.rel_mem' hab
  rw [hR.pts_eq] at haY hbY
  obtain ⟨q, i, j, hij, h0, h1, h2⟩ := h.isGap.exists_between
  have hu' : u.1 f.2 = 0 := hu
  have hv' : v.1 f.2 = 0 := hv
  have hsu := Point.weight_add hij fun c hc hc' => (h0 c hc hc').1
  have := v.le_succ j
  exact (Point.sameSide_edge_iff hij (fun e => by rw [e] at hu' hv'; omega)
    (fun e => by rw [e] at hu' hv'; omega) (fun c hc hc' => (h0 c hc hc').1)
    (fun c hc hc' => (h0 c hc hc').2.2) (by omega) haF hbF (fun e => huX (e ▸ haY))
    (fun e => hvX (e ▸ haY)) (fun e => huX (e ▸ hbY)) fun e => hvX (e ▸ hbY)).2 hiff

/-- A band between the regions of the ends of a gap that it makes a bigon is one between the
ends. -/
theorem IsBandAt.congr_of_rel {f : τ × Fin 4} {x y p r : Point N} (h : IsBandAt Q R f x y)
    (hne : ¬ Q.rel f p r) (hrel : R.rel f p r) : IsBandAt Q R f p r := by
  rcases ((h.rel_iff p r).1 hrel).resolve_left hne with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact h.congr (Q.rel_symm _ _ _ e₁) e₂
  · have h' : IsBandAt Q R f y x := ⟨h.rel_right, h.rel_left,
      fun e => h.not_rel (Q.rel_symm _ _ _ e), h.pts_eq, h.rel_eq,
      fun a b => (h.rel_iff a b).trans (or_congr_right Or.comm)⟩
    exact h'.congr (Q.rel_symm _ _ _ e₁) e₂

/-- **A bigon made by a flip can be made in the next face.**  With the spherical half in its
face, the ends of the gap can be joined before the band, so also in the other face at the edge,
unless the gap is already a bigon there. -/
theorem exists_flip_of_bigon_band [Finite τ] {t : τ} {c : Fin 4}
    {p r : Point N} (hQ : Q.IsSpherical) (hband : IsBandAt Q R (t, c) p r)
    (hh : IsHalfSpherical Q R (t, c)) (hb : R.IsBigon (t, c) p r) :
    ∃ c', c' ≠ c ∧ p.OnFace c' ∧ r.OnFace c' ∧ (Q.IsBigon (t, c') p r ∨
      ∃ Q', Flip Q Q' ∧ IsBandAt Q Q' (t, c') p r ∧ Q'.IsBigon (t, c') p r ∧
        Q'.fillGap t p r = Q.fillGap t p r) := by
  obtain ⟨hp, hr, -, -⟩ := R.rel_mem' hb.rel
  have hgap : Q.IsGap t p r := hb.isGap.congr hband.pts_eq.symm
  obtain ⟨φ, ψ, he, hφc⟩ := hgap.exists_gapEnds hp hr
  have hφ : φ.faceSlot = (t, c) := Prod.ext he.tetrahedron_left hφc
  have hψ : ψ.faceSlot = (t, c) := he.faceSlot_eq.trans hφ
  have hend : endPermOf hband.pts_eq φ = ψ := by
    have heR := he.congr hband.pts_eq
    apply (crossingCongr hband.pts_eq).injective
    rw [crossingCongr_endPermOf]
    refine Crossing.IsOtherEnd.endFlip_eq ⟨fun e => he.ne hgap
      ((crossingCongr hband.pts_eq).injective e).symm,
      heR.tetrahedron_right.trans heR.tetrahedron_left.symm, heR.face_eq, ?_,
      heR.facing hb.isGap⟩
    show R.rel φ.faceSlot φ.near ψ.near
    rw [hφ, he.near_left, he.near_right]
    exact hb.rel
  have hj : Joinable φ ψ :=
    hend ▸ hh.joinable_endPermOf (h := hband.pts_eq) hQ (Or.inl hband) hφ
  have hj' : Joinable φ.sideFlip ψ.sideFlip := by
    have side := fun χ : Q.Crossing => flagSetoid_apply₁ Q.endPerm Q.sidePerm Q.sheetPerm χ
    exact hj.imp (fun e => Setoid.trans' _
        (Setoid.symm' _ (circleSetoid_apply_right Q.endPerm Q.sidePerm φ))
        (Setoid.trans' _ e (circleSetoid_apply_right Q.endPerm Q.sidePerm ψ)))
      fun e e' => e (Setoid.trans' _ (side φ) (Setoid.trans' _ e' (Setoid.symm' _ (side ψ))))
  have he' := he.sideFlip
  refine ⟨φ.sideFlip.face, fun e => φ.sideFlip_face_ne (e.trans hφc.symm), he'.onFace.1,
      he'.onFace.2, ?_⟩
  by_cases hrel : Q.rel (t, φ.sideFlip.face) p r
  · exact Or.inl ⟨hgap, hrel⟩
  obtain ⟨Q', hQ'⟩ := exists_isBandBy φ.sideFlip ψ.sideFlip
    (he'.tetrahedron_right.trans he'.tetrahedron_left.symm) he'.face_eq (he'.facing hgap)
    (by rw [he'.tetrahedron_left, he'.near_left, he'.near_right]; exact hrel)
  have hb' : IsBandAt Q Q' (t, φ.sideFlip.face) p r := by
    have := hQ'.band
    rwa [he'.tetrahedron_left, he'.near_left, he'.near_right] at this
  exact Or.inr ⟨Q', hQ'.flip hj' hQ, hb', ⟨hgap.congr hb'.pts_eq, (hb'.rel_iff p r).2
    (Or.inr (Or.inl ⟨hb'.rel_left, hb'.rel_right⟩))⟩, hb'.fillGap_eq hgap⟩

/-- **A bigon killed from both sides of an edge folds it.**  When bands at `p, r` in a face and in
another face of the tetrahedron, glued to it, kill one bigon of the other side, the gluing fixes
their edge. -/
theorem exists_fixed_of_kills (hrev : g.HasNoReversedEdge) {t : τ} {c c' : Fin 4}
    {p r u v : Point N} (hpart : g.partner (t, c) = (t, c')) (hp : p.OnFace c) (hr : r.OnFace c)
    (hpr : ∃ q, Point.StrictBetween p q r)
    (h₁ : Point.StrictBetween u p v ∨ Point.StrictBetween u r v)
    (h₂ : Point.StrictBetween u (p.map (g.vertexMap (t, c))) v ∨
      Point.StrictBetween u (r.map (g.vertexMap (t, c))) v) :
    ∃ a b, a ≠ b ∧ (c ≠ a ∧ c ≠ b) ∧ p.OnEdge a b ∧ r.OnEdge a b ∧
      g.vertexMap (t, c) a = a ∧ g.vertexMap (t, c) b = b := by
  set σ := g.vertexMap (t, c)
  obtain ⟨q, a, b, hab, h0, hq₁, hq₂⟩ := hpr
  have hp0 : p.OnEdge a b := fun e ha hb => (h0 e ha hb).1
  have hr0 : r.OnEdge a b := fun e ha hb => (h0 e ha hb).2.2
  have hsp := hp0.add_eq hab
  have hsr := hr0.add_eq hab
  have hca : c ≠ a ∧ c ≠ b := by
    have hp' : p.1 c = 0 := hp
    have hr' : r.1 c = 0 := hr
    constructor <;> intro e <;> rw [e] at hp' hr' <;> omega
  obtain ⟨i, j, hij, huv, hu1, hu2⟩ : ∃ i j, i ≠ j ∧ (u.OnEdge i j ∧ v.OnEdge i j) ∧
      u.1 j < v.1 j ∧ (∀ {x : Point N}, Point.StrictBetween u x v →
        x.OnEdge i j ∧ x.1 i ≠ 0 ∧ x.1 j ≠ 0) := by
    rcases h₁ with h | h <;>
    · obtain ⟨i, j, hij, hh, e₁, e₂⟩ := id h
      refine ⟨i, j, hij, ⟨fun e hi hj => (hh e hi hj).1, fun e hi hj => (hh e hi hj).2.2⟩,
        by omega, fun {x} hx => ?_⟩
      obtain ⟨hx0, hx1, hx2⟩ := (Point.strictBetween_iff_of_lt hij
        (fun e hi hj => ⟨(hh e hi hj).1, (hh e hi hj).2.2⟩) (by omega)).1 hx
      have := Point.weight_add hij hx0
      have := v.le_succ j
      exact ⟨hx0, by omega, by omega⟩
  -- an inner point on the edge of `p` and `r` and on that of `u` and `v` names the edge
  have edge : ∀ {x : Point N} {k l : Fin 4}, x.OnEdge k l → Point.StrictBetween u x v →
      (i = k ∨ i = l) ∧ (j = k ∨ j = l) := fun {x k l} hx hxu => by
    obtain ⟨-, h₁, h₂⟩ := hu2 hxu
    exact ⟨by_contra fun e => h₁ (hx i (fun e' => e (Or.inl e')) fun e' => e (Or.inr e')),
      by_contra fun e => h₂ (hx j (fun e' => e (Or.inl e')) fun e' => e (Or.inr e'))⟩
  have e₁ : (i = a ∨ i = b) ∧ (j = a ∨ j = b) := h₁.elim (edge hp0) (edge hr0)
  have e₂ : (i = σ a ∨ i = σ b) ∧ (j = σ a ∨ j = σ b) :=
    h₂.elim (edge (hp0.map σ)) (edge (hr0.map σ))
  obtain ⟨hσa, hσb⟩ : σ a = a ∧ σ b = b := by
    have hne : ¬ (σ a = b ∧ σ b = a) := fun ⟨ea, eb⟩ => hrev t a b hab (by
      have := g.endPair_map (t := t) (a := c) (i := a) (j := b) hca.1 hca.2
      rw [hpart, ← show σ = g.vertexMap (t, c) from rfl, ea, eb] at this
      exact this.symm)
    have := σ.injective.ne hab
    exact (show (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a) by omega).resolve_right hne
  exact ⟨a, b, hab, hca, hp0, hr0, hσa, hσb⟩

/-- Linking has no colour. -/
theorem LinkedBelow.dual {w : ℕ} (h : LinkedBelow w Q R) : LinkedBelow w Q.dual R.dual := by
  induction h with
  | rel x y h =>
    obtain ⟨hx, hy, hxw, hyw, h⟩ := h
    have hx' := x.isSpherical_dual_iff.2 hx
    have hy' := y.isSpherical_dual_iff.2 hy
    rw [← x.weight_dual] at hxw
    rw [← y.weight_dual] at hyw
    rcases h with ⟨x', hx'', hB⟩ | hf | ⟨P, hP, rfl⟩
    · exact EqvGen.rel _ _ ⟨hx', hy', hxw, hyw,
        Or.inl ⟨x'.dual, hx''.imp (congrArg State.dual) Flip.dual, hB.dual⟩⟩
    · exact EqvGen.rel _ _ ⟨hx', hy', hxw, hyw, Or.inr (Or.inl hf.dual)⟩
    · exact EqvGen.symm _ _ (EqvGen.rel _ _
        ⟨hy', hx', hyw, hxw, Or.inr (Or.inr ⟨P, hP.dual, hP.fill_dual.symm⟩)⟩)
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact EqvGen.trans _ _ _ ih ih'

end State

end NormalSurfaces
