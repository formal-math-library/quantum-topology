/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Shrink.BandWitness
import Canon.Lemmas.NormalSurfaces.Shrink.SideLabels
import Canon.Lemmas.NormalSurfaces.Shrink.Steps
import Canon.Lemmas.NormalSurfaces.Confluence.Bigons
import Canon.Lemmas.NormalSurfaces.Confluence.EndFlip
import Canon.Lemmas.NormalSurfaces.Pattern.BandDual

/-!
# A short fill as shrinking bands and a vanishing

Round the edge of a short gap a band at the gap passes the witness to the next tetrahedron.
When the ends of the gap lie in one region of every face round the edge, the points of the gap
form one component of the other side, which then vanishes.  When the regions at a band are
joined on both sides, the labels of the component of one new side tell its two new parts apart.

* `NormalSurfaces.State.IsBandBy.isShrinkingBand`: a band with a witness shrinks.
* `NormalSurfaces.State.IsGap.isVanishing_fillGap`: the last step.
* `NormalSurfaces.State.IsShort.shrinks`: **a short fill is a chain of elementary steps.**

This file contains lemmas and auxiliary definitions only.
-/

open Relation StateCircles FlagSurface Metric

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- An interval on an edge of one tetrahedron and its image across a face that holds it. -/
def IntervalGlued (g : TetrahedralGluing τ) (u v : τ × Point N × Point N) : Prop :=
  ∃ a, u.2.1.OnFace a ∧ u.2.2.OnFace a ∧ v = ((g.partner (u.1, a)).1,
    u.2.1.map (g.vertexMap (u.1, a)), u.2.2.map (g.vertexMap (u.1, a)))

namespace State

variable {Q R : State g N}

/-- Linked points have one label, when a label is constant on the regions and across the faces. -/
theorem Linked.label_eq {L : τ × Point N → ZMod 2}
    (hglue : ∀ f p, p.OnFace f.2 → L ((g.partner f).1, p.map (g.vertexMap f)) = L (f.1, p))
    (hrel : ∀ f x y, Q.rel f x y → L (f.1, x) = L (f.1, y)) {x y : τ × Point N}
    (h : Q.Linked x y) : L x = L y := by
  induction h with
  | rel u w huw =>
    rcases huw with ⟨he, -, -, hc⟩ | ⟨a, ha, rfl⟩
    · obtain ⟨t, p⟩ := u
      obtain ⟨s, q⟩ := w
      subst he
      dsimp only at hc
      induction hc with
      | rel p q e => exact e.elim fun a e => hrel (t, a) p q e
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    · exact (hglue (u.1, a) u.2 ha).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A band with a witness shrinks the other side**, when all unions of components of spherical
states have exact parity. -/
theorem IsBandBy.isShrinkingBand [Finite τ]
    (hE : ∀ S : State g N, S.IsSpherical → S.HasExactComponents) {φ ψ : Q.Crossing}
    (h : IsBandBy Q R φ ψ) (hQ : Q.IsSpherical) (hc : Q.Conn φ.tetrahedron φ.near ψ.near) :
    Q.IsShrinkingBand R := by
  refine ⟨_, _, _, h.band, hc, fun hc' x y hxy hne hl => ?_⟩
  have hc'' : Q.Conn φ.sheetFlip.tetrahedron φ.sheetFlip.near ψ.sheetFlip.near := by
    simp only [Crossing.sheetFlip, h.tetrahedron_eq, h.face_eq]
    exact hc'
  have hsep := h.not_componentSetoid_endFlip hQ hc hc''
  have hR : R.IsSpherical := h.isSpherical
    (Or.inl (sameCurve_iff.2 ⟨h.tetrahedron_eq, hc, Q.dual.conn_of_rel h.facing⟩)) hQ
  set e := crossingCongr (Q := Q) h.band.pts_eq
  set Φ : Set R.Crossing := {χ | R.componentSetoid (e φ) χ}
  obtain ⟨L, hglue, hrel, hjump⟩ := HasExactParity.exists_label (Φ := Φ)
    (fun χ hχ => Setoid.trans' _ hχ (flagSetoid_apply₁ _ _ _ χ))
    (fun χ hχ => Setoid.trans' _ hχ (flagSetoid_apply₀ _ _ _ χ))
    (fun χ hχ => Setoid.trans' _ hχ (flagSetoid_apply₂ _ _ _ χ))
    (hE R hR Φ fun χ χ' hχ hm => Setoid.trans' _ hm hχ)
  obtain ⟨-, het, -, herel, hedual⟩ := φ.isOtherEnd_endFlip
  have h₁ : L (φ.tetrahedron, φ.near) ≠ L (φ.tetrahedron, φ.far) :=
    (hjump (e φ)).2 (R.componentSetoid.refl' (e φ))
  have h₂ : L (φ.tetrahedron, φ.endFlip.near) = L (φ.tetrahedron, φ.endFlip.far) := by
    have := mt (hjump (e φ.endFlip)).1 fun hm => hsep hm
    rw [not_not] at this
    simpa [e, crossingCongr, het] using this
  have h₃ : L (φ.tetrahedron, φ.near) = L (φ.tetrahedron, φ.endFlip.near) :=
    hrel (φ.tetrahedron, φ.face) _ _ (Or.inl (h.band.le.2 _ _ _ herel))
  obtain ⟨u, v, huv⟩ := h.band.exists_dual
  have same : ∀ {a b}, R.dual.rel (φ.tetrahedron, φ.face) a b →
      L (φ.tetrahedron, a) = L (φ.tetrahedron, b) := fun e => hrel _ _ _ (Or.inr e)
  have hdiff : L (φ.tetrahedron, u) ≠ L (φ.tetrahedron, v) := fun he => h₁ <| by
    rw [h₃, h₂]
    rcases (huv.rel_iff φ.far φ.endFlip.far).1 hedual with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact (same e).symm
    · exact (((same e).trans he).trans (same e')).symm
    · exact (((same e).trans he.symm).trans (same e')).symm
  have hxy' : L (φ.tetrahedron, x) = L (φ.tetrahedron, y) :=
    Linked.label_eq (Q := R.dual) hglue (fun f a b e => hrel f a b (Or.inr e)) hl
  rcases ((huv.rel_iff x y).1 hxy).resolve_left hne with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact hdiff (((same e).symm.trans hxy').trans (same e').symm)
  · exact hdiff (((same e).symm.trans hxy').trans (same e').symm).symm

/-- A gap is carried across a face that holds it. -/
theorem IsGap.map_face {f : τ × Fin 4} {p r : Point N} (h : Q.IsGap f.1 p r)
    (hp : p.OnFace f.2) (hr : r.OnFace f.2) :
    Q.IsGap (g.partner f).1 (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) := by
  refine ⟨(Q.mem_map f p hp).1 h.left_mem, (Q.mem_map f r hr).1 h.right_mem,
    h.exists_between.elim fun q hq => ⟨_, hq.map _⟩, fun q hq hqQ => ?_⟩
  have hq' := hq.map (g.vertexMap f)⁻¹
  rw [Point.map_inv_map, Point.map_inv_map] at hq'
  refine h.notMem_of_between _ hq' ((Q.mem_map f _ (hq'.onFace_mid hp hr)).2 ?_)
  simpa [← Point.map_mul] using hqQ

/-- The images of an interval have the same points glued to their inner points. -/
theorem gapPoints_map {f : τ × Fin 4} {p r : Point N} (hp : p.OnFace f.2) (hr : r.OnFace f.2)
    (s : τ) :
    gapPoints g (g.partner f).1 (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) s =
      gapPoints g f.1 p r s := by
  have hcls : ∀ q, Point.StrictBetween p q r →
      pointClass g ((g.partner f).1, q.map (g.vertexMap f)) s = pointClass g (f.1, q) s := by
    intro q hq
    have hg : EqvGen (PointGlued g) (f.1, q) ((g.partner f).1, q.map (g.vertexMap f)) :=
      EqvGen.rel _ _ ⟨f.2, hq.onFace_mid hp hr, rfl⟩
    ext z
    exact ⟨fun e => EqvGen.trans _ _ _ hg e, fun e => EqvGen.trans _ _ _ (EqvGen.symm _ _ hg) e⟩
  ext z
  simp only [gapPoints, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨q, hq, hz⟩ => ?_, fun ⟨q, hq, hz⟩ => ⟨_, hq.map _, hcls q hq ▸ hz⟩⟩
  have hq' := hq.map (g.vertexMap f)⁻¹
  rw [Point.map_inv_map, Point.map_inv_map] at hq'
  refine ⟨_, hq', hcls _ hq' ▸ ?_⟩
  simpa [← Point.map_mul] using hz

/-- All images of a gap are gaps with the same glued points. -/
theorem IsGap.of_intervalGlued {t : τ} {p r : Point N} (h : Q.IsGap t p r)
    {u : τ × Point N × Point N} (hu : ReflTransGen (IntervalGlued g) (t, p, r) u) :
    Q.IsGap u.1 u.2.1 u.2.2 ∧ gapPoints g u.1 u.2.1 u.2.2 = gapPoints g t p r := by
  induction hu with
  | refl => exact ⟨h, rfl⟩
  | @tail u w _ hstep ih =>
    obtain ⟨a, ha, ha', rfl⟩ := hstep
    exact ⟨IsGap.map_face (f := (u.1, a)) ih.1 ha ha',
      (funext fun s => gapPoints_map (f := (u.1, a)) ha ha' s).trans ih.2⟩

/-- A region of the other side that meets a gap between two points of one region of a face lies
in the gap. -/
theorem strictBetween_of_dualRel {t : τ} {x y z w : Point N} {c : Fin 4}
    (hr : Q.rel (t, c) x y) (hz : Point.StrictBetween x z y) (hzw : Q.dual.rel (t, c) z w) :
    Point.StrictBetween x w y := by
  obtain ⟨hzF, hwF, hzX, hwX⟩ := Q.dual.rel_mem' hzw
  obtain ⟨hxF, hyF, hxY, hyY⟩ := Q.rel_mem' hr
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hz
  have hne : c ≠ a ∧ c ≠ b := by
    have hxc : x.1 c = 0 := hxF
    have hyc : y.1 c = 0 := hyF
    have := Point.weight_add hab fun d ha hb => (h0 d ha hb).1
    have := y.le_succ b
    constructor <;> intro e <;> subst e <;> omega
  have hs : SameSide (z.key c) (w.key c) (x.key c) (y.key c) := (hzw.2.2.2.2 x y hr).flip
    (fun e => hzX (Point.key_injective hzF hxF e.symm ▸ hxY))
    (fun e => hwX (Point.key_injective hwF hxF e.symm ▸ hxY))
    (fun e => hzX (Point.key_injective hzF hyF e.symm ▸ hyY))
    (fun e => hwX (Point.key_injective hwF hyF e.symm ▸ hyY))
  exact ((Point.sameSide_edge_iff hab hne.1 hne.2 (fun d ha hb => (h0 d ha hb).1)
    (fun d ha hb => (h0 d ha hb).2.2) (h1.trans h2) hzF hwF (fun e => hzX (e ▸ hxY))
    (fun e => hzX (e ▸ hyY)) (fun e => hwX (e ▸ hxY)) (fun e => hwX (e ▸ hyY))).1 hs).1 hz

/-- In a gap between points of one region of every face at it, what is between two connected
points of the other side is connected to them. -/
private theorem IsGap.conn_between {t : τ} {p r : Point N} (h : Q.IsGap t p r)
    (hall : ∀ a, p.OnFace a → r.OnFace a → Q.rel (t, a) p r) {z w : Point N}
    (hz : Point.StrictBetween p z r) (hzw : Q.dual.Conn t z w) :
    ∃ x y, (x = z ∧ y = w ∨ x = w ∧ y = z) ∧ Point.Between x x y ∧
      ∀ v, Point.Between x v y → Q.dual.Conn t x v := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hz
  have key : ∀ a b : Fin 4, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hca, hcb⟩ := key a b hab
  -- both are in one image of the gap
  have hin : Point.StrictBetween p w r := by
    obtain ⟨-, -, hc⟩ := hzw
    suffices ∀ x y, EqvGen (fun x y => ∃ d, Q.dual.rel (t, d) x y) x y →
        (Point.StrictBetween p x r ↔ Point.StrictBetween p y r) from
      (this _ _ hc).1 hz
    intro x y hxy
    induction hxy with
    | rel x y e =>
      obtain ⟨d, e⟩ := e
      refine ⟨fun hx => ?_, fun hy => ?_⟩
      · have hf := hx.onFace (Q.dual.rel_mem' e).1
        exact strictBetween_of_dualRel (hall d hf.1 hf.2) hx e
      · have hf := hy.onFace (Q.dual.rel_mem' e).2.1
        exact strictBetween_of_dualRel (hall d hf.1 hf.2) hy (Q.dual.rel_symm _ _ _ e)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨hw0, hw1, hw2⟩ := (Point.strictBetween_iff_of_lt hab
    (fun d ha hb => ⟨(h0 d ha hb).1, (h0 d ha hb).2.2⟩) (h1.trans h2)).1 hin
  have hz0 : ∀ d, d ≠ a → d ≠ b → z.1 d = 0 := fun d ha hb => (h0 d ha hb).2.1
  have inside : ∀ {x y v : Point N}, (∀ d, d ≠ a → d ≠ b → x.1 d = 0 ∧ y.1 d = 0) →
      x.1 b ≤ y.1 b → p.1 b < x.1 b → y.1 b < r.1 b → Point.Between x v y →
      Q.dual.Conn t x v := by
    intro x y v hxy hle hx hy hv
    have hx' : Point.StrictBetween p x r := ⟨a, b, hab, fun d ha hb =>
      ⟨(h0 d ha hb).1, (hxy d ha hb).1, (h0 d ha hb).2.2⟩, hx, by omega⟩
    refine Q.dual.conn_of_rel (h.dualRel_of_between (s := c)
      (h0 c hca hcb).1 (h0 c hca hcb).2.2 hx' ?_)
    rcases eq_or_ne v x with rfl | hvx
    · exact hx'
    rcases eq_or_ne v y with rfl | hvy
    · exact ⟨a, b, hab, fun d ha hb => ⟨(h0 d ha hb).1, (hxy d ha hb).2, (h0 d ha hb).2.2⟩,
        by omega, hy⟩
    have hsb : Point.StrictBetween x v y := Point.strictBetween_iff.2 ⟨hv, hvx, hvy⟩
    have hlt : x.1 b < y.1 b := by
      obtain ⟨a', b', hab', h0', h1', h2'⟩ := hsb
      rcases hle.lt_or_eq with e | e
      · exact e
      · rw [Point.eq_of_edge hab (fun d ha hb => (hxy d ha hb).1) (fun d ha hb => (hxy d ha hb).2)
          e] at h1'
        omega
    obtain ⟨hv0, hv1, hv2⟩ := (Point.strictBetween_iff_of_lt hab hxy hlt).1 hsb
    exact ⟨a, b, hab, fun d ha hb => ⟨(h0 d ha hb).1, hv0 d ha hb, (h0 d ha hb).2.2⟩, by omega,
      by omega⟩
  rcases le_total (z.1 b) (w.1 b) with e | e
  · exact ⟨z, w, Or.inl ⟨rfl, rfl⟩,
      ⟨a, b, hab, fun d ha hb => ⟨hz0 d ha hb, hz0 d ha hb, hw0 d ha hb⟩, le_rfl, e⟩,
      fun v hv => inside (fun d ha hb => ⟨hz0 d ha hb, hw0 d ha hb⟩) e h1 hw2 hv⟩
  · exact ⟨w, z, Or.inr ⟨rfl, rfl⟩,
      ⟨a, b, hab, fun d ha hb => ⟨hw0 d ha hb, hw0 d ha hb, hz0 d ha hb⟩, le_rfl, e⟩,
      fun v hv => inside (fun d ha hb => ⟨hw0 d ha hb, hz0 d ha hb⟩) e hw1 h2 hv⟩

/-- **The gap vanishes** when its ends lie in one region of every face round its edge. -/
theorem IsGap.isVanishing_fillGap {t : τ} {p r : Point N} (h : Q.IsGap t p r)
    (hall : ∀ u, ReflTransGen (IntervalGlued g) (t, p, r) u → ∀ a, u.2.1.OnFace a →
      u.2.2.OnFace a → Q.rel (u.1, a) u.2.1 u.2.2) :
    Q.IsVanishing (Q.fillGap t p r) := by
  obtain ⟨q, hq⟩ := h.exists_between
  -- the points of the images of the gap
  let In : τ × Point N → Prop := fun z => ∃ u, ReflTransGen (IntervalGlued g) (t, p, r) u ∧
    u.1 = z.1 ∧ Point.StrictBetween u.2.1 z.2 u.2.2
  have hmem : ∀ z, In z → z.2 ∈ gapPoints g t p r z.1 := by
    rintro ⟨s, z⟩ ⟨u, hu, rfl, hz⟩
    rw [← (h.of_intervalGlued hu).2]
    exact IsGap.mem_gapPoints hz
  have hface : ∀ {u : τ × Point N × Point N} {z : Point N} {a : Fin 4},
      Point.StrictBetween u.2.1 z u.2.2 → z.OnFace a → u.2.1.OnFace a ∧ u.2.2.OnFace a :=
    fun hz ha => hz.onFace ha
  have hglue : ∀ z z', PointGlued g z z' → In z → In z' := by
    rintro ⟨s, z⟩ _ ⟨a, ha, rfl⟩ ⟨u, hu, rfl, hz⟩
    exact ⟨_, hu.tail ⟨a, (hface hz ha).1, (hface hz ha).2, rfl⟩, rfl, hz.map _⟩
  have hdual : ∀ s a z w, Q.dual.rel (s, a) z w → In (s, z) → In (s, w) := by
    rintro s a z w hzw ⟨u, hu, rfl, hz⟩
    have hf := hface hz (Q.dual.rel_mem' hzw).1
    exact ⟨u, hu, rfl, strictBetween_of_dualRel (hall u hu a hf.1 hf.2) hz hzw⟩
  have hconn : ∀ z, In z ↔ Q.dual.Linked (t, q) z := by
    refine fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have := hmem z hz
      simp only [gapPoints, Set.mem_iUnion, exists_prop] at this
      obtain ⟨q', hq', hzq'⟩ := this
      obtain ⟨a, b, hab, h0, -, -⟩ := id hq
      have key : ∀ a b : Fin 4, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
      obtain ⟨s, hsa, hsb⟩ := key a b hab
      refine EqvGen.trans _ (t, q') _ (EqvGen.rel _ _ (Or.inl ⟨rfl, Q.dual.conn_of_rel
        (h.dualRel_of_between (h0 s hsa hsb).1 (h0 s hsa hsb).2.2 hq hq')⟩)) ?_
      exact EqvGen.mono (fun _ _ e => Or.inr e) _ _ hzq'
    · suffices ∀ x y, Q.dual.Linked x y → (In x ↔ In y) from
        (this _ _ hz).1 ⟨_, ReflTransGen.refl, rfl, hq⟩
      intro x y hxy
      induction hxy with
      | rel u w huw =>
        rcases huw with ⟨he, -, -, hc⟩ | hg
        · obtain ⟨s, z⟩ := u
          obtain ⟨s', z'⟩ := w
          subst he
          dsimp only at hc
          induction hc with
          | rel z z' e => exact e.elim fun a e =>
              ⟨hdual s a z z' e, hdual s a z' z (Q.dual.rel_symm _ _ _ e)⟩
          | refl => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
        · exact ⟨hglue u w hg, hglue w u (pointGlued_symm hg)⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨(t, q), h.notMem_of_between q hq, fun s z hz => ?_, fun s z w hz hzw => ?_,
    gapPoints g t p r, isGlueInvariant_gapPoints t p r, fun s z => ⟨fun hz => ?_, fun hz => ?_⟩,
    rfl⟩
  · obtain ⟨u, -, -, hz'⟩ := (hconn _).2 hz
    exact hz'.inner
  · have hw : Q.dual.Linked (t, q) (s, w) := EqvGen.trans _ _ _ hz (EqvGen.rel _ _
      (Or.inl ⟨rfl, hzw⟩))
    obtain ⟨u, hu, rfl, hz'⟩ := (hconn _).2 hz
    exact (h.of_intervalGlued hu).1.conn_between (hall u hu) hz' hzw
  · refine ⟨(hconn _).1 ?_, h.notMem_gapPoints hz⟩
    simp only [gapPoints, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨q', hq', hz⟩ := hz
    suffices ∀ x y, EqvGen (PointGlued g) x y → (In x ↔ In y) from
      (this _ _ hz).1 ⟨_, ReflTransGen.refl, rfl, hq'⟩
    intro x y hxy
    induction hxy with
    | rel u w e => exact ⟨hglue u w e, hglue w u (pointGlued_symm e)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · exact hmem _ ((hconn _).2 hz.1)

/-- **A short fill is a chain of shrinking bands and one vanishing**, when all unions of
components of spherical states have exact parity. -/
theorem IsShort.shrinks [Finite τ] (hE : ∀ S : State g N, S.IsSpherical → S.HasExactComponents)
    {t : τ} {p r : Point N} (h : Q.IsShort t p r) (hQ : Q.IsSpherical) :
    Q.Shrinks (Q.fillGap t p r) := by
  induction hn : Set.ncard {z : (τ × Fin 4) × Point N × Point N | ¬ Q.rel z.1 z.2.1 z.2.2}
    using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    by_cases hbad : ∃ u, ReflTransGen (IntervalGlued g) (t, p, r) u ∧
        Q.IsShort u.1 u.2.1 u.2.2 ∧ ∃ a, u.2.1.OnFace a ∧ u.2.2.OnFace a ∧
          ¬ Q.rel (u.1, a) u.2.1 u.2.2
    · obtain ⟨⟨s, x, y⟩, hu, hs, a, hx, hy, hne⟩ := hbad
      obtain ⟨φ, ψ, he, rfl⟩ := hs.1.exists_gapEnds hx hy
      obtain ⟨R, hR, -, hgood, hbig, hfill⟩ := he.exists_band hs hne
      have hc : Q.Conn φ.tetrahedron φ.near ψ.near := by
        rw [he.tetrahedron_left, he.near_left, he.near_right]
        exact hs.2
      have hsub : {z : (τ × Fin 4) × Point N × Point N | ¬ R.rel z.1 z.2.1 z.2.2} ⊂
          {z | ¬ Q.rel z.1 z.2.1 z.2.2} :=
        ⟨fun z hz e => hz (hR.band.le.2 _ _ _ e),
          fun e => e (show ((s, φ.face), x, y) ∈ _ from hne) hbig.rel⟩
      have hstep := ih _ (hn ▸ Set.ncard_lt_ncard hsub (Set.toFinite _))
        (h.of_le hR.band.pts_eq hR.band.le) (hgood.isSpherical hQ) rfl
      have e : ∀ S : State g N, S.fillGap s x y = S.fillGap t p r := fun S => by
        simp only [fillGap, (h.1.of_intervalGlued hu).2]
      rw [e, e] at hfill
      rw [hfill] at hstep
      exact ReflTransGen.head (Or.inl (hR.isShrinkingBand hE hQ hc)) hstep
    simp only [not_exists, not_and, not_not] at hbad
    refine ReflTransGen.single (Or.inr (h.1.isVanishing_fillGap fun u hu a ha ha' => ?_))
    suffices hshort : Q.IsShort u.1 u.2.1 u.2.2 from hbad u hu hshort a ha ha'
    clear ha ha'
    induction hu with
    | refl => exact h
    | @tail u w hu' hstep ihu =>
      have hw := h.1.of_intervalGlued (hu'.tail hstep)
      obtain ⟨b, hb, hb', rfl⟩ := hstep
      exact ⟨hw.1, Q.conn_of_rel (a := (g.partner (u.1, b)).2)
        (Q.rel_map (u.1, b) _ _ (hbad u hu' ihu b hb hb'))⟩

/-- A short fill is a chain of elementary steps when the normal spheres are vertex links. -/
theorem IsShort.shrinks_of_spheres_links {n : ℕ} {g : TetrahedralGluing (Fin n)}
    (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {Q : State g N} {t : Fin n} {p r : Point N} (h : Q.IsShort t p r) (hQ : Q.IsSpherical) :
    Q.Shrinks (Q.fillGap t p r) :=
  h.shrinks (fun _ hS => hasExactComponents hrev hN hS) hQ

end State

end NormalSurfaces
