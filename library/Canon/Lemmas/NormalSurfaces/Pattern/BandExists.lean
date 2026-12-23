/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Bands
import Canon.Lemmas.NormalSurfaces.Pattern.FillRel

/-!
# Two facing regions can be joined

Two coloured points of a face face each other when they have uncoloured neighbours in one region
of the other side.  Their regions can then be joined, as no chord separates them.  If the points
are the ends of a gap on an edge of the face, filling the gap forgets the band.

* `NormalSurfaces.State.Facing`, `band`: the band between two facing points.
* `NormalSurfaces.State.exists_isBandBy`: two crossings that face each other have a band.
* `NormalSurfaces.State.IsBandAt.fillGap_eq`: filling the gap at a band undoes it.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- Two coloured points of a face with uncoloured neighbours in one region of the other side. -/
structure Facing (Q : State g N) (f : τ × Fin 4) (p r : Point N) : Prop where
  /-- The first point is coloured on the face. -/
  rel_left : Q.rel f p p
  /-- The second point is coloured on the face. -/
  rel_right : Q.rel f r r
  /-- Their neighbours lie in one region of the other side. -/
  exists_dualRel : ∃ x y, p.Adj x ∧ r.Adj y ∧ Q.dualRel f x y

variable {Q : State g N} {f k : τ × Fin 4} {p r : Point N}

/-- Facing is carried to the partner face. -/
theorem Facing.map (h : Q.Facing f p r) :
    Q.Facing (g.partner f) (p.map (g.vertexMap f)) (r.map (g.vertexMap f)) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h.exists_dualRel
  exact ⟨Q.rel_map f p p h.rel_left, Q.rel_map f r r h.rel_right,
    ⟨_, _, hx.map _, hy.map _, Q.dual.rel_map f x y hxy⟩⟩

/-- A chord outside the regions of two facing points has these regions on one side. -/
theorem Facing.sameSide (h : Q.Facing f p r) {c d z : Point N} (hcd : Q.rel f c d)
    (hp : ¬ Q.rel f c p) (hr : ¬ Q.rel f c r) (hz : Q.rel f z p ∨ Q.rel f z r) :
    SameSide (c.key f.2) (d.key f.2) (z.key f.2) (p.key f.2) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h.exists_dualRel
  obtain ⟨hc, hd, hcY, hdY⟩ := Q.rel_mem' hcd
  obtain ⟨hxF, hyF, hxX, hyX, hsep⟩ := id hxy
  have hpF := (Q.rel_mem' h.rel_left).1
  have hrF := (Q.rel_mem' h.rel_right).1
  have hcne : ∀ {u w : Point N}, Q.rel f u w → ¬ Q.rel f c w → c ≠ u ∧ d ≠ u := by
    intro u w huw hcw
    exact ⟨fun e => hcw (e ▸ huw), fun e => hcw (Q.rel_trans _ _ _ _ hcd (e ▸ huw))⟩
  have hkey : ∀ {u w : Point N}, u.OnFace f.2 → w.OnFace f.2 → u ≠ w →
      u.key f.2 ≠ w.key f.2 := fun hu hw hne e => hne (Point.key_injective hu hw e)
  -- a region other than that of the chord lies on one side of it
  have hclass : ∀ {u w : Point N}, Q.rel f u w → ¬ Q.rel f c w →
      SameSide (c.key f.2) (d.key f.2) (u.key f.2) (w.key f.2) := by
    intro u w huw hcw
    obtain ⟨hu, hw, -⟩ := Q.rel_mem' huw
    obtain ⟨hcu, hdu⟩ := hcne huw hcw
    obtain ⟨hcw', hdw'⟩ := hcne (Q.rel_refl f w hw (Q.rel_mem' huw).2.2.2) hcw
    refine SameSide.flip (hkey hu hc hcu.symm) (hkey hu hd hdu.symm) (hkey hw hc hcw'.symm)
      (hkey hw hd hdw'.symm) ?_
    by_contra hcross
    exact hcw (Q.rel_trans _ _ _ _
      (Q.rel_symm _ _ _ (Q.noncrossing f u w c d huw hcd hcross)) huw)
  rcases hz with hz | hz
  · exact hclass hz hp
  obtain ⟨hcp, hdp⟩ := hcne h.rel_left hp
  obtain ⟨hcr, hdr⟩ := hcne h.rel_right hr
  refine (hclass hz hr).trans (SameSide.trans ?_ (SameSide.trans (hsep c d hcd).symm ?_))
  · exact Point.sameSide_of_adj hc hd hrF hyF hy hcr (fun e => hyX (e ▸ hcY)) hdr
      fun e => hyX (e ▸ hdY)
  · exact Point.sameSide_of_adj hc hd hxF hpF hx.symm (fun e => hxX (e ▸ hcY)) hcp
      (fun e => hxX (e ▸ hdY)) hdp

/-- The point lies in one of the regions to be joined. -/
private def InBand (Q : State g N) (f : τ × Fin 4) (p r : Point N) (k : τ × Fin 4)
    (u : Point N) : Prop :=
  k = f ∧ (Q.rel k u p ∨ Q.rel k u r) ∨
    k = g.partner f ∧ (Q.rel k u (p.map (g.vertexMap f)) ∨ Q.rel k u (r.map (g.vertexMap f)))

/-- A point of a band is related to itself. -/
private theorem InBand.mem {u : Point N} (h : InBand Q f p r k u) : Q.rel k u u := by
  rcases h with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;>
    exact Q.rel_trans _ _ _ _ h (Q.rel_symm _ _ _ h)

/-- A point related to one of a band is in the band. -/
private theorem InBand.of_rel {u v : Point N} (h : InBand Q f p r k u) (huv : Q.rel k v u) :
    InBand Q f p r k v :=
  h.imp (fun e => ⟨e.1, e.2.imp (Q.rel_trans _ _ _ _ huv) (Q.rel_trans _ _ _ _ huv)⟩)
    fun e => ⟨e.1, e.2.imp (Q.rel_trans _ _ _ _ huv) (Q.rel_trans _ _ _ _ huv)⟩

/-- A band crosses to the glued face. -/
private theorem InBand.map {u : Point N} (h : InBand Q f p r k u) :
    InBand Q f p r (g.partner k) (u.map (g.vertexMap k)) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h.imp (Q.rel_map _ _ _) (Q.rel_map _ _ _)⟩
  · refine Or.inl ⟨g.partner_partner f, h.imp (fun e => ?_) fun e => ?_⟩ <;>
      simpa only [g.vertexMap_partner, Point.map_inv_map] using Q.rel_map _ _ _ e

/-- An arc outside a band has the band on one side. -/
private theorem InBand.sameSide (h : Q.Facing f p r) {c d u v : Point N}
    (hu : InBand Q f p r k u) (hv : InBand Q f p r k v) (hcd : Q.rel k c d)
    (hc : ¬ InBand Q f p r k c) :
    SameSide (c.key k.2) (d.key k.2) (u.key k.2) (v.key k.2) := by
  rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
  · rcases hv with ⟨-, hv⟩ | ⟨e, -⟩
    · exact (h.sameSide hcd (fun e => hc (Or.inl ⟨rfl, Or.inl e⟩))
        (fun e => hc (Or.inl ⟨rfl, Or.inr e⟩)) hu).trans
          (h.sameSide hcd (fun e => hc (Or.inl ⟨rfl, Or.inl e⟩))
            (fun e => hc (Or.inl ⟨rfl, Or.inr e⟩)) hv).symm
    · exact absurd e.symm (g.partner_ne _)
  · rcases hv with ⟨e, -⟩ | ⟨-, hv⟩
    · exact absurd e (g.partner_ne _)
    · exact (h.map.sameSide hcd (fun e => hc (Or.inr ⟨rfl, Or.inl e⟩))
        (fun e => hc (Or.inr ⟨rfl, Or.inr e⟩)) hu).trans
          (h.map.sameSide hcd (fun e => hc (Or.inr ⟨rfl, Or.inl e⟩))
            (fun e => hc (Or.inr ⟨rfl, Or.inr e⟩)) hv).symm

/-- The state with the regions of two facing points joined. -/
def band (Q : State g N) (h : Q.Facing f p r) : State g N where
  pts := Q.pts
  rel k u v := Q.rel k u v ∨ InBand Q f p r k u ∧ InBand Q f p r k v
  mem_map := Q.mem_map
  rel_map k u v e := e.imp (Q.rel_map k u v) fun e => ⟨e.1.map, e.2.map⟩
  rel_mem k u v e := e.elim (Q.rel_mem k u v) fun e => Q.rel_mem k u u e.1.mem
  rel_refl k u hu hY := Or.inl (Q.rel_refl k u hu hY)
  rel_symm k u v e := e.imp (Q.rel_symm k u v) And.symm
  rel_trans k u v w e e' := by
    rcases e with e | ⟨hu, hv⟩ <;> rcases e' with e' | ⟨hv', hw⟩
    · exact Or.inl (Q.rel_trans _ _ _ _ e e')
    · exact Or.inr ⟨hv'.of_rel e, hw⟩
    · exact Or.inr ⟨hu, hv.of_rel (Q.rel_symm _ _ _ e')⟩
    · exact Or.inr ⟨hu, hw⟩
  rel_adj k u v hu hv ha hY hY' := Or.inl (Q.rel_adj k u v hu hv ha hY hY')
  noncrossing k u v c d e e' hcross := by
    by_contra hne
    rw [not_or] at hne
    have hmem : ∀ {a b : Point N}, Q.rel k a b ∨ InBand Q f p r k a ∧ InBand Q f p r k b →
        Q.rel k a a ∧ Q.rel k b b := fun e => e.elim
      (fun e => ⟨Q.rel_trans _ _ _ _ e (Q.rel_symm _ _ _ e),
        Q.rel_trans _ _ _ _ (Q.rel_symm _ _ _ e) e⟩) fun e => ⟨e.1.mem, e.2.mem⟩
    by_cases hu : InBand Q f p r k u
    · have hc : ¬ InBand Q f p r k c := fun hc => hne.2 ⟨hu, hc⟩
      have hcd : Q.rel k c d := e'.resolve_right fun e => hc e.1
      have hv : InBand Q f p r k v :=
        e.elim (fun e => hu.of_rel (Q.rel_symm _ _ _ e)) And.right
      have hd : ¬ InBand Q f p r k d := fun hd => hc (hd.of_rel hcd)
      have hkey : ∀ {a b : Point N}, InBand Q f p r k a → Q.rel k b b → ¬ InBand Q f p r k b →
          a.key k.2 ≠ b.key k.2 := fun ha hb hnb e =>
        hnb (Point.key_injective (Q.rel_mem' ha.mem).1 (Q.rel_mem' hb).1 e ▸ ha)
      obtain ⟨hcc, hdd⟩ := hmem e'
      exact hcross (SameSide.flip (hkey hu hcc hc).symm (hkey hv hcc hc).symm
        (hkey hu hdd hd).symm (hkey hv hdd hd).symm (hu.sameSide h hv hcd hc))
    · have huv : Q.rel k u v := e.resolve_right fun e => hu e.1
      rcases e' with hcd | ⟨hc, hd⟩
      · exact hne.1 (Q.noncrossing k u v c d huv hcd hcross)
      · exact hcross (hc.sameSide h hd huv hu)

/-- The joined state arises by a band at the two points. -/
theorem isBandAt_band (h : Q.Facing f p r) (hne : ¬ Q.rel f p r) :
    IsBandAt Q (Q.band h) f p r where
  rel_left := h.rel_left
  rel_right := h.rel_right
  not_rel := hne
  pts_eq := rfl
  rel_eq k hk hk' := funext fun u => funext fun v => propext
    ⟨fun e => e.resolve_right fun e => e.1.elim (fun e => hk e.1) fun e => hk' e.1, Or.inl⟩
  rel_iff u v := by
    have hin : ∀ z, InBand Q f p r f z ↔ Q.rel f z p ∨ Q.rel f z r := fun z =>
      ⟨fun e => e.elim And.right fun e => absurd e.1.symm (g.partner_ne f),
        fun e => Or.inl ⟨rfl, e⟩⟩
    change Q.rel f u v ∨ InBand Q f p r f u ∧ InBand Q f p r f v ↔ _
    rw [hin, hin]
    constructor
    · rintro (e | ⟨hu | hu, hv | hv⟩)
      · exact Or.inl e
      · exact Or.inl (Q.rel_trans _ _ _ _ hu (Q.rel_symm _ _ _ hv))
      · exact Or.inr (Or.inl ⟨hu, Q.rel_symm _ _ _ hv⟩)
      · exact Or.inr (Or.inr ⟨hu, Q.rel_symm _ _ _ hv⟩)
      · exact Or.inl (Q.rel_trans _ _ _ _ hu (Q.rel_symm _ _ _ hv))
    · rintro (e | ⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact Or.inl e
      · exact Or.inr ⟨Or.inl hu, Or.inr (Q.rel_symm _ _ _ hv)⟩
      · exact Or.inr ⟨Or.inr hu, Or.inl (Q.rel_symm _ _ _ hv)⟩

/-- **Crossings that face each other have a band.** -/
theorem exists_isBandBy (φ ψ : Q.Crossing) (ht : ψ.tetrahedron = φ.tetrahedron)
    (ha : ψ.face = φ.face) (hfac : Q.dualRel (φ.tetrahedron, φ.face) φ.far ψ.far)
    (hne : ¬ Q.rel (φ.tetrahedron, φ.face) φ.near ψ.near) :
    ∃ R, IsBandBy Q R φ ψ := by
  have h : Q.Facing (φ.tetrahedron, φ.face) φ.near ψ.near :=
    ⟨Q.rel_refl _ _ φ.onFace_near φ.near_mem,
      Q.rel_refl _ _ (ha ▸ ψ.onFace_near) (show ψ.near ∈ Q.pts φ.tetrahedron from ht ▸ ψ.near_mem),
      ⟨_, _, φ.adj, ψ.adj, hfac⟩⟩
  exact ⟨Q.band h, ht, ha, hfac, isBandAt_band h hne⟩

/-- Two points of an edge with all points from one to the other coloured lie in one region. -/
theorem rel_of_edge {R : State g N} {a b : Fin 4} (hab : a ≠ b) (ha : f.2 ≠ a) (hb : f.2 ≠ b)
    (hp0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) (hr0 : ∀ c, c ≠ a → c ≠ b → r.1 c = 0)
    (hle : p.1 b ≤ r.1 b) (hall : ∀ z : Point N, (∀ c, c ≠ a → c ≠ b → z.1 c = 0) →
      p.1 b ≤ z.1 b → z.1 b ≤ r.1 b → z ∈ R.pts f.1) : R.rel f p r := by
  suffices ∀ n, ∀ z : Point N, (∀ c, c ≠ a → c ≠ b → z.1 c = 0) → r.1 b = z.1 b + n →
      p.1 b ≤ z.1 b → R.rel f z r from this (r.1 b - p.1 b) p hp0 (by omega) le_rfl
  intro n
  induction n with
  | zero =>
    intro z hz hn _
    rw [Point.eq_of_edge hab hz hr0 (by omega)]
    exact R.rel_refl f r (hr0 f.2 ha hb) (hall r hr0 hle le_rfl)
  | succ n ih =>
    intro z hz hn hpz
    obtain ⟨s, hadj, hs0, hsb⟩ := Point.exists_adj_of_lt hab hz
      (by have := r.le_succ b; omega)
    exact R.rel_trans _ _ _ _ (R.rel_adj f z s (hz f.2 ha hb) (hs0 f.2 ha hb) hadj
      (hall z hz hpz (by omega)) (hall s hs0 (by omega) (by omega)))
      (ih s hs0 (by omega) (by omega))

/-- Points of an interval with all points between coloured lie in one region. -/
theorem rel_of_forall_strictBetween {R : State g N} {q : Point N}
    (hpr : Point.StrictBetween p q r) (hp : p.OnFace f.2) (hr : r.OnFace f.2)
    (hpY : p ∈ R.pts f.1) (hrY : r ∈ R.pts f.1)
    (hbetween : ∀ z, Point.StrictBetween p z r → z ∈ R.pts f.1) : R.rel f p r := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := hpr
  have hp0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 := fun c hca hcb => (h0 c hca hcb).1
  have hr0 : ∀ c, c ≠ a → c ≠ b → r.1 c = 0 := fun c hca hcb => (h0 c hca hcb).2.2
  have hsp := Point.weight_add hab hp0
  have hsr := Point.weight_add hab hr0
  have hp' : p.1 f.2 = 0 := hp
  have hr' : r.1 f.2 = 0 := hr
  refine rel_of_edge hab (fun e => ?_) (fun e => ?_) hp0 hr0 (by omega) fun z hz hpz hzr => ?_
  · rw [e] at hp' hr'; omega
  · rw [e] at hp' hr'; omega
  rcases hpz.lt_or_eq with hlt | he
  · rcases hzr.lt_or_eq with hlt' | he'
    · exact hbetween z ⟨a, b, hab, fun c hca hcb => ⟨hp0 c hca hcb, hz c hca hcb, hr0 c hca hcb⟩,
        hlt, hlt'⟩
    · rwa [Point.eq_of_edge hab hz hr0 he']
  · rwa [← Point.eq_of_edge hab hp0 hz he]

/-- **Filling the gap at a band forgets the band.** -/
theorem IsBandAt.fillGap_eq {R : State g N} (h : IsBandAt Q R f p r)
    (hgap : Q.IsGap f.1 p r) : R.fillGap f.1 p r = Q.fillGap f.1 p r := by
  have hP := isGlueInvariant_gapPoints (g := g) f.1 p r
  refine le_antisymm (((R.fill_le_iff hP).2 ⟨?_, fun t => ((Q.fill_le_iff hP).1 le_rfl).2 t⟩))
    ((Q.fill_le_iff hP).2 ⟨h.le.trans (R.le_fill hP), ((R.fill_le_iff hP).1 le_rfl).2⟩)
  refine ⟨fun t x hx => (Q.le_fill hP).1 t (h.pts_eq ▸ hx), fun k u v e => ?_⟩
  obtain ⟨q, hq⟩ := hgap.exists_between
  set F := Q.fill (gapPoints g f.1 p r) hP
  have hFpr : F.rel f p r := rel_of_forall_strictBetween hq (Q.rel_mem' h.rel_left).1
    (Q.rel_mem' h.rel_right).1 ((Q.le_fill hP).1 _ hgap.left_mem)
    ((Q.le_fill hP).1 _ hgap.right_mem)
    fun z hz => ((Q.fill_le_iff hP).1 le_rfl).2 _
      (Set.mem_iUnion₂.2 ⟨z, hz, mem_pointClass_self (f.1, z)⟩)
  have hF : ∀ x y, R.rel f x y → F.rel f x y := fun x y e => by
    rcases (h.rel_iff x y).1 e with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact (Q.le_fill hP).2 _ _ _ e
    · exact F.rel_trans _ _ _ _ ((Q.le_fill hP).2 _ _ _ e1)
        (F.rel_trans _ _ _ _ hFpr ((Q.le_fill hP).2 _ _ _ e2))
    · exact F.rel_trans _ _ _ _ ((Q.le_fill hP).2 _ _ _ e1)
        (F.rel_trans _ _ _ _ (F.rel_symm _ _ _ hFpr) ((Q.le_fill hP).2 _ _ _ e2))
  by_cases hk : k = f
  · subst hk
    exact hF u v e
  by_cases hk' : k = g.partner f
  · subst hk'
    have e' := R.rel_map _ u v e
    rw [g.partner_partner, g.vertexMap_partner] at e'
    simpa [F, fillGap, ← Point.map_mul] using F.rel_map f _ _ (hF _ _ e')
  · exact (Q.le_fill hP).2 _ _ _ (h.rel_eq k hk hk' ▸ e)

end State

end NormalSurfaces
