/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Exchange
import Canon.Lemmas.NormalSurfaces.Pattern.EdgeCopy
import Canon.Lemmas.NormalSurfaces.Pattern.MoveSpherical

/-!
# Bigons of the two sides

Two bigons of opposite sides commute when no point of one run is next to a point of the other.
Otherwise, in one tetrahedron, the two gaps overlap on an edge: the last uncoloured point of the
first is next to the first coloured point of the second.

* `NormalSurfaces.State.restrict_fill_comm`: filling and deleting points far apart commute.
* `NormalSurfaces.State.IsOverlap`: two gaps of opposite sides that overlap on an edge.
* `NormalSurfaces.State.linkedBelow_or_exists_overlap`: two bigons of opposite sides.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A copy of an edge leads back to it. -/
theorem IsEdgeCopy.inv {t s : τ} {a b : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : IsEdgeCopy g N t a b s σ) : IsEdgeCopy g N s (σ a) (σ b) t σ⁻¹ := by
  refine ⟨by simpa using h.1.symm, fun w hw => ?_⟩
  obtain ⟨w, hw', rfl⟩ := Point.OnEdge.comap hw
  rw [Point.map_inv_map]
  exact EqvGen.symm _ _ (h.2 w hw')

namespace State

variable {Q A B : State g N}

/-- **Filling and deleting commute** for points of opposite sides that are no neighbours. -/
theorem restrict_fill_comm {P U : τ → Set (Point N)} (hP : IsGlueInvariant g P)
    (hU : IsGlueInvariant g U) (hPQ : ∀ t x, x ∈ P t → x ∉ Q.pts t)
    (hUQ : ∀ t x, x ∈ U t → x ∈ Q.pts t) (hadj : ∀ t x y, x ∈ P t → y ∈ U t → ¬ x.Adj y) :
    (Q.restrict U hU).fill P hP = (Q.fill P hP).restrict U hU := by
  have hPU : ∀ t x, x ∈ P t → x ∉ U t := fun t x h h' => hPQ t x h (hUQ t x h')
  refine le_antisymm ((fill_le_iff _ hP).2 ⟨(le_restrict_iff _ hU).2
    ⟨(Q.restrict_le hU).trans (Q.le_fill hP), fun t => Set.disjoint_left.2 fun x hx => hx.2⟩,
    fun t x hx => ⟨(Q.mem_fill_pts hP).2 (.inr hx), hPU t x hx⟩⟩)
        ⟨fun t x hx => ?_, fun f u v h => ?_⟩
  · exact (mem_fill_pts _ hP).2 (((Q.mem_fill_pts hP).1 hx.1).imp (fun e => ⟨e, hx.2⟩) id)
  obtain ⟨h, hu, hv⟩ := h
  set R := (Q.restrict U hU).fill P hP
  have hmem : ∀ {x : Point N}, (x ∈ Q.pts f.1 ∨ x ∈ P f.1) → x ∉ U f.1 → x ∈ R.pts f.1 :=
    fun hx hx' => (mem_fill_pts _ hP).2 (hx.imp (fun e => ⟨e, hx'⟩) id)
  have hkeep : ∀ {x y : Point N}, Q.rel f x y → x ∉ U f.1 → y ∉ U f.1 → R.rel f x y :=
    fun e hx hy => ((Q.restrict U hU).le_fill hP).2 _ _ _ ⟨e, hx, hy⟩
  obtain ⟨huF, hum, hchain⟩ := (Q.rel_fill_iff hP).1 h
  -- points that share a region with one joined to the first point
  let K : Point N → Prop := fun w => ∃ w', (w' = w ∨ Q.rel f w w') ∧ R.rel f u w'
  have step : ∀ {x y}, Q.FillStep P f x y → K x → K y := by
    rintro x y hxy ⟨x', hx', hux'⟩
    have old : ∀ {x y}, Q.rel f x y → (x' = x ∨ Q.rel f x x') → K y := fun {x y} e hx =>
      ⟨x', .inr (hx.elim (fun h => h ▸ Q.rel_symm _ _ _ e)
        fun h => Q.rel_trans _ _ _ _ (Q.rel_symm _ _ _ e) h), hux'⟩
    rcases hxy with e | ⟨hxF, hyF, hadj', hxm, hym⟩
    · exact old e hx'
    by_cases hxP : x ∈ P f.1
    · have hxx : x' = x := hx'.resolve_right fun e => hPQ _ _ hxP (Q.rel_mem' e).2.2.1
      exact ⟨y, .inl rfl, R.rel_trans _ _ _ _ hux' (hxx.symm ▸ R.rel_adj f x y hxF hyF hadj'
        (hmem hxm (hPU _ _ hxP)) (hmem hym fun e => hadj _ _ _ hxP e hadj'))⟩
    have hxQ := hxm.resolve_right hxP
    rcases hym with hyQ | hyP
    · exact old (Q.rel_adj f x y hxF hyF hadj' hxQ hyQ) hx'
    have hxU : x ∉ U f.1 := fun e => hadj _ _ _ hyP e hadj'.symm
    have hx'x : R.rel f x' x := by
      rcases hx' with e | e
      · rw [e]
        exact R.rel_refl f x hxF (hmem hxm hxU)
      refine hkeep (Q.rel_symm _ _ _ e) (fun e' => ?_) hxU
      exact ((mem_fill_pts _ hP).1 (R.rel_mem' hux').2.2.2).elim (fun h => h.2 e')
        fun h => hPU _ _ h e'
    exact ⟨y, .inl rfl, R.rel_trans _ _ _ _ hux' (R.rel_trans _ _ _ _ hx'x
      (R.rel_adj f x y hxF hyF hadj' (hmem hxm hxU) (hmem (.inr hyP) (hPU _ _ hyP))))⟩
  have hiff : ∀ {x y}, EqvGen (Q.FillStep P f) x y → (K x ↔ K y) := by
    intro x y hxy
    induction hxy with
    | rel x y e =>
      refine ⟨step e, step ?_⟩
      rcases e with e | ⟨h₁, h₂, h₃, h₄, h₅⟩
      exacts [.inl (Q.rel_symm _ _ _ e), .inr ⟨h₂, h₁, h₃.symm, h₅, h₄⟩]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨v', hv', huv'⟩ := (hiff hchain).1 ⟨u, .inl rfl, R.rel_refl f u huF (hmem hum hu)⟩
  rcases hv' with rfl | e
  · exact huv'
  refine R.rel_trans _ _ _ _ huv' (hkeep (Q.rel_symm _ _ _ e) (fun e' => ?_) hv)
  exact ((mem_fill_pts _ hP).1 (R.rel_mem' huv').2.2.2).elim (fun h => h.2 e') fun h => hPU _ _ h e'

/-- A bigon of the other side is kept when points that are no neighbours of its points are
filled. -/
theorem IsBigon.fill_dual_of_not_adj {f : τ × Fin 4} {x y : Point N} (h : Q.dual.IsBigon f x y)
    {P : τ → Set (Point N)} (hP : IsGlueInvariant g P)
    (hadj : ∀ u v, u ∈ P f.1 → v ∈ gapPoints g f.1 x y f.1 → ¬ u.Adj v) :
    (Q.fill P hP).dual.IsBigon f x y := by
  have hend : ∀ {x y : Point N}, Q.dual.IsGap f.1 x y →
      (∀ u v, u ∈ P f.1 → v ∈ gapPoints g f.1 x y f.1 → ¬ u.Adj v) → x ∉ P f.1 := by
    intro x y hg hadj hx
    obtain ⟨z, a, b, hab, h0, h1, h2⟩ := hg.exists_between
    obtain ⟨w, hxw, hw0, hwb⟩ := Point.exists_adj_of_lt hab (fun c ha hb => (h0 c ha hb).1)
      (show x.1 b < N + 1 by have := z.le_succ b; omega)
    exact hadj x w hx (IsGap.mem_gapPoints ⟨a, b, hab, fun c ha hb =>
      ⟨(h0 c ha hb).1, hw0 c ha hb, (h0 c ha hb).2.2⟩, by omega, by omega⟩) hxw
  have hx := hend h.isGap hadj
  have hy := hend h.isGap.symm (gapPoints_symm (g := g) f.1 x y ▸ hadj)
  rw [dual_fill]
  exact ⟨⟨⟨h.isGap.left_mem, hx⟩, ⟨h.isGap.right_mem, hy⟩, h.isGap.exists_between,
    fun z hz e => h.isGap.notMem_of_between z hz e.1⟩, h.rel, hx, hy⟩

/-- Two gaps of opposite sides that overlap on the edge from `a` to `b` of `t`: in this order
`p`, the uncoloured `x`, its coloured neighbour `r`, and `y`. -/
structure IsOverlap (Q : State g N) (t : τ) (a b : Fin 4) (p x r y : Point N) : Prop where
  /-- The edge has two ends. -/
  ne : a ≠ b
  /-- The first point is on the edge. -/
  onEdge_left : p.OnEdge a b
  /-- So is the last uncoloured point. -/
  onEdge_far : x.OnEdge a b
  /-- So is the coloured one next to it. -/
  onEdge_near : r.OnEdge a b
  /-- So is the last point. -/
  onEdge_right : y.OnEdge a b
  /-- The first point comes first. -/
  lt_left : p.1 b < x.1 b
  /-- The middle points are neighbours. -/
  succ : x.1 b + 1 = r.1 b
  /-- The last point comes last. -/
  lt_right : r.1 b < y.1 b
  /-- The coloured ends make a gap. -/
  gap : Q.IsGap t p r
  /-- The uncoloured ends make a gap of the other side. -/
  dualGap : Q.dual.IsGap t x y

/-- A slot of an edge: a copy of the edge in a face. -/
def IsSlot (g : TetrahedralGluing τ) (N : ℕ) (t : τ) (a b : Fin 4) (f : τ × Fin 4)
    (σ : Equiv.Perm (Fin 4)) : Prop :=
  IsEdgeCopy g N t a b f.1 σ ∧ f.2 ≠ σ a ∧ f.2 ≠ σ b

variable {t : τ} {a b : Fin 4} {p x r y : Point N} {f : τ × Fin 4} {σ : Equiv.Perm (Fin 4)}

/-- A slot leads to the slot on the other side of its face. -/
theorem IsSlot.glue (h : IsSlot g N t a b f σ) :
    IsSlot g N t a b (g.partner f) (g.vertexMap f * σ) := by
  refine ⟨h.1.glue h.2.1 h.2.2, fun e => h.2.1 ?_, fun e => h.2.2 ?_⟩ <;>
  · rw [← g.vertexMap_self f] at e
    exact (g.vertexMap f).injective e

namespace IsOverlap

variable (h : Q.IsOverlap t a b p x r y)
include h

/-- The middle points are inner points. -/
theorem inner : x.1 a ≠ 0 ∧ x.1 b ≠ 0 ∧ r.1 a ≠ 0 ∧ r.1 b ≠ 0 := by
  have := h.onEdge_far.add_eq h.ne
  have := h.onEdge_near.add_eq h.ne
  have := h.lt_left
  have := h.succ
  have := h.lt_right
  have := y.le_succ b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The overlap read from the other side. -/
theorem dual : Q.dual.IsOverlap t b a y r x p := by
  have := h.onEdge_left.add_eq h.ne
  have := h.onEdge_far.add_eq h.ne
  have := h.onEdge_near.add_eq h.ne
  have := h.onEdge_right.add_eq h.ne
  have := h.lt_left
  have := h.succ
  have := h.lt_right
  exact ⟨h.ne.symm, h.onEdge_right.symm, h.onEdge_near.symm, h.onEdge_far.symm,
    h.onEdge_left.symm, by omega, by omega, by omega, h.dualGap.symm,
    Q.dual_dual.symm ▸ h.gap.symm⟩

/-- An overlap depends only on the coloured points. -/
theorem congr {R : State g N} (hpts : R.pts = Q.pts) : R.IsOverlap t a b p x r y :=
  ⟨h.ne, h.onEdge_left, h.onEdge_far, h.onEdge_near, h.onEdge_right, h.lt_left, h.succ, h.lt_right,
    h.gap.congr hpts, h.dualGap.congr (funext fun t => congrArg compl (congrFun hpts t))⟩

/-- A coloured slot gives a bigon with the points of the first gap. -/
theorem isBigon (hs : IsSlot g N t a b f σ) (hrel : Q.rel f (p.map σ) (r.map σ)) :
    Q.IsBigon f (p.map σ) (r.map σ) ∧
      gapPoints g f.1 (p.map σ) (r.map σ) = gapPoints g t p r :=
  have e := hs.1.isGap h.ne h.gap h.onEdge_left h.onEdge_near
    (h.lt_left.trans (lt_of_lt_of_eq (Nat.lt_succ_self _) h.succ))
  ⟨⟨e.1, hrel⟩, e.2⟩

/-- A slot of the other side gives a bigon with the points of the second gap. -/
theorem isBigon_dual (hs : IsSlot g N t a b f σ) (hrel : Q.dualRel f (x.map σ) (y.map σ)) :
    Q.dual.IsBigon f (x.map σ) (y.map σ) ∧
      gapPoints g f.1 (x.map σ) (y.map σ) = gapPoints g t x y :=
  have e := hs.1.isGap h.ne h.dualGap h.onEdge_far h.onEdge_right
    ((Nat.lt_succ_self _).trans (lt_of_eq_of_lt h.succ h.lt_right))
  ⟨⟨e.1, hrel⟩, e.2⟩

end IsOverlap

/-- Bigon fills of one state with a common bigon fill are linked below it. -/
theorem linkedBelow_of_common_bigonFill [Finite τ] (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)
    (hA : BigonFill Q A) (hB : BigonFill Q B)
    (h : A = B ∨ ∃ C, BigonFill A C ∧ BigonFill B C) :
    LinkedBelow Q.weight A B := by
  rcases h with rfl | ⟨C, hAC, hBC⟩
  · exact EqvGen.refl _
  have hA' := isSpherical_of_step hrev hQ hA.step
  have hC := isSpherical_of_step hrev hA' hAC.step
  have hlA := weight_lt_of_step hA.step
  have hlC := (weight_lt_of_step hAC.step).trans hlA
  exact EqvGen.trans _ C _
    (EqvGen.rel _ _ ⟨hA', hC, hlA, hlC, .inl ⟨A, .inl rfl, hAC⟩⟩)
    (EqvGen.symm _ _ (EqvGen.rel _ _ ⟨isSpherical_of_step hrev hQ hB.step, hC,
      weight_lt_of_step hB.step, hlC, .inl ⟨B, .inl rfl, hBC⟩⟩))

/-- A run with a point next to a point of the other side has an end there. -/
private theorem exists_adj_end {f : τ × Fin 4} {p r u v : Point N} {s : τ}
    {U : τ → Set (Point N)} (hU : IsGlueInvariant g U) (hA : Q.IsBigon f p r)
    (hUQ : ∀ t x, x ∈ U t → x ∈ Q.pts t) (hu : u ∈ gapPoints g f.1 p r s) (hv : v ∈ U s)
    (huv : u.Adj v) :
    ∃ p' r' z, Q.IsBigon f p' r' ∧ gapPoints g f.1 p' r' = gapPoints g f.1 p r ∧
      Point.StrictBetween p' z r' ∧ z.Adj r' ∧ r' ∈ U f.1 := by
  obtain ⟨z, hz, hzu⟩ : ∃ z, Point.StrictBetween p z r ∧ u ∈ pointClass g (f.1, z) s := by
    simpa only [gapPoints, Set.mem_iUnion, exists_prop] using hu
  obtain ⟨ρ, rfl, -, -, hρ⟩ := exists_map_of_mem_pointClass hz hzu
  have hzw : z.Adj (v.map ρ⁻¹) := by simpa using huv.map ρ⁻¹
  have hwv : v ∈ pointClass g (f.1, v.map ρ⁻¹) s := by
    simpa [← Point.map_mul] using hρ _ hzw
  have hwQ := (Q.mem_iff_of_mem_pointClass hwv).1 (hUQ _ _ hv)
  have hwU := (hU.mem_iff_of_mem_pointClass hwv).1 hv
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hz
  obtain ⟨hw0, hwb, hwb'⟩ := hzw.onEdge hab h0 h1 h2
  rcases hwb'.lt_or_eq with e' | e'
  · rcases hwb.lt_or_eq with e | e
    · exact absurd hwQ (hA.isGap.notMem_of_between _ ⟨a, b, hab,
        fun c ha hb => ⟨(h0 c ha hb).1, hw0 c ha hb, (h0 c ha hb).2.2⟩, e, e'⟩)
    · rw [Point.eq_of_edge hab hw0 (fun c ha hb => (h0 c ha hb).1) e.symm] at hzw hwU
      exact ⟨r, p, z, hA.symm, gapPoints_symm f.1 p r, hz.symm, hzw, hwU⟩
  · rw [Point.eq_of_edge hab hw0 (fun c ha hb => (h0 c ha hb).2.2) e'] at hzw hwU
    exact ⟨p, r, z, hA, rfl, hz, hzw, hwU⟩

/-- A bigon of the other side with a copy of a point next to an uncoloured one starts there. -/
private theorem exists_read_there {f : τ × Fin 4} {x y r z : Point N} {t : τ}
    (hB : Q.dual.IsBigon f x y) (hr : r ∈ gapPoints g f.1 x y t) (hz : z ∉ Q.pts t)
    (hzr : z.Adj r) :
    ∃ (x' y' z' : Point N) (a b : Fin 4) (ρ : Equiv.Perm (Fin 4)), Q.dual.IsBigon f x' y' ∧
        gapPoints g f.1 x' y' = gapPoints g f.1 x y ∧
      a ≠ b ∧ x'.OnEdge a b ∧ y'.OnEdge a b ∧ z'.OnEdge a b ∧ x'.1 b < z'.1 b ∧
      z'.1 b < y'.1 b ∧ IsEdgeCopy g N f.1 a b t ρ ∧ r = z'.map ρ ∧ z = x'.map ρ := by
  obtain ⟨z', hz', hzr'⟩ : ∃ z', Point.StrictBetween x z' y ∧ r ∈ pointClass g (f.1, z') t := by
    simpa only [gapPoints, Set.mem_iUnion, exists_prop] using hr
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hz'
  have hx0 : x.OnEdge a b := fun c ha hb => (h0 c ha hb).1
  have hz0 : z'.OnEdge a b := fun c ha hb => (h0 c ha hb).2.1
  have hy0 : y.OnEdge a b := fun c ha hb => (h0 c ha hb).2.2
  have := hx0.add_eq hab
  have := hz0.add_eq hab
  have := hy0.add_eq hab
  have := y.le_succ b
  obtain ⟨ρ, hρ, rfl⟩ := exists_isEdgeCopy (a := a) (b := b) (by omega) (by omega) hzr'
  have hzadj : z'.Adj (z.map ρ⁻¹) := by simpa using hzr.symm.map ρ⁻¹
  obtain ⟨hq0, hqb, hqb'⟩ := hzadj.onEdge hab h0 h1 h2
  have hzq : z = (z.map ρ⁻¹).map ρ := by simp [← Point.map_mul]
  rcases hqb.lt_or_eq with e | e
  · rcases hqb'.lt_or_eq with e' | e'
    · exact absurd (not_not.1 (hB.isGap.notMem_of_between _ ⟨a, b, hab,
        fun c ha hb => ⟨hx0 c ha hb, hq0 c ha hb, hy0 c ha hb⟩, e, e'⟩))
        fun e => hz (hzq ▸ (Q.mem_iff_of_mem_pointClass (hρ.2 _ hq0)).2 e)
    · exact ⟨y, x, z', b, a, ρ, hB.symm, gapPoints_symm f.1 x y, hab.symm, hy0.symm, hx0.symm,
        hz0.symm, by omega, by omega, hρ.symm, rfl,
        hzq.trans (congrArg _ (Point.eq_of_edge hab hq0 hy0 e'))⟩
  · exact ⟨x, y, z', a, b, ρ, hB, rfl, hab, hx0, hy0, hz0, h1, h2, hρ, rfl,
      hzq.trans (congrArg _ (Point.eq_of_edge hab hq0 hx0 e.symm))⟩

/-- A copy that carries an increasing pair of an edge to an increasing pair fixes the direction. -/
theorem _root_.NormalSurfaces.Point.OnEdge.ends_eq {u v : Point N} {a b c d : Fin 4}
    {ρ : Equiv.Perm (Fin 4)} (hu : u.OnEdge a b) (hv : v.OnEdge a b) (hab : a ≠ b) (ha : u.1 a ≠ 0)
        (hb : u.1 b ≠ 0)
    (hlt : v.1 b < u.1 b) (hu' : (u.map ρ).OnEdge c d)
    (hlt' : (v.map ρ).1 d < (u.map ρ).1 d) : ρ a = c ∧ ρ b = d := by
  have key : ∀ {e}, u.1 e ≠ 0 → ρ e = c ∨ ρ e = d := fun {e} he => by
    by_contra hn
    rw [not_or] at hn
    exact he (by simpa using hu' _ hn.1 hn.2)
  have hne : ρ a ≠ ρ b := ρ.injective.ne hab
  rcases key ha with e | e <;> rcases key hb with e' | e'
  · exact absurd (e.trans e'.symm) hne
  · exact ⟨e, e'⟩
  · rw [← e, Point.map_apply, Point.map_apply] at hlt'
    have := hu.add_eq hab
    have := hv.add_eq hab
    omega
  · exact absurd (e.trans e'.symm) hne

/-- **Two bigons of opposite sides**: the fills are linked below the state, or the gaps overlap. -/
theorem linkedBelow_or_exists_overlap [Finite τ]
    (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical) {f f' : τ × Fin 4} {p r x y : Point N}
    (hA : Q.IsBigon f p r) (hB : Q.dual.IsBigon f' x y) :
    LinkedBelow Q.weight
        (Q.fillGap f.1 p r) (Q.dual.fillGap f'.1 x y).dual ∨
      ∃ (t : τ) (a b : Fin 4) (p₀ x₀ r₀ y₀ : Point N) (σ π : Equiv.Perm (Fin 4)),
        Q.IsOverlap t a b p₀ x₀ r₀ y₀ ∧
        IsSlot g N t a b f σ ∧ Q.rel f (p₀.map σ) (r₀.map σ) ∧
        IsSlot g N t a b f' π ∧ Q.dualRel f' (x₀.map π) (y₀.map π) ∧
        gapPoints g t p₀ r₀ = gapPoints g f.1 p r ∧
        gapPoints g t x₀ y₀ = gapPoints g f'.1 x y := by
  have hPA := isGlueInvariant_gapPoints (g := g) f.1 p r
  have hPB := isGlueInvariant_gapPoints (g := g) f'.1 x y
  have hAQ : ∀ s z, z ∈ gapPoints g f.1 p r s → z ∉ Q.pts s := fun _ _ =>
    hA.isGap.notMem_gapPoints
  have hBQ : ∀ s z, z ∈ gapPoints g f'.1 x y s → z ∈ Q.pts s := fun _ _ e =>
    not_not.1 (hB.isGap.notMem_gapPoints e)
  by_cases hadj : ∀ s u v, u ∈ gapPoints g f.1 p r s → v ∈ gapPoints g f'.1 x y s → ¬ u.Adj v
  · left
    have h₁ := hB.fill_dual_of_not_adj hPA fun u v => hadj f'.1 u v
    have h₂ : (Q.dual.fill _ hPB).dual.IsBigon f p r :=
      IsBigon.fill_dual_of_not_adj (Q.dual_dual.symm ▸ hA) hPB
        fun u v hu hv e => hadj f.1 v u hv hu e.symm
    refine linkedBelow_of_common_bigonFill hrev hQ (.inl ⟨f, p, r, hA, rfl⟩)
      (.inr ⟨f', x, y, hB, dual_dual _⟩) (.inr ⟨_, .inr ⟨f', x, y, h₁, dual_dual _⟩,
        .inl ⟨f, p, r, h₂, ?_⟩⟩)
    have e : ∀ S : State g N, (S.dual.fill _ hPB).dual = S.restrict _ hPB := fun S => by
      rw [dual_fill, dual_dual]
    change ((Q.fill _ hPA).dual.fill _ hPB).dual = (Q.dual.fill _ hPB).dual.fill _ hPA
    rw [e, e]
    exact (restrict_fill_comm hPA hPB hAQ hBQ hadj).symm
  right
  simp only [not_forall, not_not] at hadj
  obtain ⟨s, u, v, hu, hv, huv⟩ := hadj
  obtain ⟨p', r', z, hA', hPA', hz, hzr, hrU⟩ := exists_adj_end hPB hA hBQ hu hv huv
  obtain ⟨x', y', z', a', b', ρ, hB', hPB', hab', hx0, hy0, hz'0, hxz, hzy, hρ, rfl, rfl⟩ :=
    exists_read_there hB hrU (hA'.isGap.notMem_of_between z hz) hzr
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hz
  have hr0 : (z'.map ρ).OnEdge a b := fun c ha hb => (h0 c ha hb).2.2
  have := hz'0.add_eq hab'
  have := y'.le_succ b'
  obtain ⟨rfl, rfl⟩ := hz'0.ends_eq hx0 hab' (by omega) (by omega) hxz hr0 h2
  clear hab
  obtain ⟨hgap, hgapeq⟩ := hρ.isGap hab' hB'.isGap hx0 hy0 (hxz.trans hzy)
  obtain ⟨hp'F, hr'F, -, -⟩ := Q.rel_mem' hA'.rel
  obtain ⟨hx'F, hy'F, -, -⟩ := Q.dual.rel_mem' hB'.rel
  have hsucc : x'.1 b' + 1 = z'.1 b' := by
    have hadj' : x'.Adj z' := by simpa using hzr.map ρ⁻¹
    obtain ⟨u, u', huu, hu0, hua, hub⟩ := hadj'
    have := hx0.add_eq hab'
    by_cases e : u' = b'
    · subst e; exact hub
    · by_cases e' : u = b'
      · subst e'; omega
      · have := hu0 b' (Ne.symm e') (Ne.symm e)
        omega
  have hp'0 : p'.OnEdge (ρ a') (ρ b') := fun c ha hb => (h0 c ha hb).1
  refine ⟨f.1, _, _, p', x'.map ρ, z'.map ρ, y'.map ρ, 1, ρ⁻¹,
    ⟨ρ.injective.ne hab', hp'0, hx0.map ρ, hr0, hy0.map ρ, h1, by simpa using hsucc,
      by simpa using hzy, hA'.isGap, hgap⟩,
    ⟨isEdgeCopy_one, ?_, ?_⟩, hA'.rel, ⟨hρ.inv, ?_, ?_⟩, ?_, hPA', hgapeq.trans hPB'⟩
  · intro e
    have hf : (z'.map ρ).1 f.2 = 0 := hr'F
    rw [e, Equiv.Perm.one_apply, Point.map_apply] at hf
    omega
  · intro e
    have hf : (z'.map ρ).1 f.2 = 0 := hr'F
    rw [e, Equiv.Perm.one_apply, Point.map_apply] at hf
    omega
  · intro e
    have hf : y'.1 f'.2 = 0 := hy'F
    have hf' : x'.1 f'.2 = 0 := hx'F
    rw [show ρ⁻¹ (ρ a') = a' by simp] at e
    rw [e] at hf hf'
    have := hx0.add_eq hab'
    omega
  · intro e
    have hf : y'.1 f'.2 = 0 := hy'F
    rw [show ρ⁻¹ (ρ b') = b' by simp] at e
    rw [e] at hf
    omega
  · rw [Point.map_inv_map, Point.map_inv_map]
    exact hB'.rel

end State

end NormalSurfaces
