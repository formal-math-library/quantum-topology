/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.FlipFill
import Canon.Lemmas.NormalSurfaces.Confluence.ForkAcross
import Canon.Lemmas.NormalSurfaces.Pattern.EndRuns

/-!
# Two bigons of one state

Fills of two bigons of one spherical state are linked below it.  When the gaps overlap on an edge,
flips spread the two bigons to every face at every copy of the edge; then the two fills differ by
moving the end of a run.

* `NormalSurfaces.State.forall_isSlot_of_spread`: the faces at the copies of an edge are connected.
* `NormalSurfaces.State.IsOverlap.fill_eq_of_covered`: bigons in every face at the edge.
* `NormalSurfaces.State.IsOverlap.exists_spread`: a flip that spreads a bigon to the next face.
* `NormalSurfaces.State.linkedBelow_bigonFills`: two bigons of one state.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace State

variable {Q R : State g N} {t : τ} {a b : Fin 4} {p x r y : Point N}

/-- A slot may be read backwards. -/
theorem IsSlot.symm {f : τ × Fin 4} {σ : Equiv.Perm (Fin 4)} (h : IsSlot g N t a b f σ) :
    IsSlot g N t b a f σ :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- **The faces at the copies of an edge are connected** through the gluing and round each copy. -/
theorem forall_isSlot_of_spread (hrev : g.HasNoReversedEdge) (hab : a ≠ b) (hx : x.OnEdge a b)
    (hxa : x.1 a ≠ 0) (hxb : x.1 b ≠ 0) {G : τ × Fin 4 → Equiv.Perm (Fin 4) → Prop}
    (hglue : ∀ f σ, IsSlot g N t a b f σ → G f σ → G (g.partner f) (g.vertexMap f * σ))
    (hcongr : ∀ f σ π, π a = σ a → π b = σ b → G f σ → G f π)
    (hside : ∀ s c c' σ, IsSlot g N t a b (s, c) σ → IsSlot g N t a b (s, c') σ → G (s, c) σ →
      G (s, c') σ)
    {f₀ : τ × Fin 4} {σ₀ : Equiv.Perm (Fin 4)} (h₀ : IsSlot g N t a b f₀ σ₀) (hG : G f₀ σ₀)
    {f : τ × Fin 4} {σ : Equiv.Perm (Fin 4)} (h : IsSlot g N t a b f σ) : G f σ := by
  let V : τ × Point N → Prop := fun u =>
    ∀ σ, IsEdgeCopy g N t a b u.1 σ → x.map σ = u.2 → ∀ c, c ≠ σ a → c ≠ σ b → G (u.1, c) σ
  have step : ∀ u v, PointGlued g u v → V u → V v := by
    rintro u v huv hu σ hσ e c ha hb
    obtain ⟨d, hd, rfl⟩ := pointGlued_symm huv
    rw [← e] at hd
    have hda : d ≠ σ a := fun e' => hxa (by
      have hd' : (x.map σ).1 d = 0 := hd
      rwa [e', Point.map_apply] at hd')
    have hdb : d ≠ σ b := fun e' => hxb (by
      have hd' : (x.map σ).1 d = 0 := hd
      rwa [e', Point.map_apply] at hd')
    set k := (v.1, d)
    have hk : IsSlot g N t a b k σ := ⟨hσ, hda, hdb⟩
    have hk' := hk.glue
    have := hglue _ _ hk' (hu _ hk'.1 (by rw [← e]; rfl) _ hk'.2.1 hk'.2.2)
    rw [g.partner_partner, g.vertexMap_partner, inv_mul_cancel_left] at this
    exact hside _ _ c σ hk ⟨hσ, ha, hb⟩ this
  have iff : ∀ u v, EqvGen (PointGlued g) u v → (V u ↔ V v) := by
    intro u v huv
    induction huv with
    | rel u v e => exact ⟨step u v e, step v u (pointGlued_symm e)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have start : V (f₀.1, x.map σ₀) := by
    intro σ hσ e c ha hb
    obtain ⟨ea, eb⟩ := h₀.1.eq_of_map hrev hσ hab hxa hxb (e ▸ hx.map σ₀)
    refine hcongr _ σ₀ σ ea eb (hside f₀.1 f₀.2 c σ₀ h₀ ⟨h₀.1, ea ▸ ha, eb ▸ hb⟩ hG)
  exact (iff _ _ (EqvGen.trans _ _ _ (EqvGen.symm _ _ (h₀.1.2 x hx)) (h.1.2 x hx))).1 start
    σ h.1 rfl f.2 h.2.1 h.2.2

/-- A slot is covered when the coloured gap or the one of the other side is a bigon there. -/
def IsCovered (Q : State g N) (p x r y : Point N) (f : τ × Fin 4) (σ : Equiv.Perm (Fin 4)) :
    Prop :=
  Q.rel f (p.map σ) (r.map σ) ∨ Q.dualRel f (x.map σ) (y.map σ)

/-- States that differ by moving ends are linked. -/
theorem linkedBelow_of_reflTransGen_endMove {A B : State g N} {w : ℕ}
    (h : ReflTransGen (fun R R' : State g N => ∃ (P : τ → Set (Point N)) (hP : R.IsEndMove P),
      R' = R.fill P hP.1) A B) (hA : A.IsSpherical) (hw : A.weight < w) :
    LinkedBelow w A B := by
  suffices LinkedBelow w A B ∧ B.IsSpherical ∧ B.weight < w from this.1
  induction h with
  | refl => exact ⟨EqvGen.refl _, hA, hw⟩
  | tail _ hbc ih =>
    obtain ⟨P, hP, rfl⟩ := hbc
    obtain ⟨hl, hs, hw'⟩ := ih
    refine ⟨EqvGen.trans _ _ _ hl (EqvGen.rel _ _ ?_), hP.isSpherical_iff.2 hs,
      hP.weight_eq ▸ hw'⟩
    exact ⟨hs, hP.isSpherical_iff.2 hs, hw', hP.weight_eq ▸ hw', .inr (.inr ⟨P, hP, rfl⟩)⟩

/-- A run of points of an edge is a run at each slot of the edge. -/
theorem IsSlot.rel_map {S : State g N} {f : τ × Fin 4} {σ : Equiv.Perm (Fin 4)}
    (hs : IsSlot g N t a b f σ) (hab : a ≠ b) {u v : Point N} (hu : u.OnEdge a b)
    (hv : v.OnEdge a b) (hle : u.1 b ≤ v.1 b)
    (hin : ∀ z, z.OnEdge a b → u.1 b ≤ z.1 b → z.1 b ≤ v.1 b → z ∈ S.pts t) :
    S.rel f (u.map σ) (v.map σ) :=
  rel_of_edge (σ.injective.ne hab) hs.2.1 hs.2.2 (hu.map σ) (hv.map σ) (by simpa using hle)
    fun z hz h₁ h₂ => by
      obtain ⟨z, hz0, rfl⟩ := Point.OnEdge.comap (show z.OnEdge (σ a) (σ b) from hz)
      simp only [Point.map_apply] at h₁ h₂
      exact (S.mem_iff_of_mem_pointClass (hs.1.2 z hz0)).2 (hin z hz0 h₁ h₂)

namespace IsOverlap

variable (h : Q.IsOverlap t a b p x r y)
include h

/-- Points between two points of the edge. -/
theorem strictBetween_iff {u v w : Point N} (hu : u.OnEdge a b) (hv : v.OnEdge a b)
    (hlt : u.1 b < v.1 b) :
    Point.StrictBetween u w v ↔ w.OnEdge a b ∧ u.1 b < w.1 b ∧ w.1 b < v.1 b :=
  Point.strictBetween_iff_of_lt h.ne (fun c ha hb => ⟨hu c ha hb, hv c ha hb⟩) hlt

/-- Neither end of the edge interval is glued to a point strictly inside. -/
theorem notMem_gapPoints_of_onEdge (hrev : g.HasNoReversedEdge) {u v w : Point N}
    (hu : u.OnEdge a b) (hv : v.OnEdge a b) (hlt : u.1 b < v.1 b) (hw : w.OnEdge a b)
    (hout : w.1 b ≤ u.1 b ∨ v.1 b ≤ w.1 b) : w ∉ gapPoints g t u v t := by
  intro e
  simp only [gapPoints, Set.mem_iUnion, exists_prop] at e
  obtain ⟨z, hz, hwz⟩ := e
  obtain ⟨hz0, h1, h2⟩ := (h.strictBetween_iff hu hv hlt).1 hz
  have := Point.OnEdge.add_eq hz0 h.ne
  have := v.le_succ b
  obtain rfl := eq_of_mem_pointClass_of_onEdge hrev h.ne hz0 hw (by omega) (by omega) hwz
  omega

/-- A point of the gap between the outer ends lies in one of the two overlapping gaps. -/
theorem mem_gapPoints_or {s : τ} {u : Point N} (hu : u ∈ gapPoints g t p y s) :
    u ∈ gapPoints g t p r s ∨ u ∈ gapPoints g t x y s := by
  have hpx := h.lt_left
  have hxr := h.succ
  have hry := h.lt_right
  simp only [gapPoints, Set.mem_iUnion, exists_prop] at hu
  obtain ⟨w, hw, huw⟩ := hu
  obtain ⟨hw0, h1, h2⟩ := (h.strictBetween_iff h.onEdge_left h.onEdge_right (by omega)).1 hw
  rcases lt_or_ge (w.1 b) (r.1 b) with e | e
  · exact .inl (Set.mem_iUnion₂.2
      ⟨w, (h.strictBetween_iff h.onEdge_left h.onEdge_near (by omega)).2 ⟨hw0, h1, e⟩, huw⟩)
  · exact .inr (Set.mem_iUnion₂.2
      ⟨w, (h.strictBetween_iff h.onEdge_far h.onEdge_right (by omega)).2 ⟨hw0, by omega, h2⟩, huw⟩)

/-- **With a bigon in every face at the edge** the two fills differ by moving the end of a run. -/
theorem fill_eq_of_covered (hrev : g.HasNoReversedEdge)
    (hall : ∀ f σ, IsSlot g N t a b f σ → Q.IsCovered p x r y f σ) :
    (Q.restrict (gapPoints g t x y) (isGlueInvariant_gapPoints t x y)).fill (gapPoints g t p y)
      (isGlueInvariant_gapPoints t p y) = Q.fillGap t p r := by
  have hpx := h.lt_left
  have hxr := h.succ
  have hry := h.lt_right
  have hbtw := fun {u v : Point N} (hu : u.OnEdge a b) (hv : v.OnEdge a b) (hlt : u.1 b < v.1 b)
    {w : Point N} => h.strictBetween_iff (w := w) hu hv hlt
  set U := gapPoints g t p y
  set V := gapPoints g t x y
  have hU : IsGlueInvariant g U := isGlueInvariant_gapPoints t p y
  have hV : IsGlueInvariant g V := isGlueInvariant_gapPoints t x y
  set B := Q.restrict V hV
  set C := B.fill U hU
  have hVQ : ∀ s u, u ∈ V s → u ∈ Q.pts s := fun s u e =>
    not_not.1 (h.dualGap.notMem_gapPoints e)
  have hsubA : ∀ s, gapPoints g t p r s ⊆ U s := fun s => Set.iUnion₂_mono' fun w hw => by
    obtain ⟨hw0, h1, h2⟩ := (hbtw h.onEdge_left h.onEdge_near (by omega)).1 hw
    exact ⟨w, (hbtw h.onEdge_left h.onEdge_right (by omega)).2 ⟨hw0, h1, by omega⟩, subset_rfl⟩
  have hsubB : ∀ s, V s ⊆ U s := fun s => Set.iUnion₂_mono' fun w hw => by
    obtain ⟨hw0, h1, h2⟩ := (hbtw h.onEdge_far h.onEdge_right (by omega)).1 hw
    exact ⟨w, (hbtw h.onEdge_left h.onEdge_right (by omega)).2 ⟨hw0, by omega, h2⟩, subset_rfl⟩
  have hP := isGlueInvariant_gapPoints (g := g) t p r
  refine le_antisymm ((fill_le_iff _ hU).2 ⟨(Q.restrict_le hV).trans (Q.le_fill hP),
    fun s u hu => (Q.mem_fill_pts hP).2 ((h.mem_gapPoints_or hu).symm.imp_left (hVQ s u))⟩)
    ((fill_le_iff _ hP).2 ⟨?_, fun s u hu => (mem_fill_pts _ hU).2 (.inr (hsubA s hu))⟩)
  have hpts : ∀ {s : τ} {u : Point N}, u ∈ Q.pts s → u ∈ C.pts s := fun {s u} hu => by
    by_cases hv : u ∈ V s
    · exact (mem_fill_pts _ hU).2 (.inr (hsubB s hv))
    · exact (mem_fill_pts _ hU).2 (.inl ⟨hu, hv⟩)
  refine ⟨fun s u hu => hpts hu, fun f u v huv => ?_⟩
  have hkeep : ∀ {u v : Point N}, Q.rel f u v → u ∉ V f.1 → v ∉ V f.1 → C.rel f u v :=
    fun e hu hv => (B.le_fill hU).2 _ _ _ ⟨e, hu, hv⟩
  -- a removed point keeps its region, or the whole region is removed with it
  have key : ∀ {u : Point N}, u.OnFace f.2 → u ∈ Q.pts f.1 →
      (∃ u', u' ∉ V f.1 ∧ Q.rel f u u' ∧ C.rel f u u') ∨ ∀ v, Q.rel f u v → C.rel f u v := by
    intro u hu huY
    by_cases huV : u ∈ V f.1
    swap
    · exact .inl ⟨u, huV, Q.rel_refl f u hu huY, C.rel_refl f u hu (hpts huY)⟩
    simp only [V, gapPoints, Set.mem_iUnion, exists_prop] at huV
    obtain ⟨w, hw, huw⟩ := huV
    obtain ⟨hw0, h1, h2⟩ := (hbtw h.onEdge_far h.onEdge_right (by omega)).1 hw
    have := hw0.add_eq h.ne
    have := y.le_succ b
    obtain ⟨σ, hσ, rfl⟩ := exists_isEdgeCopy (a := a) (b := b) (by omega) (by omega) huw
    have hwσ : (w.map σ).1 f.2 = 0 := hu
    have ha : f.2 ≠ σ a := fun e => by
      rw [e, Point.map_apply] at hwσ
      omega
    have hb : f.2 ≠ σ b := fun e => by
      rw [e, Point.map_apply] at hwσ
      omega
    -- runs of the edge are runs at the copy
    have run := fun {S : State g N} {u v : Point N} =>
      IsSlot.rel_map (S := S) (u := u) (v := v) (show IsSlot g N t a b f σ from ⟨hσ, ha, hb⟩) h.ne
    have hBmem : ∀ z, z.OnEdge a b → x.1 b < z.1 b → z.1 b < y.1 b → z ∈ V t := fun z hz h₁ h₂ =>
      IsGap.mem_gapPoints ((hbtw h.onEdge_far h.onEdge_right (by omega)).2 ⟨hz, h₁, h₂⟩)
    have hCmem : ∀ z, z.OnEdge a b → p.1 b < z.1 b → z.1 b < y.1 b → z ∈ C.pts t :=
      fun z hz h₁ h₂ => (mem_fill_pts _ hU).2 (.inr (IsGap.mem_gapPoints
        ((hbtw h.onEdge_left h.onEdge_right (by omega)).2 ⟨hz, h₁, h₂⟩)))
    rcases hall f σ ⟨hσ, ha, hb⟩ with hA | hB
    · left
      refine ⟨p.map σ, fun e => h.notMem_gapPoints_of_onEdge hrev h.onEdge_far h.onEdge_right
        (by omega) h.onEdge_left (.inl hpx.le)
        ((hV.mem_iff_of_mem_pointClass (hσ.2 p h.onEdge_left)).1 e), ?_, ?_⟩
      · exact Q.rel_trans _ _ _ _ (Q.rel_symm _ _ _ (run h.onEdge_near hw0 (by omega)
          fun z hz h₁ h₂ => hVQ _ _ (hBmem z hz (by omega) (by omega)))) (Q.rel_symm _ _ _ hA)
      · refine C.rel_symm _ _ _ (run h.onEdge_left hw0 (by omega) fun z hz h₁ h₂ => ?_)
        rcases h₁.lt_or_eq with e | e
        · exact hCmem z hz e (by omega)
        · exact Point.eq_of_edge h.ne h.onEdge_left hz e ▸ hpts h.gap.left_mem
    · right
      intro v hv
      have hlt : x.1 b < y.1 b := by omega
      have hv' := (strictBetween_iff_of_dualRel hB ⟨_, hw.map σ⟩ hv).1 (hw.map σ)
      have hv0 := hv'.map σ⁻¹
      simp only [Point.map_inv_map] at hv0
      obtain ⟨hv0, h₁, h₂⟩ := (hbtw h.onEdge_far h.onEdge_right hlt).1 hv0
      have hve : v = (v.map σ⁻¹).map σ := by simp [← Point.map_mul]
      rw [hve]
      rcases le_total (w.1 b) ((v.map σ⁻¹).1 b) with e | e
      · exact run hw0 hv0 e fun z hz _ _ => hCmem z hz (by omega) (by omega)
      · exact C.rel_symm _ _ _ (run hv0 hw0 e fun z hz _ _ => hCmem z hz (by omega) (by omega))
  obtain ⟨hu, hv, huY, hvY⟩ := Q.rel_mem' huv
  rcases key hu huY with ⟨u', hu', huu', hCu⟩ | hall'
  swap
  · exact hall' v huv
  rcases key hv hvY with ⟨v', hv', hvv', hCv⟩ | hall'
  · refine C.rel_trans _ _ _ _ hCu (C.rel_trans _ _ _ _ (hkeep ?_ hu' hv') (C.rel_symm _ _ _ hCv))
    exact Q.rel_trans _ _ _ _ (Q.rel_symm _ _ _ huu') (Q.rel_trans _ _ _ _ huv hvv')
  · exact C.rel_symm _ _ _ (hall' u (Q.rel_symm _ _ _ huv))

/-- A slot of the other side gives the fill of that side. -/
theorem bigonFill_dual {f : τ × Fin 4} {σ : Equiv.Perm (Fin 4)} (hs : IsSlot g N t a b f σ)
    (hrel : Q.dualRel f (x.map σ) (y.map σ)) : BigonFill Q (Q.dual.fillGap t x y).dual := by
  obtain ⟨hb, e⟩ := h.isBigon_dual hs hrel
  exact .inr ⟨f, _, _, hb, by simp only [fillGap, dual_dual, e]⟩

variable [Finite τ]

/-- With a bigon in every face at the edge the fills are linked below the state. -/
theorem linkedBelow_of_covered (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)
    (hB : BigonFill Q (Q.dual.fillGap t x y).dual)
    (hall : ∀ f σ, IsSlot g N t a b f σ → Q.IsCovered p x r y f σ) :
    LinkedBelow Q.weight (Q.fillGap t p r) (Q.dual.fillGap t x y).dual := by
  have hV := isGlueInvariant_gapPoints (g := g) t x y
  have hBeq : (Q.dual.fillGap t x y).dual = Q.restrict _ hV := by
    rw [fillGap, dual_fill, dual_dual]
  rw [hBeq] at hB ⊢
  refine EqvGen.symm _ _ ?_
  rw [← h.fill_eq_of_covered hrev hall]
  have hpy : p.1 b < y.1 b := by
    have := h.lt_left
    have := h.succ
    have := h.lt_right
    omega
  refine linkedBelow_of_reflTransGen_endMove (reflTransGen_endMove _ h.ne
    (fun c ha hb => ⟨h.onEdge_left c ha hb, h.onEdge_right c ha hb⟩) hpy ⟨h.gap.left_mem, ?_⟩
    (fun e => h.dualGap.right_mem e.1) (fun z hz e => ?_) (fun u v hu hv e => ?_) ?_)
    (hB.isSpherical hrev hQ) (weight_lt_of_step hB.step)
  · exact h.notMem_gapPoints_of_onEdge hrev h.onEdge_far h.onEdge_right
      (by have := h.succ; have := h.lt_right; omega) h.onEdge_left (.inl h.lt_left.le)
  · obtain ⟨hz0, h1, h2⟩ := (h.strictBetween_iff h.onEdge_left h.onEdge_right hpy).1 hz
    have := h.succ
    have := h.lt_right
    rcases lt_or_ge (z.1 b) (r.1 b) with hlt | hge
    · exact h.gap.notMem_of_between z ((h.strictBetween_iff h.onEdge_left h.onEdge_near
        (by omega)).2 ⟨hz0, h1, hlt⟩) e.1
    · exact e.2 (IsGap.mem_gapPoints ((h.strictBetween_iff h.onEdge_far h.onEdge_right
        (by omega)).2 ⟨hz0, by omega, h2⟩))
  · obtain ⟨hu0, h1, h2⟩ := (h.strictBetween_iff h.onEdge_left h.onEdge_right hpy).1 hu
    obtain ⟨hv0, -, -⟩ := (h.strictBetween_iff h.onEdge_left h.onEdge_right hpy).1 hv
    have := Point.OnEdge.add_eq hu0 h.ne
    have := y.le_succ b
    exact eq_of_mem_pointClass_of_onEdge hrev h.ne hu0 hv0 (by omega) (by omega) e
  · exact h.notMem_gapPoints_of_onEdge hrev h.onEdge_left h.onEdge_right hpy h.onEdge_right
      (.inr le_rfl)

/-- A flip spreads the coloured bigon to the other face and keeps every bigon. -/
private theorem exists_spread_left (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)
    {f₁ : τ × Fin 4} {π₁ : Equiv.Perm (Fin 4)} (hs₁ : IsSlot g N t a b f₁ π₁)
    (hB : Q.dualRel f₁ (x.map π₁) (y.map π₁)) {s : τ} {c c' : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (hs : IsSlot g N t a b (s, c) σ) (hs' : IsSlot g N t a b (s, c') σ)
    (hA : Q.rel (s, c) (p.map σ) (r.map σ)) (hbad : ¬ Q.IsCovered p x r y (s, c') σ) :
    ∃ R, Flip Q R ∧ R.rel (s, c') (p.map σ) (r.map σ) ∧
      (∀ f π, IsSlot g N t a b f π → Q.rel f (p.map π) (r.map π) →
        R.rel f (p.map π) (r.map π)) ∧
      (∀ f π, IsSlot g N t a b f π → Q.dualRel f (x.map π) (y.map π) →
        R.dualRel f (x.map π) (y.map π)) ∧
      LinkedBelow Q.weight (Q.fillGap t p r) (R.fillGap t p r) ∧
      LinkedBelow Q.weight (Q.dual.fillGap t x y).dual (R.dual.fillGap t x y).dual := by
  obtain ⟨hbA, eA⟩ := h.isBigon hs hA
  have hpc : (p.map σ).OnFace c' := (h.onEdge_left.map σ).onFace hs'.2.1 hs'.2.2
  have hrc : (r.map σ).OnFace c' := (h.onEdge_near.map σ).onFace hs'.2.1 hs'.2.2
  obtain ⟨φ, ψ, he, rfl⟩ := hbA.isGap.exists_gapEnds hpc hrc
  obtain ⟨R, -, hb, hgood, hbig, heq⟩ := he.exists_band hbA.isShort fun e => hbad (.inl e)
  have hf := hgood.flip hQ
  simp only [fillGap, eA] at heq
  -- the band misses the run inside each bigon of the other side
  have hkey : ∀ π, IsSlot g N t a b (s, φ.face) π →
      Q.dualRel (s, φ.face) (x.map π) (y.map π) →
      R.dualRel (s, φ.face) (x.map π) (y.map π) := by
    intro π hπ hd
    by_contra hkill
    have hlt : x.1 b < y.1 b := (Nat.lt_succ_self _).trans (lt_of_eq_of_lt h.succ h.lt_right)
    have hne : ∀ w : Point N, w.OnEdge a b →
        ¬ Point.StrictBetween (x.map π) (w.map σ) (y.map π) := by
      intro w hw hbt
      have hz := hbt.map π⁻¹
      simp only [Point.map_inv_map] at hz
      obtain ⟨hz0, h1, h2⟩ := (h.strictBetween_iff h.onEdge_far h.onEdge_right hlt).1 hz
      have := Point.OnEdge.add_eq hz0 h.ne
      have := y.le_succ b
      obtain ⟨ea, eb⟩ := hs'.1.eq_of_map hrev hπ.1 h.ne
        (z := (w.map σ).map π⁻¹) (by omega) (by omega)
        (by simpa [← Point.map_mul] using hw.map σ)
      refine hbad (.inr ?_)
      rwa [h.onEdge_far.map_eq_map h.ne ea eb, h.onEdge_right.map_eq_map h.ne ea eb] at hd
    rcases (h.isBigon_dual hπ hd).1.strictBetween_of_band hb hkill with e | e
    exacts [hne p h.onEdge_left e, hne r h.onEdge_near e]
  refine ⟨R, hf, hbig.rel, fun f π _ e => hb.le.2 f _ _ e, fun f π hπ hd => ?_, ?_, ?_⟩
  · by_cases hf1 : f = (s, φ.face)
    · subst hf1
      exact hkey π hπ hd
    by_cases hf2 : f = g.partner (s, φ.face)
    · have hπ' := hπ.glue
      have hd' := Q.dual.rel_map f _ _ hd
      rw [hf2, g.partner_partner] at hπ' hd'
      have := R.dual.rel_map _ _ _ (hkey _ hπ' hd')
      simpa [hf2, dual_rel, g.vertexMap_partner, ← Point.map_mul] using this
    obtain ⟨h₁, h₂, h₃, h₄, hsep⟩ := hd
    exact ⟨h₁, h₂, hb.pts_eq.symm ▸ h₃, hb.pts_eq.symm ▸ h₄,
      fun u v e => hsep u v (hb.rel_eq f hf1 hf2 ▸ e)⟩
  · rw [show R.fillGap t p r = Q.fillGap t p r from heq]
    exact EqvGen.refl _
  obtain ⟨hbB, eB⟩ := h.isBigon_dual hs₁ hB
  have hfill : ∀ S : State g N, S.fillGap f₁.1 (x.map π₁) (y.map π₁) = S.fillGap t x y :=
    fun S => by simp only [fillGap, eB]
  have hw := weight_lt_of_step (h.bigonFill_dual hs₁ hB).step
  rcases hf.dual.fillGap_eq_or_flip hrev (.inl hbB) with e | e <;> rw [hfill, hfill] at e
  · rw [e]
    exact EqvGen.refl _
  · exact linkedBelow_of_flip e.dual hw

/-- **A flip spreads a bigon to the next face** at a copy of the edge and keeps every bigon. -/
theorem exists_spread (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)
    {f₀ : τ × Fin 4} {π₀ : Equiv.Perm (Fin 4)} (hs₀ : IsSlot g N t a b f₀ π₀)
    (hA : Q.rel f₀ (p.map π₀) (r.map π₀))
    {f₁ : τ × Fin 4} {π₁ : Equiv.Perm (Fin 4)} (hs₁ : IsSlot g N t a b f₁ π₁)
    (hB : Q.dualRel f₁ (x.map π₁) (y.map π₁)) {s : τ} {c c' : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (hs : IsSlot g N t a b (s, c) σ) (hs' : IsSlot g N t a b (s, c') σ)
    (hc : Q.IsCovered p x r y (s, c) σ) (hbad : ¬ Q.IsCovered p x r y (s, c') σ) :
    ∃ R, Flip Q R ∧ R.IsCovered p x r y (s, c') σ ∧
      (∀ f π, IsSlot g N t a b f π → Q.rel f (p.map π) (r.map π) →
        R.rel f (p.map π) (r.map π)) ∧
      (∀ f π, IsSlot g N t a b f π → Q.dualRel f (x.map π) (y.map π) →
        R.dualRel f (x.map π) (y.map π)) ∧
      LinkedBelow Q.weight (Q.fillGap t p r) (R.fillGap t p r) ∧
      LinkedBelow Q.weight (Q.dual.fillGap t x y).dual (R.dual.fillGap t x y).dual := by
  rcases hc with hc | hc
  · obtain ⟨R, hf, h₁, h₂, h₃, h₄, h₅⟩ := h.exists_spread_left hrev hQ hs₁ hB hs hs' hc hbad
    exact ⟨R, hf, .inl h₁, h₂, h₃, h₄, h₅⟩
  have hdd : ∀ {f : τ × Fin 4} {u v : Point N}, Q.rel f u v → Q.dual.dualRel f v u := by
    intro f u v e
    have e' := Q.rel_symm f u v e
    rwa [← Q.dual_dual] at e'
  have hbad' : ¬ Q.dual.IsCovered y r x p (s, c') σ := fun e => hbad <| e.elim
    (fun e => .inr (Q.dual.rel_symm _ _ _ e)) fun e => .inl (by
      have e' := Q.dual.dual.rel_symm _ _ _ e
      rwa [Q.dual_dual] at e')
  obtain ⟨R, hf, h₁, h₂, h₃, h₄, h₅⟩ := h.dual.exists_spread_left hrev
    (Q.isSpherical_dual_iff.2 hQ) hs₀.symm (hdd hA) hs.symm hs'.symm (Q.dual.rel_symm _ _ _ hc)
    hbad'
  refine ⟨R.dual, by simpa using hf.dual,
      .inr (show R.dual.dual.rel _ _ _ from R.dual_dual.symm ▸ R.rel_symm _ _ _ h₁),
    fun f π hπ e => R.dual.rel_symm _ _ _ (h₃ f π hπ.symm (hdd e)),
    fun f π hπ e => ?_, ?_, ?_⟩
  · have e' := R.rel_symm _ _ _ (h₂ f π hπ.symm (Q.dual.rel_symm _ _ _ e))
    rwa [← R.dual_dual] at e'
  · have := h₅.dual
    simpa [weight_dual, fillGap_symm] using this
  · have := h₄.dual
    simpa [weight_dual, fillGap_symm] using this

/-- **Overlapping bigons of one state have linked fills.** -/
theorem linkedBelow (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)
    {f₀ : τ × Fin 4} {π₀ : Equiv.Perm (Fin 4)} (hs₀ : IsSlot g N t a b f₀ π₀)
    (hA : Q.rel f₀ (p.map π₀) (r.map π₀))
    {f₁ : τ × Fin 4} {π₁ : Equiv.Perm (Fin 4)} (hs₁ : IsSlot g N t a b f₁ π₁)
    (hB : Q.dualRel f₁ (x.map π₁) (y.map π₁)) :
    LinkedBelow Q.weight (Q.fillGap t p r) (Q.dual.fillGap t x y).dual := by
  let bad : State g N → Set ((τ × Fin 4) × Equiv.Perm (Fin 4)) := fun R =>
    {z | IsSlot g N t a b z.1 z.2 ∧ ¬ R.IsCovered p x r y z.1 z.2}
  induction hn : (bad Q).ncard using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
  by_cases hall : ∀ f σ, IsSlot g N t a b f σ → Q.IsCovered p x r y f σ
  · exact h.linkedBelow_of_covered hrev hQ (h.bigonFill_dual hs₁ hB) hall
  obtain ⟨s, c, c', σ, hs, hs', hc, hbad⟩ : ∃ s c c' σ, IsSlot g N t a b (s, c) σ ∧
      IsSlot g N t a b (s, c') σ ∧ Q.IsCovered p x r y (s, c) σ ∧
        ¬ Q.IsCovered p x r y (s, c') σ := by
    by_contra hno
    refine hall fun f σ hσ => forall_isSlot_of_spread hrev h.ne h.onEdge_far h.inner.1 h.inner.2.1
      (G := Q.IsCovered p x r y) (fun f σ _ e => e.imp (Q.rel_map f _ _) (Q.dual.rel_map f _ _))
      (fun f σ π ha hb e => ?_) (fun s c c' σ hs hs' e => by_contra fun e' =>
        hno ⟨s, c, c', σ, hs, hs', e, e'⟩) hs₀ (.inl hA) hσ
    simpa only [IsCovered, h.onEdge_left.map_eq_map h.ne ha hb,
      h.onEdge_far.map_eq_map h.ne ha hb, h.onEdge_near.map_eq_map h.ne ha hb,
      h.onEdge_right.map_eq_map h.ne ha hb] using e
  obtain ⟨R, hf, hnew, hkA, hkB, hlA, hlB⟩ := h.exists_spread hrev hQ hs₀ hA hs₁ hB hs hs' hc hbad
  have hlt : (bad R).ncard < n := by
    rw [← hn]
    have hsub : bad R ⊆ bad Q := fun z hz =>
      ⟨hz.1, fun e => hz.2 (Or.imp (hkA _ _ hz.1) (hkB _ _ hz.1) e)⟩
    exact Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset hsub).2 ⟨((s, c'), σ), ⟨hs', hbad⟩, fun e => e.2 hnew⟩)
  have := ih _ hlt (h.congr hf.pts_eq) hf.right (hkA _ _ hs₀ hA) (hkB _ _ hs₁ hB) rfl
  rw [hf.weight_eq] at this
  exact EqvGen.trans _ _ _ hlA (EqvGen.trans _ _ _ this (EqvGen.symm _ _ hlB))

end IsOverlap

/-- **Two bigons of one spherical state have linked fills.** -/
theorem linkedBelow_bigonFills [Finite τ] (hrev : g.HasNoReversedEdge) {A B : State g N}
    (hQ : Q.IsSpherical) (hA : BigonFill Q A) (hB : BigonFill Q B) :
    LinkedBelow Q.weight A B := by
  -- two bigons of one side
  have same : ∀ {Q : State g N} {f f' : τ × Fin 4} {p r p' r' : Point N}, Q.IsSpherical →
      Q.IsBigon f p r → Q.IsBigon f' p' r' →
      LinkedBelow Q.weight (Q.fillGap f.1 p r) (Q.fillGap f'.1 p' r') := by
    intro Q f f' p r p' r' hQ h h'
    refine linkedBelow_of_common_bigonFill hrev hQ h.bigonFill h'.bigonFill
      ((h.isGap.fill_comm h'.isGap).imp id fun ⟨e, e', ec⟩ => ?_)
    exact ⟨_, IsBigon.bigonFill ⟨e, (Q.le_fill _).2 _ _ _ h'.rel⟩,
      .inl ⟨f, p, r, ⟨e', (Q.le_fill _).2 _ _ _ h.rel⟩, ec⟩⟩
  -- two bigons of opposite sides
  have across : ∀ {f f' : τ × Fin 4} {p r x y : Point N}, Q.IsBigon f p r →
      Q.dual.IsBigon f' x y →
      LinkedBelow Q.weight (Q.fillGap f.1 p r) (Q.dual.fillGap f'.1 x y).dual := by
    intro f f' p r x y h h'
    rcases linkedBelow_or_exists_overlap hrev hQ h h' with e |
      ⟨t, a, b, p₀, x₀, r₀, y₀, σ, π, ho, hσ, hA', hπ, hB', eA, eB⟩
    · exact e
    simpa only [fillGap, eA, eB] using ho.linkedBelow hrev hQ hσ hA' hπ hB'
  rcases hA with ⟨f, p, r, hA, rfl⟩ | ⟨f, p, r, hA, eA⟩ <;>
    rcases hB with ⟨f', p', r', hB, rfl⟩ | ⟨f', p', r', hB, eB⟩
  · exact same hQ hA hB
  · rw [← B.dual_dual, eB]
    exact across hA hB
  · rw [← A.dual_dual, eA]
    exact EqvGen.symm _ _ (across hB hA)
  · rw [← A.dual_dual, eA, ← B.dual_dual, eB, ← Q.weight_dual]
    exact (same (Q.isSpherical_dual_iff.2 hQ) hA hB).dual

end State

end NormalSurfaces
