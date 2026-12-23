/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.EndPair
import Canon.Lemmas.NormalSurfaces.Confluence.Flip
import Canon.Lemmas.NormalSurfaces.Pattern.Birth

/-!
# Flips and reductions along a moved end

Moving ends of runs carries bands to bands, spherical halves to spherical halves and bigons to
bigons.  So flips and reductions correspond along the move, and the results again differ by
moving ends.

* `NormalSurfaces.State.IsEndMove.congr`: a move depends only on the coloured points.
* `NormalSurfaces.State.IsEndMove.flip`, `exists_flip_back`: flips correspond.
* `NormalSurfaces.State.IsEndMove.exists_reduction`, `exists_reduction_back`: so do reductions.
* `NormalSurfaces.State.IsEndMove.exists_descent_reduction`: both states descend alike.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A point strictly between two points of a face is on the face. -/
theorem Point.StrictBetween.onFace_mid {p z r : Point N} (h : Point.StrictBetween p z r)
    {c : Fin 4} (hp : p.OnFace c) (hr : r.OnFace c) : z.OnFace c := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := h
  have := Point.weight_add hab fun c ha hb => (h0 c ha hb).1
  have := r.le_succ b
  have hp' : p.1 c = 0 := hp
  have hr' : r.1 c = 0 := hr
  refine (h0 c (fun e => ?_) fun e => ?_).2.1 <;> subst e <;> omega

namespace State

variable {Q Q' R : State g N} {P : τ → Set (Point N)}

namespace IsEndMove

variable (h : Q.IsEndMove P)

include h in
/-- **A move depends only on the coloured points.** -/
theorem congr (hpts : Q'.pts = Q.pts) : Q'.IsEndMove P :=
  ⟨h.1, fun t p hp => by
    rw [hpts]
    exact h.2 t p hp⟩

include h in
/-- Moving the same ends keeps the points of states with the same points the same. -/
theorem fill_pts_eq (hpts : Q'.pts = Q.pts) : (Q'.fill P h.1).pts = (Q.fill P h.1).pts := by
  funext t
  ext p
  rw [mem_fill_pts, mem_fill_pts, hpts]

include h in
/-- The place where a point settles depends only on the coloured points. -/
theorem settle_congr (hpts : Q'.pts = Q.pts) (t : τ) (p : Point N) :
    (h.congr hpts).settle t p = h.settle t p := by
  by_cases hp : p ∈ P t
  · obtain ⟨h₁, h₂⟩ := (h.congr hpts).settle_spec hp
    exact (h.settle_eq hp h₁ (hpts ▸ h₂)).symm
  · rw [h.settle_of_notMem hp, (h.congr hpts).settle_of_notMem hp]

include h in
/-- A state with the points of the moved state is a moved state. -/
theorem exists_eq_fill (hpts : R.pts = (Q.fill P h.1).pts) :
    ∃ Q' : State g N, Q'.pts = Q.pts ∧ R = Q'.fill P h.1 := by
  have hR : R.dual.IsEndMove P := h.dual.congr (funext fun t => congrArg compl (congrFun hpts t))
  refine ⟨(R.dual.fill P h.1).dual, ?_, ?_⟩
  · funext t
    ext p
    rw [mem_dual_pts, mem_fill_pts, mem_dual_pts, hpts, mem_fill_pts]
    constructor
    · intro e
      by_contra hp
      by_cases hP : p ∈ P t
      · exact e (Or.inr hP)
      · exact e (Or.inl fun e' => e'.elim hp hP)
    · exact fun hp e => e.elim (fun e' => e' (Or.inl hp)) (h.notMem_of_mem hp)
  · have := hR.fill_dual
    rw [dual_dual] at this
    exact this.symm

include h in
/-- The regions in a face of two moved states agree when they agree before. -/
theorem rel_congr (hpts : Q'.pts = Q.pts) {k : τ × Fin 4} (hk : Q'.rel k = Q.rel k) :
    (Q'.fill P h.1).rel k = (Q.fill P h.1).rel k := by
  funext x y
  refine propext ?_
  rw [(h.congr hpts).rel_iff_settle, h.rel_iff_settle, h.settle_congr hpts, h.settle_congr hpts,
    h.fill_pts_eq hpts, hk]

include h in
/-- Settling agrees in the regions of coloured points. -/
theorem rel_iff_settle_right {f : τ × Fin 4} {x z : Point N} (hz : z.OnFace f.2)
    (hzY : z ∈ Q.pts f.1) (hx : x.OnFace f.2) (hxY : x ∈ (Q.fill P h.1).pts f.1) :
    (Q.fill P h.1).rel f x z ↔ Q.rel f (h.settle f.1 x) z := by
  rw [h.rel_iff_settle, h.settle_of_notMem (h.notMem_of_mem hzY)]
  exact ⟨fun e => e.2.2.2.2,
    fun e => ⟨hx, hz, hxY, (mem_fill_pts _ h.1).2 (Or.inl hzY), e⟩⟩

include h in
/-- **A band before the move gives a band after it.** -/
theorem isBandAt {f : τ × Fin 4} {p r : Point N} (hb : IsBandAt Q Q' f p r) :
    IsBandAt (Q.fill P h.1) (Q'.fill P h.1) f p r := by
  obtain ⟨hp, -, hpY, -⟩ := Q.rel_mem' hb.rel_left
  obtain ⟨hr, -, hrY, -⟩ := Q.rel_mem' hb.rel_right
  refine ⟨(Q.le_fill h.1).2 _ _ _ hb.rel_left, (Q.le_fill h.1).2 _ _ _ hb.rel_right,
    fun e => hb.not_rel ?_, h.fill_pts_eq hb.pts_eq,
    fun k hk hk' => h.rel_congr hb.pts_eq (hb.rel_eq k hk hk'), fun x y => ?_⟩
  · have := (h.rel_iff_settle.1 e).2.2.2.2
    rwa [h.settle_of_notMem (h.notMem_of_mem hpY), h.settle_of_notMem (h.notMem_of_mem hrY)]
      at this
  rw [(h.congr hb.pts_eq).rel_iff_settle, h.settle_congr hb.pts_eq, h.settle_congr hb.pts_eq,
    h.fill_pts_eq hb.pts_eq, hb.rel_iff]
  have hiff : ∀ {z : Point N}, z.OnFace f.2 → z ∈ Q.pts f.1 → ∀ w, w.OnFace f.2 →
      w ∈ (Q.fill P h.1).pts f.1 →
      ((Q.fill P h.1).rel f w z ↔ Q.rel f (h.settle f.1 w) z) ∧
        ((Q.fill P h.1).rel f z w ↔ Q.rel f z (h.settle f.1 w)) := fun hz hzY w hw hwY =>
    ⟨h.rel_iff_settle_right hz hzY hw hwY,
      ⟨fun e => Q.rel_symm _ _ _
          ((h.rel_iff_settle_right hz hzY hw hwY).1 ((Q.fill P h.1).rel_symm _ _ _ e)),
        fun e => (Q.fill P h.1).rel_symm _ _ _
          ((h.rel_iff_settle_right hz hzY hw hwY).2 (Q.rel_symm _ _ _ e))⟩⟩
  constructor
  · rintro ⟨hx, hy, hxY, hyY, e⟩
    rw [(hiff hp hpY x hx hxY).1, (hiff hr hrY x hx hxY).1, (hiff hp hpY y hy hyY).2,
      (hiff hr hrY y hy hyY).2]
    exact e.imp_left fun e => h.rel_iff_settle.2 ⟨hx, hy, hxY, hyY, e⟩
  · intro e
    obtain ⟨⟨hx, hxY⟩, hy, hyY⟩ : (x.OnFace f.2 ∧ x ∈ (Q.fill P h.1).pts f.1) ∧
        y.OnFace f.2 ∧ y ∈ (Q.fill P h.1).pts f.1 := by
      rcases e with e | ⟨e, e'⟩ | ⟨e, e'⟩
      · exact ⟨⟨(rel_mem' _ e).1, (rel_mem' _ e).2.2.1⟩, (rel_mem' _ e).2.1, (rel_mem' _ e).2.2.2⟩
      all_goals exact ⟨⟨(rel_mem' _ e).1, (rel_mem' _ e).2.2.1⟩, (rel_mem' _ e').2.1,
        (rel_mem' _ e').2.2.2⟩
    rw [(hiff hp hpY x hx hxY).1, (hiff hr hrY x hx hxY).1, (hiff hp hpY y hy hyY).2,
      (hiff hr hrY y hy hyY).2] at e
    exact ⟨hx, hy, hxY, hyY, e.imp_left fun e => (h.rel_iff_settle.1 e).2.2.2.2⟩

include h in
/-- **A band after the move comes from a band before it.** -/
theorem isBandAt_settle {f : τ × Fin 4} {p r : Point N} (hpts : Q'.pts = Q.pts)
    (hb : IsBandAt (Q.fill P h.1) (Q'.fill P h.1) f p r) :
    IsBandAt Q Q' f (h.settle f.1 p) (h.settle f.1 r) := by
  obtain ⟨hp, -, hpY, -, hp'⟩ := h.rel_iff_settle.1 hb.rel_left
  obtain ⟨hr, -, hrY, -, hr'⟩ := h.rel_iff_settle.1 hb.rel_right
  have hmem : ∀ {S : State g N}, S.pts = Q.pts → ∀ {k : τ × Fin 4} {x y : Point N},
      S.rel k x y → x.OnFace k.2 ∧ y.OnFace k.2 ∧ x ∈ (Q.fill P h.1).pts k.1 ∧
        y ∈ (Q.fill P h.1).pts k.1 ∧ h.settle k.1 x = x ∧ h.settle k.1 y = y := by
    intro S hS k x y e
    obtain ⟨hx, hy, hxY, hyY⟩ := S.rel_mem' e
    rw [hS] at hxY hyY
    exact ⟨hx, hy, (mem_fill_pts _ h.1).2 (Or.inl hxY), (mem_fill_pts _ h.1).2 (Or.inl hyY),
      h.settle_of_notMem (h.notMem_of_mem hxY), h.settle_of_notMem (h.notMem_of_mem hyY)⟩
  refine ⟨hp', hr', fun e => hb.not_rel (h.rel_iff_settle.2 ⟨hp, hr, hpY, hrY, e⟩), hpts,
    fun k hk hk' => funext fun x => funext fun y => propext ?_, fun x y => ?_⟩
  · -- away from the band both sides are the moved regions at unmoved points
    constructor <;> intro e
    · obtain ⟨hx, hy, hxY, hyY, hsx, hsy⟩ := hmem hpts e
      have := ((Q'.le_fill h.1).2 _ _ _ e)
      rw [hb.rel_eq k hk hk', h.rel_iff_settle, hsx, hsy] at this
      exact this.2.2.2.2
    · obtain ⟨hx, hy, hxY, hyY, hsx, hsy⟩ := hmem rfl e
      have := ((Q.le_fill h.1).2 _ _ _ e)
      rw [← hb.rel_eq k hk hk', (h.congr hpts).rel_iff_settle, h.settle_congr hpts,
        h.settle_congr hpts, hsx, hsy] at this
      exact this.2.2.2.2
  constructor
  · intro e
    obtain ⟨hx, hy, hxY, hyY, hsx, hsy⟩ := hmem hpts e
    have := (hb.rel_iff x y).1 ((Q'.le_fill h.1).2 _ _ _ e)
    refine this.imp (fun e => ?_) (Or.imp (fun e => ⟨?_, ?_⟩) fun e => ⟨?_, ?_⟩)
    · have := (h.rel_iff_settle.1 e).2.2.2.2
      rwa [hsx, hsy] at this
    · have := (h.rel_iff_settle.1 e.1).2.2.2.2
      rwa [hsx] at this
    · have := (h.rel_iff_settle.1 e.2).2.2.2.2
      rwa [hsy] at this
    · have := (h.rel_iff_settle.1 e.1).2.2.2.2
      rwa [hsx] at this
    · have := (h.rel_iff_settle.1 e.2).2.2.2.2
      rwa [hsy] at this
  · intro e
    have hxy : (x.OnFace f.2 ∧ x ∈ Q.pts f.1) ∧ y.OnFace f.2 ∧ y ∈ Q.pts f.1 := by
      rcases e with e | ⟨e, e'⟩ | ⟨e, e'⟩
      · exact ⟨⟨(rel_mem' _ e).1, (rel_mem' _ e).2.2.1⟩, (rel_mem' _ e).2.1, (rel_mem' _ e).2.2.2⟩
      all_goals exact ⟨⟨(rel_mem' _ e).1, (rel_mem' _ e).2.2.1⟩, (rel_mem' _ e').2.1,
        (rel_mem' _ e').2.2.2⟩
    obtain ⟨⟨hx, hxQ⟩, hy, hyQ⟩ := hxy
    have hxY := (mem_fill_pts _ h.1).2 (Or.inl hxQ)
    have hyY := (mem_fill_pts _ h.1).2 (Or.inl hyQ)
    have hsx := h.settle_of_notMem (h.notMem_of_mem hxQ)
    have hsy := h.settle_of_notMem (h.notMem_of_mem hyQ)
    have up : ∀ {a b : Point N}, a.OnFace f.2 → b.OnFace f.2 → a ∈ (Q.fill P h.1).pts f.1 →
        b ∈ (Q.fill P h.1).pts f.1 → Q.rel f (h.settle f.1 a) (h.settle f.1 b) →
          (Q.fill P h.1).rel f a b := fun ha hb haY hbY e =>
      h.rel_iff_settle.2 ⟨ha, hb, haY, hbY, e⟩
    have := (hb.rel_iff x y).2 (e.imp (fun e => up hx hy hxY hyY (hsx.symm ▸ hsy.symm ▸ e))
      (Or.imp (fun e => ⟨up hx hp hxY hpY (hsx.symm ▸ e.1), up hr hy hrY hyY (hsy.symm ▸ e.2)⟩)
        fun e => ⟨up hx hr hxY hrY (hsx.symm ▸ e.1), up hp hy hpY hyY (hsy.symm ▸ e.2)⟩))
    rw [(h.congr hpts).rel_iff_settle, h.settle_congr hpts, h.settle_congr hpts, hsx, hsy] at this
    exact this.2.2.2.2

include h in
/-- **The move keeps spherical halves.** -/
theorem isHalfSpherical_fill_iff (hpts : Q'.pts = Q.pts) (f : τ × Fin 4) :
    IsHalfSpherical (Q.fill P h.1) (Q'.fill P h.1) f ↔ IsHalfSpherical Q Q' f := by
  have hR := h.fill_pts_eq hpts
  have hpush : ∀ φ : Q.Crossing, crossingCongr hR (h.crossingEquiv φ) =
      (h.congr hpts).crossingEquiv (crossingCongr hpts φ) := by
    intro φ
    change crossingCongr hR (h.push φ) = (h.congr hpts).push (crossingCongr hpts φ)
    obtain ⟨e₁, e₂⟩ := h.push_place φ
    obtain ⟨e₁', e₂'⟩ := (h.congr hpts).push_place (crossingCongr hpts φ)
    by_cases hfar : φ.far ∈ P φ.tetrahedron
    · obtain ⟨a₁, a₂, a₃⟩ := h.push_of_mem hfar
      obtain ⟨b₁, b₂, b₃⟩ := (h.congr hpts).push_of_mem (φ := crossingCongr hpts φ) hfar
      exact Crossing.ext (e₁.trans e₁'.symm) (e₂.trans e₂'.symm) (a₁.trans b₁.symm)
        (h.eq_of_uncoloured hfar a₂ b₂ a₃ fun hy =>
          b₃ ((congrFun hpts φ.tetrahedron).symm ▸ hy))
    · obtain ⟨a₁, a₂⟩ := h.push_of_notMem hfar
      obtain ⟨b₁, b₂⟩ := (h.congr hpts).push_of_notMem (φ := crossingCongr hpts φ) hfar
      exact Crossing.ext (e₁.trans e₁'.symm) (e₂.trans e₂'.symm) (a₁.trans b₁.symm)
        (a₂.trans b₂.symm)
  have hslot : ∀ φ : Q.Crossing, (h.crossingEquiv φ).faceSlot = φ.faceSlot := fun φ =>
    Prod.ext (h.push_place φ).1 (h.push_place φ).2
  have hend : ∀ φ : Q.Crossing,
      h.crossingEquiv (halfEnd hpts f φ) = halfEnd hR f (h.crossingEquiv φ) := by
    intro φ
    by_cases hφ : φ.faceSlot = f
    · rw [halfEnd_of_eq hpts hφ, halfEnd_of_eq hR ((hslot φ).trans hφ)]
      refine (crossingCongr hR).injective ?_
      rw [hpush, crossingCongr_endPermOf, crossingCongr_endPermOf, hpush]
      exact (h.congr hpts).push_endPerm _
    · rw [halfEnd_of_ne hpts hφ, halfEnd_of_ne hR fun e => hφ ((hslot φ).symm.trans e)]
      exact h.push_endPerm φ
  have key := FlagMove.defect_congr (h.crossingEquiv.prodCongr (Equiv.refl Bool))
    (r₀ := FlagMove.pillowEnd (halfEnd hpts f))
    (r₁ := FlagMove.pillowSide Q.sidePerm Q.sheetPerm) (r₂ := FlagMove.pillowSheet)
    (s₀ := FlagMove.pillowEnd (halfEnd hR f))
    (s₁ := FlagMove.pillowSide (Q.fill P h.1).sidePerm (Q.fill P h.1).sheetPerm)
    (s₂ := FlagMove.pillowSheet)
    (fun x => Prod.ext (hend x.1) rfl)
    (fun ⟨φ, b⟩ => by
      cases b
      · exact Prod.ext (h.push_sidePerm φ) rfl
      · exact Prod.ext (h.push_sheetPerm φ) rfl)
    fun _ => rfl
  unfold IsHalfSpherical FlagMove.IsSpherical
  exact ⟨fun ⟨_, e⟩ => ⟨hpts, key.trans e⟩, fun ⟨_, e⟩ => ⟨hR, key.symm.trans e⟩⟩

include h in
/-- **A flip before the move gives a flip after it.** -/
theorem flip (hf : Flip Q Q') : Flip (Q.fill P h.1) (Q'.fill P h.1) := by
  have hpts := hf.pts_eq
  obtain ⟨f, p, r, hb, hs⟩ := hf.exists_band
  refine ⟨h.isSpherical_iff.2 hf.left, (h.congr hpts).isSpherical_iff.2 hf.right, f, p, r,
    hb.imp h.isBandAt (h.congr hpts).isBandAt, (h.isHalfSpherical_fill_iff hpts f).2 hs⟩

include h in
/-- **A flip after the move comes from a flip before it.** -/
theorem exists_flip_back (hf : Flip (Q.fill P h.1) R) :
    ∃ Q', Flip Q Q' ∧ ∃ h' : Q'.IsEndMove P, R = Q'.fill P h'.1 := by
  obtain ⟨Q', hpts, rfl⟩ := h.exists_eq_fill hf.pts_eq
  obtain ⟨f, p, r, hb, hs⟩ := hf.exists_band
  exact ⟨Q', ⟨h.isSpherical_iff.1 hf.left, (h.congr hpts).isSpherical_iff.1 hf.right, f,
    h.settle f.1 p, h.settle f.1 r, hb.imp (fun e => h.isBandAt_settle hpts e)
      (fun e => h.settle_congr hpts f.1 p ▸ h.settle_congr hpts f.1 r ▸
        (h.congr hpts).isBandAt_settle hpts.symm e),
    (h.isHalfSpherical_fill_iff hpts f).1 hs⟩, h.congr hpts, rfl⟩

include h in
/-- A bigon before the move gives one after it. -/
theorem exists_bigon {f : τ × Fin 4} {p r : Point N} (hb : Q.IsBigon f p r) :
    ∃ (p' r' : Point N) (hQ : (Q.fillGap f.1 p r).IsEndMove fun s =>
        P s \ gapPoints g f.1 p r s), (Q.fill P h.1).IsBigon f p' r' ∧
      (Q.fill P h.1).fillGap f.1 p' r' = (Q.fillGap f.1 p r).fill _ hQ.1 := by
  obtain ⟨p', r', hg', hp, hr, hsub, hsplit⟩ := h.exists_gap_after hb.isGap
  obtain ⟨hQ, e⟩ := h.fillGap_eq hb.isGap hsub hsplit
  obtain ⟨hp0, hr0, -, -⟩ := Q.rel_mem' hb.rel
  obtain ⟨z, hz⟩ := hg'.exists_between
  have hzf : z.OnFace f.2 := (hsub z hz).onFace_mid hp0 hr0
  exact ⟨p', r', hQ, ⟨hg', h.rel_iff_settle.2 ⟨(hz.onFace hzf).1, (hz.onFace hzf).2, hg'.left_mem,
    hg'.right_mem, by rw [hp, hr]; exact hb.rel⟩⟩, e⟩

include h in
/-- A bigon after the move comes from one before it. -/
theorem exists_bigon_back {f : τ × Fin 4} {p r : Point N}
    (hb : (Q.fill P h.1).IsBigon f p r) :
    ∃ (p' r' : Point N) (hQ : (Q.fillGap f.1 p' r').IsEndMove fun s =>
        P s \ gapPoints g f.1 p' r' s), Q.IsBigon f p' r' ∧
      (Q.fill P h.1).fillGap f.1 p r = (Q.fillGap f.1 p' r').fill _ hQ.1 := by
  obtain ⟨hg', hsub, hsplit⟩ := h.exists_gap_before hb.isGap
  obtain ⟨hQ, e⟩ := h.fillGap_eq hg' hsub hsplit
  exact ⟨_, _, hQ, ⟨hg', (h.rel_iff_settle.1 hb.rel).2.2.2.2⟩, e⟩

include h in
/-- A bigon fill before the move gives one after it. -/
theorem exists_bigonFill {A : State g N} (hA : BigonFill Q A) :
    ∃ (P' : τ → Set (Point N)) (hA' : A.IsEndMove P'),
      BigonFill (Q.fill P h.1) (A.fill P' hA'.1) := by
  rcases hA with ⟨f, p, r, hb, rfl⟩ | ⟨f, p, r, hb, hA⟩
  · obtain ⟨p', r', hQ, hb', e⟩ := h.exists_bigon hb
    exact ⟨_, hQ, Or.inl ⟨f, p', r', hb', e.symm⟩⟩
  rw [← h.fill_dual] at hb hA
  obtain ⟨p', r', hQ, hb', e⟩ := h.dual.exists_bigon_back hb
  rw [e] at hA
  have hA' := hQ.dual
  rw [← hA, dual_dual] at hA'
  refine ⟨_, hA', Or.inr ⟨f, p', r', hb', ?_⟩⟩
  have e' := hQ.fill_dual
  simp only [← hA, dual_dual] at e'
  rw [e', dual_dual]

include h in
/-- A bigon fill after the move comes from one before it. -/
theorem exists_bigonFill_back {B : State g N} (hB : BigonFill (Q.fill P h.1) B) :
    ∃ (A : State g N) (P' : τ → Set (Point N)) (hA' : A.IsEndMove P'),
      BigonFill Q A ∧ B = A.fill P' hA'.1 := by
  rcases hB with ⟨f, p, r, hb, rfl⟩ | ⟨f, p, r, hb, hB⟩
  · obtain ⟨p', r', hQ, hb', e⟩ := h.exists_bigon_back hb
    exact ⟨_, _, hQ, Or.inl ⟨f, p', r', hb', rfl⟩, e⟩
  obtain ⟨p', r', hQ, hb', e⟩ := h.dual.exists_bigon hb
  simp only [← hB, show (Q.fill P h.1).dual.fill P h.dual.1 = Q.dual from h.fill_dual] at e hb'
  rw [← hB] at hQ
  refine ⟨(B.dual.fill _ hQ.1).dual, _, hQ.dual, Or.inr ⟨f, p', r', hb', ?_⟩, ?_⟩
  · rw [dual_dual]; exact e.symm
  · have e' := hQ.fill_dual
    rwa [dual_dual, eq_comm] at e'

include h in
/-- **A reduction before the move** gives one after it, and the results differ by moving ends. -/
theorem exists_reduction {A : State g N} (hA : Reduction Q A) :
    ∃ (P' : τ → Set (Point N)) (hA' : A.IsEndMove P'),
      Reduction (Q.fill P h.1) (A.fill P' hA'.1) := by
  obtain ⟨Q', hQ', hA⟩ := hA
  have hpts : Q'.pts = Q.pts := hQ'.elim (congrArg pts) Flip.pts_eq
  obtain ⟨P', hA', e⟩ := (h.congr hpts).exists_bigonFill hA
  refine ⟨P', hA', Q'.fill P h.1, hQ'.imp (fun e => by subst e; rfl) h.flip, e⟩

include h in
/-- **A reduction after the move** comes from one before it, and the results differ by moving
ends. -/
theorem exists_reduction_back {B : State g N} (hB : Reduction (Q.fill P h.1) B) :
    ∃ (A : State g N) (P' : τ → Set (Point N)) (hA' : A.IsEndMove P'),
      Reduction Q A ∧ B = A.fill P' hA'.1 := by
  obtain ⟨R, hR, hB⟩ := hB
  rcases hR with rfl | hf
  · obtain ⟨A, P', hA', hA, e⟩ := h.exists_bigonFill_back hB
    exact ⟨A, P', hA', ⟨Q, Or.inl rfl, hA⟩, e⟩
  · obtain ⟨Q', hf', h', rfl⟩ := h.exists_flip_back hf
    obtain ⟨A, P', hA', hA, e⟩ := h'.exists_bigonFill_back hB
    exact ⟨A, P', hA', ⟨Q', Or.inr hf', hA⟩, e⟩

include h in
/-- **Both states descend by reductions** to states below them linked by a relation that holds
along moved ends, or both are final with one label. -/
theorem exists_descent_reduction [Finite τ] {C : Type*} {label : State g N → C}
    {Sim : State g N → State g N → Prop}
    (hSim : ∀ (A : State g N) (P' : τ → Set (Point N)) (hA : A.IsEndMove P'),
      Sim A (A.fill P' hA.1))
    (hrev : g.HasNoReversedEdge) (hs : Q.IsSpherical) (hlabel : label (Q.fill P h.1) = label Q) :
    ∃ A B, ReflTransGen Reduction Q A ∧ ReflTransGen Reduction (Q.fill P h.1) B ∧
      ((A.weight < Q.weight ∧ B.weight < Q.weight ∧
          Confluence.Linked IsSpherical weight Reduction Sim Q.weight A B) ∨
        (Confluence.IsFinal Reduction A ∧ Confluence.IsFinal Reduction B ∧
          label A = label B)) := by
  by_cases hf : Confluence.IsFinal Reduction Q
  · refine ⟨Q, _, ReflTransGen.refl, ReflTransGen.refl, Or.inr ⟨hf, fun B hB => ?_, hlabel.symm⟩⟩
    obtain ⟨A, P', hA', hA, -⟩ := h.exists_reduction_back hB
    exact hf A hA
  simp only [Confluence.IsFinal, not_forall, not_not] at hf
  obtain ⟨A, hA⟩ := hf
  obtain ⟨P', hA', hB⟩ := h.exists_reduction hA
  have hAs : A.IsSpherical := by
    obtain ⟨Q', hQ', hA⟩ := hA
    exact isSpherical_of_step hrev (hQ'.elim (fun e => e ▸ hs) Flip.right) hA.step
  refine ⟨A, _, ReflTransGen.single hA, ReflTransGen.single hB, Or.inl ⟨hA.weight_lt,
    hA'.weight_eq ▸ hA.weight_lt, ?_⟩⟩
  exact EqvGen.rel _ _ ⟨hAs, hA'.isSpherical_iff.2 hAs, hA.weight_lt,
    hA'.weight_eq ▸ hA.weight_lt, Or.inr (hSim A P' hA')⟩

end IsEndMove

end State

end NormalSurfaces
