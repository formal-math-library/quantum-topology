/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Shrink.ArcState
import Canon.Lemmas.NormalSurfaces.Shrink.Climb
import Canon.Lemmas.NormalSurfaces.Shrink.LinkLike
import Canon.Lemmas.NormalSurfaces.Shrink.PieceLevels

/-!
# The first move at an octagon

An octagon crosses two opposite edges of its tetrahedron twice each, and the middle segment of one
of them is uncoloured.  Its ends are joined in the tetrahedron, so it is a short gap.  When it is
filled, the state is open: the only segments of one edge still in one component would be the two
outer segments of the other doubled edge, and in every face a point is on the side of one end of
that edge or of the other.

## Main results

* `NormalSurfaces.IsOctagonAt.exists_firstMove`: the move, the open state and a central point.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {m : ℕ} {A : τ × Fin 4 → Fin 4 → ℕ}
  {σ : τ → Fin 4 → ZMod 2}

/-- Points among the arcs of one corner with one level have one label. -/
theorem sameLabel_of_isLow {f : τ × Fin 4} {z : Fin 4} {p q : Point (2 * m)} (hp : IsLow A f z p)
    (hq : IsLow A f z q) (h : faceLevel A f z p = faceLevel A f z q) : SameLabel A f p q := by
  intro b
  rcases eq_or_ne b z with rfl | hb
  · exact ⟨iff_of_true hp hq, fun _ => h⟩
  · exact ⟨iff_of_false (fun e => hb (e.corner_eq hp)) (fun e => hb (e.corner_eq hq)),
      fun e => absurd (e.corner_eq hp) hb⟩

/-- Points beyond all arcs have one label. -/
theorem sameLabel_of_forall_not_isLow {f : τ × Fin 4} {p q : Point (2 * m)}
    (hp : ∀ z, ¬ IsLow A f z p) (hq : ∀ z, ¬ IsLow A f z q) : SameLabel A f p q :=
  fun b => ⟨iff_of_false (hp b) (hq b), fun e => absurd e (hp b)⟩

/-- A point of an edge beyond the arcs at both ends is beyond all. -/
theorem forall_not_isLow_of_edge {f : τ × Fin 4} {e e' : Fin 4} {p : Point (2 * m)}
    (hp : p.OnEdge e e') (h : 0 < p.1 e → A f e ≤ faceLevel A f e p)
    (h' : 0 < p.1 e' → A f e' ≤ faceLevel A f e' p)
    (z : Fin 4) : ¬ IsLow A f z p := by
  intro hz
  rcases eq_or_ne z e with rfl | hze
  · exact (h hz.1).not_gt hz.2
  rcases eq_or_ne z e' with rfl | hze'
  · exact (h' hz.1).not_gt hz.2
  · exact hz.1.ne' (hp z hze hze')

/-- The other end of an edge is reached only in its last segment. -/
theorem pos_of_faceLevel_lt {f : τ × Fin 4} {u v : Fin 4} {p : Point (2 * m)} (huv : u ≠ v)
    (hp : p.OnEdge u v) (h : faceLevel A f u p < A f u + A f v) : 0 < p.1 u := by
  refine Nat.pos_of_ne_zero fun e => h.ne ?_
  rw [faceLevel_of_edge huv.symm hp, e, Nat.sub_zero, segment_last]

/-- An octagon in the tetrahedron `t₀` that crosses the edges `a b` and `c d` twice, triangles in
the numbers `T`, and squares of one type in every other tetrahedron. -/
structure IsOctagonAt (A : τ × Fin 4 → Fin 4 → ℕ) (σ : τ → Fin 4 → ZMod 2) (t₀ : τ)
    (a b c d : Fin 4) (T : Fin 4 → ℕ) : Prop where
  /-- The corners are different. -/
  nodup : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  /-- The arcs: the octagon has one in each face at each corner of the other pair. -/
  arcs : ∀ x y, x ≠ y → A (t₀, x) y = T y + if (x = a ∨ x = b ↔ y = a ∨ y = b) then 0 else 1
  /-- Elsewhere there are triangles and squares of one type. -/
  squares : ∀ t, t ≠ t₀ → ∃ (T : Fin 4 → ℕ) (k : Fin 10) (n : ℕ), 4 ≤ k.val ∧ k.val < 7 ∧
    ∀ x y, x ≠ y → A (t, x) y = T y + arcNumber k x y * n
  /-- The middle segment of the edge `a b` is uncoloured. -/
  colour : σ t₀ a + (T a : ZMod 2) = 1

namespace IsOctagonAt

variable {t₀ : τ} {a b c d : Fin 4} {T : Fin 4 → ℕ} (H : IsOctagonAt A σ t₀ a b c d T)

include H in
/-- The numbers of arcs in the four faces. -/
theorem arcs_eq :
    (A (t₀, a) b = T b ∧ A (t₀, a) c = T c + 1 ∧ A (t₀, a) d = T d + 1) ∧
    (A (t₀, b) a = T a ∧ A (t₀, b) c = T c + 1 ∧ A (t₀, b) d = T d + 1) ∧
    (A (t₀, c) a = T a + 1 ∧ A (t₀, c) b = T b + 1 ∧ A (t₀, c) d = T d) ∧
    (A (t₀, d) a = T a + 1 ∧ A (t₀, d) b = T b + 1 ∧ A (t₀, d) c = T c) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := H.nodup
  simp [H.arcs, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
    hcd.symm]

variable (hA : IsArcSystem g m A) (hσ : IsSideColouring g A σ)

include H hA hσ in
/-- The gap on the doubled edge with uncoloured middle segment. -/
theorem exists_gap :
    ∃ p r, p.OnEdge a b ∧ r.OnEdge a b ∧ faceLevel A (t₀, d) a p = T a ∧
      faceLevel A (t₀, d) a r = T a + 2 ∧ (coordinateState hA hσ).IsGap t₀ p r ∧
        ∀ x : Point (2 * m), x.OnEdge a b → faceLevel A (t₀, d) a x = T a + 1 →
          Point.StrictBetween p x r := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := H.nodup
  obtain ⟨-, -, -, Ada, Adb, Adc⟩ := H.arcs_eq
  set Z := coordinateState hA hσ with hZ
  -- the gap
  have hcnt := switchCount_coordinateState hA hσ (t := t₀) (a := d) hab had.symm hbd.symm
  rw [Ada, Adb] at hcnt
  have hseg : ∀ j, j ≤ 2 * m + 1 →
      Z.switchesBefore t₀ a b j = segment m (T a + 1 + (T b + 1)) j := fun j hj => by
    have h := switchesBefore_coordinateState hA hσ (t := t₀) (a := d) hab had.symm hbd.symm j hj
    rwa [Ada, Adb] at h
  obtain ⟨j₁, hj₁, hc₁⟩ := Z.exists_isSwitch t₀ a b (i := T a) (by rw [hcnt]; omega)
  obtain ⟨j₂, hj₂, hc₂⟩ := Z.exists_isSwitch t₀ a b (i := T a + 1) (by rw [hcnt]; omega)
  have hle₁ := hj₁.le
  have hle₂ := hj₂.le
  have e₁ := (isSwitch_coordinateState_iff hA hσ hab had.symm hbd.symm hle₁).1 hj₁
  have e₂ := (isSwitch_coordinateState_iff hA hσ hab had.symm hbd.symm hle₂).1 hj₂
  rw [Ada, Adb] at e₁ e₂
  rw [hseg _ (by omega)] at hc₁ hc₂
  rw [hc₁] at e₁
  rw [hc₂] at e₂
  obtain ⟨p, hp, hpb⟩ := Point.exists_onEdge (N := 2 * m) hab (show j₁ ≤ 2 * m + 1 by omega)
  obtain ⟨r, hr, hrb⟩ := Point.exists_onEdge (N := 2 * m) hab (show j₂ + 1 ≤ 2 * m + 1 by omega)
  have lev : ∀ {x : Point (2 * m)}, x.OnEdge a b →
      faceLevel A (t₀, d) a x = segment m (T a + 1 + (T b + 1)) (x.1 b) := fun {x} hx => by
    rw [faceLevel_onEdge hab hx, Ada, Adb]
  have hpl : faceLevel A (t₀, d) a p = T a := by rw [lev hp, hpb, hc₁]
  have hrl : faceLevel A (t₀, d) a r = T a + 2 := by rw [lev hr, hrb, e₂]
  have mid : ∀ {x : Point (2 * m)}, x.OnEdge a b → faceLevel A (t₀, d) a x = T a + 1 →
      Point.StrictBetween p x r := fun {x} hx hxl => by
    rw [lev hx] at hxl
    refine ⟨a, b, hab, fun z hz hz' => ⟨hp z hz hz', hx z hz hz', hr z hz hz'⟩, ?_, ?_⟩
    · by_contra h
      have := segment_mono (m := m) (w := T a + 1 + (T b + 1)) (show x.1 b ≤ j₁ by omega)
      omega
    · by_contra h
      have := segment_mono (m := m) (w := T a + 1 + (T b + 1)) (show j₂ + 1 ≤ x.1 b by omega)
      omega
  have col : ∀ {x : Point (2 * m)} {f e e' : Fin 4}, e ≠ e' → f ≠ e → f ≠ e' → x.OnEdge e e' →
      (x ∈ Z.pts t₀ ↔ σ t₀ e + faceLevel A (t₀, f) e x = 1) := fun {x f e e'} he hf hf' hx => by
    rw [hZ, mem_coordinateState_pts, hasColour_iff_of_edge hA hσ he.symm hf hf' hx,
      ← faceLevel_of_edge he.symm hx]
  have hpY : p ∈ Z.pts t₀ := (col hab had.symm hbd.symm hp).2 (by rw [hpl]; exact H.colour)
  have hrY : r ∈ Z.pts t₀ := (col hab had.symm hbd.symm hr).2 (by
    rw [hrl, Nat.cast_add, ← add_assoc, H.colour]
    decide)
  have hgapX : ∀ q, Point.StrictBetween p q r → q ∉ Z.pts t₀ := by
    rintro q ⟨u, v, huv, h0, h₁, h₂⟩
    obtain ⟨rfl, rfl⟩ : u = a ∧ v = b := by
      have hu : ∀ z, z ≠ u → z ≠ v → p.1 z = 0 ∧ r.1 z = 0 := fun z h h' =>
        ⟨(h0 z h h').1, (h0 z h h').2.2⟩
      have hr' := hr.add_eq hab
      have hp' := hp.add_eq hab
      have hvb : v = a ∨ v = b := by
        by_contra h
        rw [not_or] at h
        have := hr v h.1 h.2
        omega
      rcases hvb with rfl | rfl
      · -- the other direction is impossible
        have h₃ : segment m (T v + 1 + (T b + 1)) (p.1 b) ≥
            segment m (T v + 1 + (T b + 1)) (r.1 b) := segment_mono (by omega)
        rw [hpb, hrb, hc₁, e₂] at h₃
        omega
      · refine ⟨?_, rfl⟩
        by_contra h
        have h' := hu a (Ne.symm h) hab
        omega
    have hq : q.OnEdge u v := fun z hz hz' => (h0 z hz hz').2.1
    have hql : faceLevel A (t₀, d) u q = T u + 1 := by
      have h₃ := segment_mono (m := m) (w := T u + 1 + (T v + 1)) (show j₁ + 1 ≤ q.1 v by omega)
      have h₄ := segment_mono (m := m) (w := T u + 1 + (T v + 1)) (show q.1 v ≤ j₂ by omega)
      rw [lev hq]
      omega
    rw [col hab had.symm hbd.symm hq, hql, Nat.cast_add, ← add_assoc, H.colour]
    decide
  have hgap : Z.IsGap t₀ p r := by
    refine ⟨hpY, hrY, ?_, hgapX⟩
    obtain ⟨x, hx, hxb⟩ := Point.exists_onEdge (N := 2 * m) hab (show j₁ + 1 ≤ 2 * m + 1 by omega)
    exact ⟨x, mid hx (by rw [lev hx, hxb, e₁])⟩
  exact ⟨p, r, hp, hr, hpl, hrl, hgap, fun _ => mid⟩

include H hA hσ in
/-- **The ends of the gap are joined, through a central point.** -/
theorem exists_central {p r : Point (2 * m)} (hp : p.OnEdge a b) (hr : r.OnEdge a b)
    (hpl : faceLevel A (t₀, d) a p = T a) (hrl : faceLevel A (t₀, d) a r = T a + 2)
    (hpY : p ∈ (coordinateState hA hσ).pts t₀) :
    (coordinateState hA hσ).Conn t₀ p r ∧ ∃ w, (coordinateState hA hσ).IsCentral t₀ w := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := H.nodup
  obtain ⟨⟨Aab, Aac, Aad⟩, ⟨Aba, Abc, Abd⟩, -, Ada, Adb, Adc⟩ := H.arcs_eq
  set Z := coordinateState hA hσ with hZ
  -- points at given levels
  have place : ∀ f e e' l, e ≠ e' → f ≠ e → f ≠ e' → l ≤ A (t₀, f) e + A (t₀, f) e' →
      ∃ x : Point (2 * m), x.OnEdge e e' ∧ faceLevel A (t₀, f) e x = l := by
    intro f e e' l he hf hf' hl
    obtain ⟨i, hi, hi'⟩ := exists_segment_eq (hA.le_steps t₀ f e e' he hf hf') hl
    obtain ⟨x, hx, hxi⟩ := Point.exists_onEdge (N := 2 * m) he hi
    exact ⟨x, hx, by rw [faceLevel_onEdge he hx, hxi, hi']⟩
  obtain ⟨u, hu, hul⟩ := place d a c (T a) hac had.symm hcd.symm (by omega)
  obtain ⟨w, hw, hwl⟩ := place a c d (T c + 1) hcd hac had (by omega)
  obtain ⟨v, hv, hvl⟩ := place d b c (T b) hbc hbd.symm hcd.symm (by omega)
  have rel : ∀ {f : Fin 4} {x y : Point (2 * m)}, x.OnFace f → y.OnFace f →
      SameLabel A (t₀, f) x y → x ∈ Z.pts t₀ → Z.rel (t₀, f) x y ∧ y ∈ Z.pts t₀ :=
    fun {f x y} hx hy h hY => ⟨⟨hx, hy, hY, h⟩, (h.hasColour_iff hA hσ hx hy).1 hY⟩
  have su := faceLevel_add_faceLevel (A := A) (f := (t₀, d)) hac.symm hu
  have sv := faceLevel_add_faceLevel (A := A) (f := (t₀, d)) hbc.symm hv
  have sw := faceLevel_add_faceLevel (A := A) (f := (t₀, a)) hcd.symm hw
  have sr := faceLevel_add_faceLevel (A := A) (f := (t₀, d)) hab.symm hr
  rw [Ada, Adc] at su
  rw [Adb, Adc] at sv
  rw [Aac, Aad] at sw
  rw [Ada, Adb] at sr
  have low : ∀ {f e e' : Fin 4} {x : Point (2 * m)}, e ≠ e' → x.OnEdge e e' →
      faceLevel A (t₀, f) e x < A (t₀, f) e → IsLow A (t₀, f) e x :=
    fun he hx h => ⟨pos_of_faceLevel_lt he hx (h.trans_le (Nat.le_add_right _ _)), h⟩
  have hub : u.OnFace b := hu.onFace hab.symm hbc
  have hvpos : 0 < v.1 b := pos_of_faceLevel_lt hbc hv (A := A) (f := (t₀, d)) (by omega)
  have hupos : 0 < u.1 a := pos_of_faceLevel_lt hac hu (A := A) (f := (t₀, d)) (by omega)
  have hwc : 0 < w.1 c := pos_of_faceLevel_lt hcd hw (A := A) (f := (t₀, a)) (by omega)
  have hwd : 0 < w.1 d := pos_of_faceLevel_lt hcd.symm hw.symm (A := A) (f := (t₀, a)) (by omega)
  -- the four regions
  obtain ⟨h₁, huY⟩ := rel (f := d) (hp.onFace had.symm hbd.symm) (hu.onFace had.symm hcd.symm)
    (sameLabel_of_isLow (low hab hp (by omega)) (low hac hu (by omega)) (by omega)) hpY
  obtain ⟨h₂, hwY⟩ := rel (f := b) hub (hw.onFace hbc hbd) (by
    refine sameLabel_of_forall_not_isLow (forall_not_isLow_of_edge hu ?_ ?_)
      (forall_not_isLow_of_edge hw ?_ ?_)
    · intro h; rw [hA.faceLevel_eq hub (hu.onFace had.symm hcd.symm) h]; omega
    · intro h; rw [hA.faceLevel_eq hub (hu.onFace had.symm hcd.symm) h]; omega
    · intro h; rw [hA.faceLevel_eq (hw.onFace hbc hbd) (hw.onFace hac had) h]; omega
    · intro h; rw [hA.faceLevel_eq (hw.onFace hbc hbd) (hw.onFace hac had) h]; omega) huY
  obtain ⟨h₃, hvY⟩ := rel (f := a) (hw.onFace hac had) (hv.onFace hab hac) (by
    refine sameLabel_of_forall_not_isLow (forall_not_isLow_of_edge hw ?_ ?_)
      (forall_not_isLow_of_edge hv ?_ ?_)
    · intro; omega
    · intro; omega
    · intro h; rw [hA.faceLevel_eq (hv.onFace hab hac) (hv.onFace hbd.symm hcd.symm) h]; omega
    · intro h; rw [hA.faceLevel_eq (hv.onFace hab hac) (hv.onFace hbd.symm hcd.symm) h]; omega) hwY
  obtain ⟨h₄, -⟩ := rel (f := d) (hv.onFace hbd.symm hcd.symm) (hr.onFace had.symm hbd.symm)
    (sameLabel_of_isLow (low hbc hv (by omega)) (low hab.symm hr.symm (by omega)) (by omega)) hvY
  have hwp : Z.Conn t₀ w p := ((Z.conn_of_rel h₁).trans (Z.conn_of_rel h₂)).symm
  refine ⟨((Z.conn_of_rel h₁).trans (Z.conn_of_rel h₂)).trans
    ((Z.conn_of_rel h₃).trans (Z.conn_of_rel h₄)), w, hwY, fun z => ?_⟩
  by_cases hz : z = c ∨ z = d
  · exact ⟨p, hwp, hp z
      (fun e => by subst e; exact hz.elim hac had) fun e => by subst e; exact hz.elim hbc hbd⟩
  · rw [not_or] at hz
    exact ⟨w, Z.conn_refl hwY, hw z hz.1 hz.2⟩

variable {R : State g (2 * m)}

include hA hσ in
/-- The regions of the other side of a larger state keep the labels. -/
theorem sameLabel_of_dual_rel (hle : coordinateState hA hσ ≤ R) {s : τ} {h : Fin 4}
    {q q' : Point (2 * m)} (hqq' : R.dual.rel (s, h) q q') : SameLabel A (s, h) q q' := by
  have h' := (State.dual_anti hle).2 (s, h) q q' hqq'
  rw [dual_coordinateState] at h'
  exact h'.2.2.2

include H hA hσ in
/-- Off a state that holds the middle segment of `a b`, a region keeps its side of the ends of
`c d`. -/
theorem isWithin_iff_of_dual_rel (hle : coordinateState hA hσ ≤ R)
    (hmid : ∀ x : Point (2 * m), x.OnEdge a b → faceLevel A (t₀, d) a x = T a + 1 → x ∈ R.pts t₀)
    {h : Fin 4} {q q' : Point (2 * m)} (hqq' : R.dual.rel (t₀, h) q q') :
    IsWithin A t₀ c (T c) q ↔ IsWithin A t₀ c (T c) q' := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := H.nodup
  obtain ⟨⟨-, Aac, -⟩, ⟨-, Abc, -⟩, -, Ada, Adb, Adc⟩ := H.arcs_eq
  obtain ⟨hq, hq', hqR, hq'R⟩ := R.dual.rel_mem' hqq'
  dsimp only at hq hq' hqR hq'R
  have hlab := sameLabel_of_dual_rel hA hσ hle hqq'
  have hfour : h = a ∨ h = b ∨ h = c ∨ h = d :=
    (by decide : ∀ a b c d h : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      h = a ∨ h = b ∨ h = c ∨ h = d) a b c d h hab hac had hbc hbd hcd
  rcases hfour with rfl | rfl | rfl | rfl
  · exact hlab.isWithin_iff hA hq hq' (show _ < A (t₀, _) c by omega)
  · exact hlab.isWithin_iff hA hq hq' (show _ < A (t₀, _) c by omega)
  · exact iff_of_false (not_isWithin_of_eq_zero hq) (not_isWithin_of_eq_zero hq')
  -- in the face off `d`
  have away : ∀ {e o : Fin 4} {q : Point (2 * m)}, e ≠ c → e ≠ h → o ≠ e → o ≠ c → o ≠ h →
      A (t₀, h) e = T e + 1 → q.OnFace h → IsLow A (t₀, h) e q → ¬ IsWithin A t₀ c (T c) q := by
    intro e o q hec heh hoe hoc hoh hAe hq hlow
    rw [isWithin_iff hA hq]
    rintro ⟨hqc, hle⟩
    rcases q.eq_corner_or_exists_other hqc with ⟨-, h0⟩ | ⟨e', he', -, -, hqe⟩
    · exact hlow.1.ne' (h0 e hec)
    obtain rfl : e = e' := by_contra fun h' => hlow.1.ne' (hqe e hec h')
    have := faceLevel_add_faceLevel (A := A) (f := (t₀, h)) he' hqe
    have := hlow.2
    omega
  have centre : ∀ {q : Point (2 * m)}, q.OnFace h → q ∉ R.pts t₀ → (∀ z, ¬ IsLow A (t₀, h) z q) →
      IsWithin A t₀ c (T c) q := by
    intro q hq hqR hno
    rw [isWithin_iff hA hq]
    rcases Nat.eq_zero_or_pos (q.1 c) with hqc | hqc
    · exfalso
      have hqe : q.OnEdge a b := fun z hza hzb => by
        rcases ((by decide : ∀ a b c h z : Fin 4, a ≠ b → a ≠ c → a ≠ h → b ≠ c → b ≠ h → c ≠ h →
          z ≠ a → z ≠ b → z = c ∨ z = h) a b c h z hab hac had hbc hbd hcd hza hzb) with rfl | rfl
        exacts [hqc, hq]
      rcases Nat.eq_zero_or_pos (q.1 a) with hqa | hqa
      · have hb : q.1 b = 2 * m + 1 := by
          have := hqe.add_eq hab
          omega
        exact hno b ⟨by omega, by rw [faceLevel_of_eq hb, Adb]; omega⟩
      · have hl := faceLevel_eq_of_forall_not_isLow hqa hno
        rw [Ada] at hl
        exact hqR (hmid q hqe hl)
    · rw [faceLevel_eq_of_forall_not_isLow hqc hno, Adc]
      exact ⟨hqc, le_rfl⟩
  by_cases hex : ∃ z, IsLow A (t₀, h) z q
  · obtain ⟨z, hz⟩ := hex
    have hz' := (hlab z).1.1 hz
    have hzh : z ≠ h := fun e => hz.1.ne' (e ▸ hq)
    rcases ((by decide : ∀ a b c h z : Fin 4, a ≠ b → a ≠ c → a ≠ h → b ≠ c → b ≠ h → c ≠ h →
      z ≠ h → z = a ∨ z = b ∨ z = c) a b c h z hab hac had hbc hbd hcd hzh) with rfl | rfl | rfl
    · exact iff_of_false (away hac had hab.symm hbc hbd Ada hq hz)
        (away hac had hab.symm hbc hbd Ada hq' hz')
    · exact iff_of_false (away hbc hbd hab hac had Adb hq hz)
        (away hbc hbd hab hac had Adb hq' hz')
    · have h₁ := hz.2
      have h₂ := hz'.2
      rw [Adc] at h₁ h₂
      exact iff_of_true ((isWithin_iff hA hq).2 ⟨hz.1, h₁.le⟩)
        ((isWithin_iff hA hq').2 ⟨hz'.1, h₂.le⟩)
  · rw [not_exists] at hex
    exact iff_of_true (centre hq hqR hex)
      (centre hq' hq'R fun z hz => hex z ((hlab z).1.2 hz))

include H hA hσ in
/-- **Off a state that holds the middle segment of `a b` every component meets an edge in one
segment.** -/
theorem faceLevel_eq_of_conn_dual (hle : coordinateState hA hσ ≤ R)
    (hmid : ∀ x : Point (2 * m), x.OnEdge a b → faceLevel A (t₀, d) a x = T a + 1 → x ∈ R.pts t₀)
    {s : τ} {f e e' : Fin 4} {x y : Point (2 * m)} (hee' : e ≠ e') (hfe : f ≠ e) (hfe' : f ≠ e')
    (hxe : x.OnEdge e e') (hye : y.OnEdge e e') (hxy : R.dual.Conn s x y) :
    faceLevel A (s, f) e x = faceLevel A (s, f) e y := by
  by_contra heq
  rcases ne_or_eq s t₀ with hs | hs
  · obtain ⟨T', k, n, hk, hk7, hloc⟩ := H.squares s hs
    exact heq (faceLevel_eq_of_conn_of_square hA hloc (Q := R.dual)
      (fun _ _ _ => sameLabel_of_dual_rel hA hσ hle) hk hk7 hee' hfe hfe' hxe hye hxy)
  subst hs
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := H.nodup
  obtain ⟨⟨-, Aac, Aad⟩, -, ⟨Aca, Acb, -⟩, -⟩ := H.arcs_eq
  -- the octagon as one piece of some type
  obtain ⟨k, hk⟩ : ∃ k : Fin 10, ∀ x y, x ≠ y →
      arcNumber k x y = if (x = a ∨ x = b ↔ y = a ∨ y = b) then 0 else 1 := by
    obtain ⟨k, hk⟩ := (by decide +kernel : ∀ a b : Fin 4, a ≠ b → ∃ k : Fin 10, ∀ x y : Fin 4,
      x ≠ y → arcNumber k x y = if (x = a ∨ x = b ↔ y = a ∨ y = b) then 0 else 1) a b hab
    exact ⟨k, hk⟩
  have hloc : ∀ x y, x ≠ y → A (s, x) y = T y + arcNumber k x y * 1 := fun x y h => by
    rw [H.arcs x y h, hk x y h, Nat.mul_one]
  -- the two outer segments of `c d`
  have outer : ∀ {x y : Point (2 * m)}, x.OnEdge c d → y.OnEdge c d → R.dual.Conn s x y →
      faceLevel A (s, a) c x = T c → faceLevel A (s, a) c y = T c + 2 → False := by
    intro x y hx hy hxy hxl hyl
    have h' := (hxy.iff_of_forall_rel fun _ _ _ =>
      H.isWithin_iff_of_dual_rel hA hσ hle hmid).1 ((isWithin_iff hA (hx.onFace hac had)).2
      ⟨pos_of_faceLevel_lt hcd hx (A := A) (f := (s, a)) (by omega), hxl.le⟩)
    rw [isWithin_iff hA (hy.onFace hac had)] at h'
    omega
  have col : ∀ {q : Point (2 * m)}, q.OnEdge e e' → q ∉ R.pts s →
      σ s e + faceLevel A (s, f) e q ≠ 1 := fun {q} hq hqR h => hqR (hle.1 s (by
    rw [mem_coordinateState_pts, hasColour_iff_of_edge hA hσ hee'.symm hfe hfe' hq,
      ← faceLevel_of_edge hee'.symm hq]
    exact h))
  have hxX := col hxe hxy.1
  have hyX := col hye hxy.2.1
  have main : ∀ {x y : Point (2 * m)}, x.OnEdge e e' → y.OnEdge e e' → R.dual.Conn s x y →
      σ s e + faceLevel A (s, f) e x ≠ 1 → σ s e + faceLevel A (s, f) e y ≠ 1 →
      ¬ faceLevel A (s, f) e x < faceLevel A (s, f) e y := by
    intro x y hxe hye hxy hxX hyX hlt
    obtain ⟨h₁, h₂⟩ := faceLevel_bounds_of_conn hA hloc (Q := R.dual)
      (fun _ _ _ => sameLabel_of_dual_rel hA hσ hle) hee' hfe hfe' hxe
      hye hxy hlt
    have hpar : ¬ faceLevel A (s, f) e y = faceLevel A (s, f) e x + 1 := fun h' => by
      rw [h', Nat.cast_add, Nat.cast_one, ← add_assoc] at hyX
      revert hxX hyX
      generalize σ s e + (faceLevel A (s, f) e x : ZMod 2) = u
      revert u
      decide
    rw [hk f e hfe, hk f e' hfe'] at h₂
    have hab' : (e = a ∧ e' = b ∨ e = b ∧ e' = a) ∨ (e = c ∧ e' = d ∨ e = d ∧ e' = c) := by
      by_contra hne
      rw [not_or, not_or, not_or] at hne
      refine hpar ?_
      have : (if (f = a ∨ f = b ↔ e = a ∨ e = b) then 0 else 1) +
          (if (f = a ∨ f = b ↔ e' = a ∨ e' = b) then 0 else 1) ≤ 1 := by
        have key : ∀ a b c d e e' : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → e ≠ e' →
            ¬(e = a ∧ e' = b) → ¬(e = b ∧ e' = a) → ¬(e = c ∧ e' = d) → ¬(e = d ∧ e' = c) →
            ¬((e = a ∨ e = b) ↔ (e' = a ∨ e' = b)) := by decide +kernel
        have := key a b c d e e' hab hac had hbc hbd hcd hee' hne.1.1 hne.1.2 hne.2.1 hne.2.2
        split_ifs <;> omega
      omega
    have htwo : faceLevel A (s, f) e x = T e ∧ faceLevel A (s, f) e y = T e + 2 := by
      have : (if (f = a ∨ f = b ↔ e = a ∨ e = b) then 0 else 1) +
          (if (f = a ∨ f = b ↔ e' = a ∨ e' = b) then 0 else 1) ≤ 2 := by split_ifs <;> omega
      omega
    rw [htwo.1] at hxX
    rcases hab' with (⟨he, -⟩ | ⟨he, -⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hxX (he ▸ H.colour)
    · refine hxX ?_
      rw [he]
      have hpar' := hσ.parity s c a b hab hac.symm hbc.symm
      rw [Aca, Acb] at hpar'
      push_cast at hpar'
      have hcol := H.colour
      revert hpar' hcol
      generalize σ s a = A₁
      generalize σ s b = B₁
      generalize (T a : ZMod 2) = A₂
      generalize (T b : ZMod 2) = B₂
      revert A₁ B₁ A₂ B₂
      decide
    · refine outer hxe hye hxy ?_ ?_
      · rw [hA.faceLevel_eq (hxe.onFace hac had) (hxe.onFace hfe hfe')
          (pos_of_faceLevel_lt hee' hxe (A := A) (f := (s, f)) (by
            rw [hloc f e hfe, hloc f e' hfe', hk f e hfe, hk f e' hfe']; omega))]
        exact htwo.1
      · rw [faceLevel_onEdge hee' hye, hA.balanced s a f e e' hee' hac had hfe hfe',
          ← faceLevel_onEdge hee' hye]
        exact htwo.2
    · have sx := faceLevel_add_faceLevel (A := A) (f := (s, a)) hee'.symm hxe
      have sy := faceLevel_add_faceLevel (A := A) (f := (s, a)) hee'.symm hye
      have hx' : faceLevel A (s, a) e x = T e := by
        rw [faceLevel_onEdge hee' hxe, hA.balanced s a f e e' hee' had hac hfe hfe',
          ← faceLevel_onEdge hee' hxe]
        exact htwo.1
      have hy' : faceLevel A (s, a) e y = T e + 2 := by
        rw [faceLevel_onEdge hee' hye, hA.balanced s a f e e' hee' had hac hfe hfe',
          ← faceLevel_onEdge hee' hye]
        exact htwo.2
      rw [Aac, Aad] at sx sy
      exact outer hye.symm hxe.symm hxy.symm (by omega) (by omega)
  rcases lt_or_gt_of_ne heq with hlt | hlt
  exacts [main hxe hye hxy hxX hyX hlt, main hye hxe hxy.symm hyX hxX hlt]

include H hA hσ in
/-- **The first move.**  The gap on the doubled edge is short, filling it gives an open state, and
the other doubled edge has a central point. -/
theorem exists_firstMove :
    ∃ p r, (coordinateState hA hσ).IsShort t₀ p r ∧
      ((coordinateState hA hσ).fillGap t₀ p r).IsOpen ∧
        ∃ w, (coordinateState hA hσ).IsCentral t₀ w := by
  obtain ⟨p, r, hp, hr, hpl, hrl, hgap, mid⟩ := H.exists_gap hA hσ
  obtain ⟨hconn, w, hw⟩ := H.exists_central hA hσ hp hr hpl hrl hgap.left_mem
  refine ⟨p, r, ⟨hgap, hconn⟩, ?_, w, hw⟩
  set Z := coordinateState hA hσ with hZ
  set R := Z.fillGap t₀ p r
  have hmem : ∀ s x, x ∈ R.pts s ↔ x ∈ Z.pts s ∨ x ∈ gapPoints g t₀ p r s :=
    fun s x => Z.mem_fill_pts _
  intro s x z y hxy hbet
  show z ∉ R.pts s
  obtain ⟨e, e', hee', h0, hle, hle'⟩ := hbet
  have hxe : x.OnEdge e e' := fun q h h' => (h0 q h h').1
  have hze : z.OnEdge e e' := fun q h h' => (h0 q h h').2.1
  have hye : y.OnEdge e e' := fun q h h' => (h0 q h h').2.2
  obtain ⟨f, hfe, hfe'⟩ := (by decide : ∀ e e' : Fin 4, ∃ f, f ≠ e ∧ f ≠ e') e e'
  have heq := H.faceLevel_eq_of_conn_dual hA hσ (R := R) (Z.le_fill _)
    (fun q hq hql => (hmem t₀ q).2 (Or.inr
      (Set.mem_iUnion₂.2 ⟨q, mid q hq hql, mem_pointClass_self (t₀, q)⟩)))
    hee' hfe hfe' hxe hye hxy
  -- one segment, and a gap holds a whole segment or none of it
  have hsz : faceLevel A (s, f) e z = faceLevel A (s, f) e x := by
    rw [faceLevel_onEdge hee' hxe, faceLevel_onEdge hee' hye] at heq
    rw [faceLevel_onEdge hee' hxe, faceLevel_onEdge hee' hze]
    have := segment_mono (m := m) (w := A (s, f) e + A (s, f) e') hle
    have := segment_mono (m := m) (w := A (s, f) e + A (s, f) e') hle'
    omega
  intro hzR
  have hcount : ∀ {q : Point (2 * m)}, q.OnEdge e e' →
      Z.switchesBefore s e e' (q.1 e') = faceLevel A (s, f) e q := fun {q} hq => by
    rw [hZ, switchesBefore_coordinateState hA hσ hee' hfe hfe' _ (q.le_succ e'),
      faceLevel_onEdge hee' hq]
  have hc : Z.switchesBefore s e e' (z.1 e') = Z.switchesBefore s e e' (x.1 e') := by
    rw [hcount hze, hcount hxe, hsz]
  rcases (hmem s z).1 hzR with hzY | hzG
  · exact hxy.1 ((hmem s x).2 (Or.inl (State.iff_of_switchesBefore_eq hee'
      (S := fun q => q ∈ Z.pts s) (fun _ _ _ _ _ h hq => h.1 hq) hze hxe hc hzY)))
  · exact hxy.1 ((hmem s x).2 (Or.inr (State.iff_of_switchesBefore_eq hee'
      (S := fun q => q ∈ gapPoints g t₀ p r s)
      (fun q q' _ _ hadj h hq => ((hmem s q').1 (hgap.mem_fillGap_of_adj hq hadj)).resolve_left
        fun e => hgap.notMem_gapPoints hq (h.2 e)) hze hxe hc hzG)))

end IsOctagonAt

end NormalSurfaces
