/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.State
import Canon.Lemmas.NormalSurfaces.Shrink.Segments

/-!
# The state of nested normal arcs

Nested normal arcs with colours of the corners give a state: a point has the colour of its
segment, and two points of a face lie in one region when at every corner both lie in one segment
among the arcs there, or both beyond them.  The other side is the state of the other colours.

## Main definitions

* `NormalSurfaces.IsLow`, `NormalSurfaces.SameLabel`: the regions of a face.
* `NormalSurfaces.coordinateState`: the state.

## Main results

* `NormalSurfaces.dual_coordinateState`: the other side.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {m : ℕ} {A : τ × Fin 4 → Fin 4 → ℕ}
  {σ : τ → Fin 4 → ZMod 2}

/-- The point lies among the arcs at the corner `b` of the face. -/
def IsLow (A : τ × Fin 4 → Fin 4 → ℕ) (f : τ × Fin 4) (b : Fin 4) (p : Point (2 * m)) : Prop :=
  0 < p.1 b ∧ faceLevel A f b p < A f b

/-- Two points of a face lie between the same arcs. -/
def SameLabel (A : τ × Fin 4 → Fin 4 → ℕ) (f : τ × Fin 4) (p q : Point (2 * m)) : Prop :=
  ∀ b, (IsLow A f b p ↔ IsLow A f b q) ∧
    (IsLow A f b p → faceLevel A f b p = faceLevel A f b q)

/-- The colour of the segment of a point is one. -/
def HasColour (A : τ × Fin 4 → Fin 4 → ℕ) (σ : τ → Fin 4 → ZMod 2) (t : τ)
    (p : Point (2 * m)) : Prop :=
  ∃ a b, p.OnFace a ∧ 0 < p.1 b ∧ σ t b + faceLevel A (t, a) b p = 1

/-- Lying between the same arcs is symmetric. -/
theorem SameLabel.symm {f : τ × Fin 4} {p q : Point (2 * m)} (h : SameLabel A f p q) :
    SameLabel A f q p :=
  fun b => ⟨(h b).1.symm, fun hq => ((h b).2 ((h b).1.2 hq)).symm⟩

/-- Lying between the same arcs is transitive. -/
theorem SameLabel.trans {f : τ × Fin 4} {p q r : Point (2 * m)} (h : SameLabel A f p q)
    (h' : SameLabel A f q r) : SameLabel A f p r :=
  fun b => ⟨(h b).1.trans (h' b).1,
    fun hp => ((h b).2 hp).trans ((h' b).2 ((h b).1.1 hp))⟩

/-- A point is off some corner, and on some other. -/
theorem Point.exists_pos_and_onFace (p : Point (2 * m)) :
    ∃ a b, p.OnFace a ∧ 0 < p.1 b := by
  obtain ⟨x, y, h⟩ := p.2.2
  obtain ⟨a, hax, hay⟩ := (by decide : ∀ x y : Fin 4, ∃ a, a ≠ x ∧ a ≠ y) x y
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (p.2.1.trans_ne (Nat.succ_ne_zero _))
  exact ⟨a, b, h a hax hay, Nat.pos_of_ne_zero hb⟩

/-- A point of a face is not at the corner opposite to it. -/
theorem Point.OnFace.ne_of_pos {N : ℕ} {a b : Fin 4} {p : Point N} (ha : p.OnFace a)
    (hb : 0 < p.1 b) : a ≠ b :=
  fun e => hb.ne' (e ▸ ha)

variable (hA : IsArcSystem g m A) (hσ : IsSideColouring g A σ)

include hA hσ in
/-- The colour of a point can be read from any corner and any face at it. -/
theorem hasColour_iff {t : τ} {a b : Fin 4} {p : Point (2 * m)} (ha : p.OnFace a)
    (hb : 0 < p.1 b) :
    HasColour A σ t p ↔ σ t b + faceLevel A (t, a) b p = 1 := by
  refine ⟨?_, fun h => ⟨a, b, ha, hb, h⟩⟩
  rintro ⟨a', b', ha', hb', h⟩
  rw [hA.faceLevel_eq ha' ha hb'] at h
  rcases eq_or_ne b b' with rfl | hne
  · exact h
  rcases p.eq_corner_or_exists_other hb with ⟨-, h0⟩ | ⟨d, hdb, -, -, hp⟩
  · exact absurd (h0 b' hne.symm) hb'.ne'
  obtain rfl : b' = d := by_contra fun hd => hb'.ne' (hp b' hne.symm hd)
  have hsum := congrArg (Nat.cast : ℕ → ZMod 2) (faceLevel_add_faceLevel (A := A) (f := (t, a))
    (b := b) hdb hp)
  push_cast at hsum
  exact (colour_eq_one_iff hsum (hσ.parity t a b b' hne (ha.ne_of_pos hb) (ha.ne_of_pos hb'))).2 h

include hA hσ in
/-- The colour at a point of an edge, read from one of its ends. -/
theorem hasColour_iff_of_edge {t : τ} {a b d : Fin 4} {p : Point (2 * m)} (hdb : d ≠ b)
    (hab : a ≠ b) (had : a ≠ d) (hp : ∀ c, c ≠ b → c ≠ d → p.1 c = 0) :
    HasColour A σ t p ↔
      σ t b + segment m (A (t, a) b + A (t, a) d) (2 * m + 1 - p.1 b) = 1 := by
  rw [← faceLevel_of_edge hdb hp]
  rcases Nat.eq_zero_or_pos (p.1 b) with hb | hb
  · have hd : p.1 d = 2 * m + 1 := by
      have h := p.2.1
      rw [Finset.sum_eq_add b d hdb.symm (fun c _ hc => hp c hc.1 hc.2) (by simp) (by simp)] at h
      omega
    rw [hasColour_iff hA hσ (hp a hab had) (by omega : 0 < p.1 d), faceLevel_of_eq hd,
      faceLevel_of_edge hdb hp, hb, Nat.sub_zero, segment_last, Nat.cast_zero, add_zero,
      Nat.cast_add]
    have hpar := hσ.parity t a b d hdb.symm hab had
    have h := (colour_eq_one_iff (add_zero _) hpar).symm
    rwa [add_zero] at h
  · exact hasColour_iff hA hσ (hp a hab had) hb

/-- Membership among the arcs at an end of an edge, read on the edge. -/
theorem isLow_iff_of_edge {f : τ × Fin 4} {b d : Fin 4} {p : Point (2 * m)} (hdb : d ≠ b)
    (hp : ∀ c, c ≠ b → c ≠ d → p.1 c = 0) :
    IsLow A f b p ↔ segment m (A f b + A f d) (2 * m + 1 - p.1 b) < A f b := by
  rw [IsLow, faceLevel_of_edge hdb hp]
  refine ⟨fun h => h.2, fun h => ⟨Nat.pos_of_ne_zero fun h0 => ?_, h⟩⟩
  rw [h0, Nat.sub_zero, segment_last] at h
  omega

/-- A point lies among the arcs of one corner only. -/
theorem IsLow.corner_eq {f : τ × Fin 4} {b d : Fin 4} {p : Point (2 * m)} (hb : IsLow A f b p)
    (hd : IsLow A f d p) : b = d := by
  by_contra hne
  rcases p.eq_corner_or_exists_other hb.1 with ⟨-, h⟩ | ⟨e, heb, -, -, hp⟩
  · exact hd.1.ne' (h d (Ne.symm hne))
  · obtain rfl : d = e := by_contra fun h => hd.1.ne' (hp d (Ne.symm hne) h)
    have := faceLevel_add_faceLevel (A := A) (f := f) heb hp
    have := hb.2
    have := hd.2
    omega

/-- A point off all arcs is in the segment after the last arc of each corner at it. -/
theorem faceLevel_eq_of_forall_not_isLow {f : τ × Fin 4} {b : Fin 4} {p : Point (2 * m)}
    (hb : 0 < p.1 b) (h : ∀ c, ¬ IsLow A f c p) : faceLevel A f b p = A f b := by
  have hle : A f b ≤ faceLevel A f b p := not_lt.1 fun e => h b ⟨hb, e⟩
  rcases p.eq_corner_or_exists_other hb with ⟨hb', -⟩ | ⟨d, hdb, hd, -, hp⟩
  · rw [faceLevel_of_eq hb'] at hle ⊢
    omega
  · have hle' : A f d ≤ faceLevel A f d p := not_lt.1 fun e => h d ⟨hd, e⟩
    have := faceLevel_add_faceLevel (A := A) (f := f) hdb hp
    omega

include hA hσ in
/-- Points between the same arcs have one colour. -/
theorem SameLabel.hasColour_iff {f : τ × Fin 4} {p q : Point (2 * m)} (hp : p.OnFace f.2)
    (hq : q.OnFace f.2) (h : SameLabel A f p q) :
    HasColour A σ f.1 p ↔ HasColour A σ f.1 q := by
  obtain ⟨t, a⟩ := f
  by_cases hlow : ∃ b, IsLow A (t, a) b p
  · obtain ⟨b, hb⟩ := hlow
    rw [NormalSurfaces.hasColour_iff hA hσ hp hb.1,
      NormalSurfaces.hasColour_iff hA hσ hq ((h b).1.1 hb).1, (h b).2 hb]
  · push Not at hlow
    obtain ⟨-, b, -, hb⟩ := p.exists_pos_and_onFace
    obtain ⟨-, d, -, hd⟩ := q.exists_pos_and_onFace
    rw [NormalSurfaces.hasColour_iff hA hσ hp hb, NormalSurfaces.hasColour_iff hA hσ hq hd,
      faceLevel_eq_of_forall_not_isLow hb hlow,
      faceLevel_eq_of_forall_not_isLow hd fun c e => hlow c ((h c).1.2 e)]
    rcases eq_or_ne b d with rfl | hbd
    · rfl
    exact colour_eq_one_iff rfl (hσ.parity t a b d hbd (hp.ne_of_pos hb) (hq.ne_of_pos hd))

include hA hσ in
/-- Neighbours of one colour lie between the same arcs. -/
theorem sameLabel_of_adj {t : τ} {a : Fin 4} {p q : Point (2 * m)} (hpa : p.OnFace a)
    (hqa : q.OnFace a) (hadj : p.Adj q) (hcol : HasColour A σ t p ↔ HasColour A σ t q) :
    SameLabel A (t, a) p q := by
  obtain ⟨x, y, hxy, h0, hx, hy⟩ := hadj
  have hax : a ≠ x := hpa.ne_of_pos (by omega)
  have hay : a ≠ y := hqa.ne_of_pos (by omega)
  have hp : ∀ c, c ≠ x → c ≠ y → p.1 c = 0 := fun c h h' => (h0 c h h').1
  have hq : ∀ c, c ≠ x → c ≠ y → q.1 c = 0 := fun c h h' => (h0 c h h').2
  rw [hasColour_iff_of_edge hA hσ hxy.symm hax hay hp,
    hasColour_iff_of_edge hA hσ hxy.symm hax hay hq] at hcol
  have hpx := p.le_succ x
  have hw := hA.le_steps t a x y hxy hax hay
  have hle : segment m (A (t, a) x + A (t, a) y) (2 * m + 1 - p.1 x) ≤
      segment m (A (t, a) x + A (t, a) y) (2 * m + 1 - q.1 x) := segment_mono (by omega)
  have hle' : segment m (A (t, a) x + A (t, a) y) (2 * m + 1 - q.1 x) ≤
      segment m (A (t, a) x + A (t, a) y) (2 * m + 1 - p.1 x) + 1 := by
    rw [show 2 * m + 1 - q.1 x = 2 * m + 1 - p.1 x + 1 by omega]
    exact segment_succ hw
  have heq : segment m (A (t, a) x + A (t, a) y) (2 * m + 1 - p.1 x) =
      segment m (A (t, a) x + A (t, a) y) (2 * m + 1 - q.1 x) := by
    by_contra hne
    have hone : segment m (A (t, a) x + A (t, a) y) (2 * m + 1 - q.1 x) =
        segment m (A (t, a) x + A (t, a) y) (2 * m + 1 - p.1 x) + 1 := by omega
    rw [hone, Nat.cast_add, Nat.cast_one, ← add_assoc] at hcol
    exact (by decide : ∀ u : ZMod 2, ¬(u = 1 ↔ u + 1 = 1)) _ hcol
  have hpy := faceLevel_add_faceLevel (A := A) (f := (t, a)) hxy.symm hp
  have hqy := faceLevel_add_faceLevel (A := A) (f := (t, a)) hxy.symm hq
  rw [faceLevel_of_edge hxy.symm hp] at hpy
  rw [faceLevel_of_edge hxy.symm hq] at hqy
  intro b
  rcases eq_or_ne b x with rfl | hbx
  · rw [isLow_iff_of_edge hxy.symm hp, isLow_iff_of_edge hxy.symm hq, faceLevel_of_edge hxy.symm hp,
      faceLevel_of_edge hxy.symm hq, heq]
    exact ⟨Iff.rfl, fun _ => rfl⟩
  rcases eq_or_ne b y with rfl | hby
  · have hp' : ∀ c, c ≠ b → c ≠ x → p.1 c = 0 := fun c h h' => hp c h' h
    have hq' : ∀ c, c ≠ b → c ≠ x → q.1 c = 0 := fun c h h' => hq c h' h
    rw [isLow_iff_of_edge hxy hp', isLow_iff_of_edge hxy hq', ← faceLevel_of_edge hxy hp',
      ← faceLevel_of_edge hxy hq', show faceLevel A (t, a) b p = faceLevel A (t, a) b q by omega]
    exact ⟨Iff.rfl, fun _ => rfl⟩
  · exact ⟨iff_of_false (fun h => h.1.ne' (hp b hbx hby)) (fun h => h.1.ne' (hq b hbx hby)),
      fun h => absurd (hp b hbx hby) h.1.ne'⟩

/-- A point among fewer arcs at a corner is nearer to it. -/
theorem beyond_of_isLow {f : τ × Fin 4} {b : Fin 4} {p r : Point (2 * m)} (hp : IsLow A f b p)
    (hr : IsLow A f b r → faceLevel A f b p < faceLevel A f b r) : p.Beyond b r := by
  rcases Nat.eq_zero_or_pos (r.1 b) with hrb | hrb
  · exact Or.inl hrb
  by_cases hlt : r.1 b < p.1 b
  · exact Or.inr (Or.inl hlt)
  rcases r.eq_corner_or_exists_other hrb with ⟨hr', -⟩ | ⟨c, hcb, hc, hbc, hrc⟩
  · have := hr ⟨hrb, by rw [faceLevel_of_eq hr']; exact (Nat.zero_le _).trans_lt hp.2⟩
    rw [faceLevel_of_eq hr'] at this
    omega
  rcases p.eq_corner_or_exists_other hp.1 with ⟨hp', -⟩ | ⟨d, hdb, hd, hbd, hpd⟩
  · omega
  rcases eq_or_ne d c with rfl | hdc
  · exfalso
    have hle : faceLevel A f b r ≤ faceLevel A f b p := by
      rw [faceLevel_of_edge hdb hrc, faceLevel_of_edge hdb hpd]
      exact segment_mono (by omega)
    exact hle.not_gt (hr ⟨hrb, hle.trans_lt hp.2⟩)
  · exact Or.inr (Or.inr ⟨c, hcb, hc, hpd c hcb hdc.symm, by omega⟩)

/-- A chord between the same arcs is crossed by none between others. -/
theorem sameSide_of_not_sameLabel {f : τ × Fin 4} {p q r s : Point (2 * m)} (hp : p.OnFace f.2)
    (hq : q.OnFace f.2) (hr : r.OnFace f.2) (hs : s.OnFace f.2) (hpq : SameLabel A f p q)
    (hrs : SameLabel A f r s) (hne : ¬ SameLabel A f p r) :
    SameSide (p.key f.2) (q.key f.2) (r.key f.2) (s.key f.2) := by
  -- a chord among the arcs at `b` against one farther from `b`
  have core : ∀ {p q r s : Point (2 * m)} {b}, p.OnFace f.2 → q.OnFace f.2 → r.OnFace f.2 →
      s.OnFace f.2 → SameLabel A f p q → SameLabel A f r s → IsLow A f b p →
      (IsLow A f b r → faceLevel A f b p < faceLevel A f b r) →
      SameSide (p.key f.2) (q.key f.2) (r.key f.2) (s.key f.2) := by
    intro p q r s b hp hq hr hs hpq hrs hb hlt
    have hb' : IsLow A f b q := (hpq b).1.1 hb
    have hlt' : IsLow A f b s → faceLevel A f b p < faceLevel A f b s := fun h => by
      rw [← (hrs b).2 ((hrs b).1.2 h)]
      exact hlt ((hrs b).1.2 h)
    rw [(hpq b).2 hb] at hlt'
    refine Point.sameSide_of_beyond (hp.ne_of_pos hb.1).symm hp hq hr hs hb.1 hb'.1
      (beyond_of_isLow hb hlt) ?_ ?_ (beyond_of_isLow hb' hlt') <;> apply beyond_of_isLow
    · exact hb
    · exact fun h => (hpq b).2 hb ▸ hlt' h
    · exact hb'
    · exact fun h => (hpq b).2 hb ▸ hlt h
  have swap : ∀ {p q r s : ℕ}, p ≠ r → p ≠ s → q ≠ r → q ≠ s → SameSide r s p q →
      SameSide p q r s := fun _ _ _ _ h => by unfold SameSide at *; omega
  have ne : ∀ {x y : Point (2 * m)}, x.OnFace f.2 → y.OnFace f.2 → ¬ SameLabel A f x y →
      x.key f.2 ≠ y.key f.2 := fun {x y} hx hy h e => h (by
    rw [Point.key_injective hx hy e]
    exact fun _ => ⟨Iff.rfl, fun _ => rfl⟩)
  have rev : SameSide (r.key f.2) (s.key f.2) (p.key f.2) (q.key f.2) →
      SameSide (p.key f.2) (q.key f.2) (r.key f.2) (s.key f.2) :=
    swap (ne hp hr hne) (ne hp hs fun e => hne (e.trans hrs.symm))
      (ne hq hr fun e => hne (hpq.trans e))
      (ne hq hs fun e => hne ((hpq.trans e).trans hrs.symm))
  obtain ⟨b, hb⟩ := not_forall.1 hne
  by_cases hbp : IsLow A f b p
  · by_cases hbr : IsLow A f b r
    · rcases lt_trichotomy (faceLevel A f b p) (faceLevel A f b r) with h | h | h
      · exact core hp hq hr hs hpq hrs hbp fun _ => h
      · exact absurd ⟨iff_of_true hbp hbr, fun _ => h⟩ hb
      · exact rev (core hr hs hp hq hrs hpq hbr fun _ => h)
    · exact core hp hq hr hs hpq hrs hbp fun e => absurd e hbr
  · by_cases hbr : IsLow A f b r
    · exact rev (core hr hs hp hq hrs hpq hbr fun e => absurd e hbp)
    · exact absurd ⟨iff_of_false hbp hbr, fun e => absurd e hbp⟩ hb

/-- **The state of nested normal arcs and colours of the corners.** -/
def coordinateState (hA : IsArcSystem g m A) (hσ : IsSideColouring g A σ) :
    State g (2 * m) where
  pts t := {p | HasColour A σ t p}
  rel f p q := p.OnFace f.2 ∧ q.OnFace f.2 ∧ HasColour A σ f.1 p ∧ SameLabel A f p q
  mem_map f p hp := by
    obtain ⟨-, b, -, hb⟩ := p.exists_pos_and_onFace
    have hp' : (p.map (g.vertexMap f)).OnFace (g.partner f).2 :=
      g.vertexMap_self f ▸ Point.onFace_map_iff.2 hp
    simp only [Set.mem_ofPred_eq]
    rw [hasColour_iff hA hσ hp hb,
      hasColour_iff hA hσ hp' (b := g.vertexMap f b) (by rwa [Point.map_apply]),
      Prod.mk.eta, hA.faceLevel_map, hσ.map_eq f b (hp.ne_of_pos hb).symm]
  rel_map f p q := by
    rintro ⟨hp, hq, hY, h⟩
    have low : ∀ x : Point (2 * m), ∀ b, IsLow A (g.partner f) (g.vertexMap f b)
        (x.map (g.vertexMap f)) ↔ IsLow A f b x := fun x b => by
      rw [IsLow, IsLow, Point.map_apply, hA.faceLevel_map, hA.map_eq]
    refine ⟨g.vertexMap_self f ▸ Point.onFace_map_iff.2 hp,
      g.vertexMap_self f ▸ Point.onFace_map_iff.2 hq, ?_, fun b' => ?_⟩
    · obtain ⟨-, b, -, hb⟩ := p.exists_pos_and_onFace
      rw [hasColour_iff hA hσ hp hb] at hY
      rw [hasColour_iff hA hσ (g.vertexMap_self f ▸ Point.onFace_map_iff.2 hp)
        (b := g.vertexMap f b) (by rwa [Point.map_apply]), Prod.mk.eta, hA.faceLevel_map,
        hσ.map_eq f b (hp.ne_of_pos hb).symm]
      exact hY
    · obtain ⟨b, rfl⟩ := (g.vertexMap f).surjective b'
      simp only [low, hA.faceLevel_map]
      exact h b
  rel_mem f p q h := ⟨h.1, h.2.2.1⟩
  rel_refl f p hp h := ⟨hp, hp, h, fun _ => ⟨Iff.rfl, fun _ => rfl⟩⟩
  rel_symm f p q h := ⟨h.2.1, h.1, (h.2.2.2.hasColour_iff hA hσ h.1 h.2.1).1 h.2.2.1,
    h.2.2.2.symm⟩
  rel_trans f p q r h h' := ⟨h.1, h'.2.1, h.2.2.1, h.2.2.2.trans h'.2.2.2⟩
  rel_adj f p q hp hq ha hY hY' :=
    ⟨hp, hq, hY, sameLabel_of_adj hA hσ (a := f.2) hp hq ha (iff_of_true hY hY')⟩
  noncrossing f p q r s h h' hc := ⟨h.1, h'.1, h.2.2.1, by_contra fun hne =>
    hc (sameSide_of_not_sameLabel h.1 h.2.1 h'.1 h'.2.1 h.2.2.2 h'.2.2.2 hne)⟩

/-- The coloured points of the state. -/
theorem mem_coordinateState_pts {t : τ} {p : Point (2 * m)} :
    p ∈ (coordinateState hA hσ).pts t ↔ HasColour A σ t p :=
  Iff.rfl

include hA hσ in
/-- The other colours colour the other points. -/
theorem hasColour_add_one_iff {t : τ} {p : Point (2 * m)} :
    HasColour A (fun t b => σ t b + 1) t p ↔ ¬ HasColour A σ t p := by
  obtain ⟨a, b, ha, hb⟩ := p.exists_pos_and_onFace
  rw [hasColour_iff hA hσ.add_one ha hb, hasColour_iff hA hσ ha hb]
  generalize σ t b = u
  generalize (faceLevel A (t, a) b p : ZMod 2) = v
  revert u v
  decide

include hA hσ in
/-- **Two points of the other colour in different regions are separated by a chord.** -/
theorem exists_chord_of_not_sameLabel {t : τ} {a b : Fin 4} {r s : Point (2 * m)}
    (hra : r.OnFace a) (hsa : s.OnFace a) (hr : ¬ HasColour A σ t r)
    (hs : ¬ HasColour A σ t s) (hb : IsLow A (t, a) b r)
    (hfar : IsLow A (t, a) b s → faceLevel A (t, a) b r < faceLevel A (t, a) b s) :
    ∃ u v, (coordinateState hA hσ).rel (t, a) u v ∧
      ¬ SameSide (u.key a) (v.key a) (r.key a) (s.key a) := by
  have hba : b ≠ a := (hra.ne_of_pos hb.1).symm
  obtain ⟨d, e, hda, hea, hbd, hbe, hde⟩ := (by decide : ∀ a b : Fin 4, b ≠ a →
    ∃ d e, d ≠ a ∧ e ≠ a ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e) a b hba
  set l := faceLevel A (t, a) b r with hl
  have hlb : l < A (t, a) b := hb.2
  -- the places of the next segment on the two edges at `b`
  have place : ∀ d, d ≠ a → b ≠ d → ∃ u : Point (2 * m),
      (∀ c, c ≠ b → c ≠ d → u.1 c = 0) ∧ faceLevel A (t, a) b u = l + 1 ∧
      HasColour A σ t u ∧ (∀ c, IsLow A (t, a) c u ↔ c = b ∧ l + 1 < A (t, a) b) := by
    intro d hda hbd
    obtain ⟨i, hi, hseg⟩ := exists_segment_eq (hA.le_steps t a b d hbd hba.symm hda.symm)
      (show l + 1 ≤ A (t, a) b + A (t, a) d by omega)
    let u : Point (2 * m) :=
      ⟨fun c => if c = b then 2 * m + 1 - i else if c = d then i else 0, by
        rw [Finset.sum_eq_add b d hbd (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
        simp [hbd.symm]
        omega, b, d, fun c h h' => by simp [h, h']⟩
    have hu : ∀ c, c ≠ b → c ≠ d → u.1 c = 0 := fun c h h' => by simp [u, h, h']
    have hlev : faceLevel A (t, a) b u = l + 1 := by
      rw [faceLevel_of_edge hbd.symm hu]
      simp [u, show 2 * m + 1 - (2 * m + 1 - i) = i by omega, hseg]
    have hd' := faceLevel_add_faceLevel (A := A) (f := (t, a)) hbd.symm hu
    refine ⟨u, hu, hlev, ?_, fun c => ?_⟩
    · have hrc := (not_congr (hasColour_iff hA hσ hra hb.1)).1 hr
      rw [hasColour_iff_of_edge hA hσ hbd.symm hba.symm hda.symm hu,
        ← faceLevel_of_edge hbd.symm hu, hlev, Nat.cast_add, Nat.cast_one]
      rw [← hl] at hrc
      revert hrc
      generalize σ t b = u
      generalize (l : ZMod 2) = v
      revert u v
      decide
    · rcases eq_or_ne c b with rfl | hcb
      · rw [isLow_iff_of_edge hbd.symm hu, ← faceLevel_of_edge hbd.symm hu, hlev]
        exact (and_iff_right rfl).symm
      refine iff_of_false (fun h => ?_) fun h => hcb h.1
      rcases eq_or_ne c d with rfl | hcd
      · have := h.2
        omega
      · exact h.1.ne' (hu c hcb hcd)
  obtain ⟨u, hu, hul, huY, hulow⟩ := place d hda hbd
  obtain ⟨v, hv, hvl, -, hvlow⟩ := place e hea hbe
  have hua : u.OnFace a := hu a hba.symm hda.symm
  have hva : v.OnFace a := hv a hba.symm hea.symm
  refine ⟨u, v, ⟨hua, hva, huY, fun c => ⟨(hulow c).trans (hvlow c).symm, fun h => ?_⟩⟩, ?_⟩
  · rw [((hulow c).1 h).1, hul, hvl]
  have supp : ∀ {x : Point (2 * m)} {d e : Fin 4}, x.OnFace a → d ≠ e → b ≠ d → b ≠ e →
      d ≠ a → e ≠ a → x.1 e = 0 → ∀ c, c ≠ b → c ≠ d → x.1 c = 0 := by
    intro x d e hx hde hbd hbe hda hea hxe c hcb hcd
    have : ∀ a b d e c : Fin 4, b ≠ a → d ≠ a → e ≠ a → b ≠ d → b ≠ e → d ≠ e → c ≠ b → c ≠ d →
        c = a ∨ c = e := by decide +kernel
    rcases this a b d e c hba hda hea hbd hbe hde hcb hcd with rfl | rfl
    exacts [hx, hxe]
  have near : ∀ {w : Point (2 * m)} {d e : Fin 4}, d ≠ e → b ≠ d → b ≠ e → d ≠ a → e ≠ a →
      (∀ c, c ≠ b → c ≠ d → w.1 c = 0) → faceLevel A (t, a) b w = l + 1 →
      (r.1 e = 0 → w.1 b < r.1 b) ∧ (s.1 e = 0 → s.1 b < w.1 b) := by
    intro w d e hde hbd hbe hda hea hw hwl
    constructor <;> intro he <;> by_contra! hle
    · have h := segment_mono (m := m) (w := A (t, a) b + A (t, a) d)
        (show 2 * m + 1 - w.1 b ≤ 2 * m + 1 - r.1 b by omega)
      rw [← faceLevel_of_edge hbd.symm hw,
        ← faceLevel_of_edge hbd.symm (supp hra hde hbd hbe hda hea he), hwl] at h
      omega
    · have hx := supp hsa hde hbd hbe hda hea he
      have h := segment_mono (m := m) (w := A (t, a) b + A (t, a) d)
        (show 2 * m + 1 - s.1 b ≤ 2 * m + 1 - w.1 b by omega)
      rw [← faceLevel_of_edge hbd.symm hw, ← faceLevel_of_edge hbd.symm hx, hwl] at h
      -- else `s` is in the segment of `w`, which has the other colour
      have hsl : l + 1 = faceLevel A (t, a) b s := by
        by_cases hlow : IsLow A (t, a) b s
        · have := hfar hlow
          omega
        · have := (not_congr (isLow_iff_of_edge hbd.symm hx)).1 hlow
          rw [← faceLevel_of_edge hbd.symm hx] at this
          omega
      refine hs ?_
      rw [hasColour_iff_of_edge hA hσ hbd.symm hba.symm hda.symm hx,
        ← faceLevel_of_edge hbd.symm hx, ← hsl, Nat.cast_add, Nat.cast_one]
      have hrc := (not_congr (hasColour_iff hA hσ hra hb.1)).1 hr
      rw [← hl] at hrc
      revert hrc
      generalize σ t b = x
      generalize (l : ZMod 2) = y
      revert x y
      decide
  exact Point.not_sameSide_of_straddles hba hda hea hbd hbe hde hua hva hra hsa
    (hu e hbe.symm hde.symm) (hv d hbd.symm hde) hb.1
    (near hde hbd hbe hda hea hu hul).1 (near hde.symm hbe hbd hea hda hv hvl).1
    (near hde hbd hbe hda hea hu hul).2 (near hde.symm hbe hbd hea hda hv hvl).2

/-- **The other side of the state has the other colours.** -/
theorem dual_coordinateState :
    (coordinateState hA hσ).dual = coordinateState hA hσ.add_one := by
  refine State.ext (funext fun t => Set.ext fun p => (hasColour_add_one_iff hA hσ).symm)
    (funext fun f => funext fun r => funext fun s => propext ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨hr, hs, hrX, hsX, hsep⟩ := h
    refine ⟨hr, hs, (hasColour_add_one_iff hA hσ).2 hrX, by_contra fun hne => ?_⟩
    obtain ⟨b, hb⟩ := not_forall.1 hne
    have side : ∀ {x y : ℕ} {u v : ℕ}, SameSide u v x y → SameSide u v y x := fun h => h.symm
    by_cases hbr : IsLow A f b r
    · by_cases hbs : IsLow A f b s
      · rcases lt_trichotomy (faceLevel A f b r) (faceLevel A f b s) with h | h | h
        · obtain ⟨u, v, huv, hc⟩ :=
            exists_chord_of_not_sameLabel hA hσ hr hs hrX hsX hbr fun _ => h
          exact hc (hsep u v huv)
        · exact hb ⟨iff_of_true hbr hbs, fun _ => h⟩
        · obtain ⟨u, v, huv, hc⟩ :=
            exists_chord_of_not_sameLabel hA hσ hs hr hsX hrX hbs fun _ => h
          exact hc (side (hsep u v huv))
      · obtain ⟨u, v, huv, hc⟩ :=
          exists_chord_of_not_sameLabel hA hσ hr hs hrX hsX hbr fun e => absurd e hbs
        exact hc (hsep u v huv)
    · by_cases hbs : IsLow A f b s
      · obtain ⟨u, v, huv, hc⟩ :=
          exists_chord_of_not_sameLabel hA hσ hs hr hsX hrX hbs fun e => absurd e hbr
        exact hc (side (hsep u v huv))
      · exact hb ⟨iff_of_false hbr hbs, fun e => absurd e hbr⟩
  · obtain ⟨hr, hs, hY, hlab⟩ := h
    have hrX := (hasColour_add_one_iff hA hσ).1 hY
    have hsX := fun e => hrX ((hlab.hasColour_iff hA hσ hr hs).2 e)
    refine ⟨hr, hs, hrX, hsX, fun p q hpq => ?_⟩
    exact sameSide_of_not_sameLabel hpq.1 hpq.2.1 hr hs hpq.2.2.2 hlab
      fun e => hrX ((e.hasColour_iff hA hσ hpq.1 hr).1 hpq.2.2.1)

end NormalSurfaces
