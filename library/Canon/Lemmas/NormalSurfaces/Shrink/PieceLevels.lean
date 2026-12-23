/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurface.Gluing.PieceArcs
import Canon.Lemmas.NormalSurfaces.Pattern.EdgeSwitches
import Canon.Lemmas.NormalSurfaces.Shrink.CoordinateState

/-!
# Sides of the pieces in the state of nested arcs

In a tetrahedron with `T b` triangles at each corner `b` and `n` pieces of a further type the
regions of the faces keep the side of every triangle and every square.  So a component meets an
edge in one segment, unless the further pieces are octagons and the edge is crossed twice by them.

## Main definitions

* `NormalSurfaces.IsWithin`: the point is within so many arcs of a corner.

## Main results

* `NormalSurfaces.faceLevel_bounds_of_conn`: only middle segments can be joined along an edge.
* `NormalSurfaces.faceLevel_eq_of_conn_of_square`: without octagons none are.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {m : ℕ} {A : τ × Fin 4 → Fin 4 → ℕ}

/-- The point lies at most `j` arcs from the corner `b`. -/
def IsWithin (A : τ × Fin 4 → Fin 4 → ℕ) (t : τ) (b : Fin 4) (j : ℕ) (p : Point (2 * m)) : Prop :=
  ∃ a, p.OnFace a ∧ 0 < p.1 b ∧ faceLevel A (t, a) b p ≤ j

/-- A point on no edge at the corner is not within its arcs. -/
theorem not_isWithin_of_eq_zero {t : τ} {b : Fin 4} {j : ℕ} {p : Point (2 * m)} (h : p.1 b = 0) :
    ¬ IsWithin A t b j p :=
  fun ⟨_, _, hb, _⟩ => hb.ne' h

variable (hA : IsArcSystem g m A)

include hA in
/-- Being within arcs can be read in any face at the point. -/
theorem isWithin_iff {t : τ} {a b : Fin 4} {j : ℕ} {p : Point (2 * m)} (ha : p.OnFace a) :
    IsWithin A t b j p ↔ 0 < p.1 b ∧ faceLevel A (t, a) b p ≤ j := by
  refine ⟨?_, fun h => ⟨a, ha, h⟩⟩
  rintro ⟨c, hc, hb, h⟩
  exact ⟨hb, (hA.faceLevel_eq ha hc hb).le.trans h⟩

include hA in
/-- Being within fewer arcs than there are at a corner is kept in a region. -/
theorem SameLabel.isWithin_iff {t : τ} {a b : Fin 4} {j : ℕ} {p q : Point (2 * m)}
    (hp : p.OnFace a) (hq : q.OnFace a) (h : SameLabel A (t, a) p q) (hj : j < A (t, a) b) :
    IsWithin A t b j p ↔ IsWithin A t b j q := by
  rw [NormalSurfaces.isWithin_iff hA hp, NormalSurfaces.isWithin_iff hA hq]
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · have hl : IsLow A (t, a) b p := ⟨h₁, h₂.trans_lt hj⟩
    exact ⟨((h b).1.1 hl).1, (h b).2 hl ▸ h₂⟩
  · have hl : IsLow A (t, a) b q := ⟨h₁, h₂.trans_lt hj⟩
    exact ⟨((h b).1.2 hl).1, ((h b).2 ((h b).1.2 hl)).symm ▸ h₂⟩

/-- What the regions keep, the components keep. -/
theorem State.Conn.iff_of_forall_rel {N : ℕ} {Q : State g N} {t : τ} {S : Point N → Prop}
    (hS : ∀ a p q, Q.rel (t, a) p q → (S p ↔ S q)) {p q : Point N} (h : Q.Conn t p q) :
    S p ↔ S q := by
  obtain ⟨-, -, h⟩ := h
  induction h with
  | rel x y e =>
    obtain ⟨a, ha⟩ := e
    exact hS a x y ha
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable {t : τ} {T : Fin 4 → ℕ} {k : Fin 10} {n : ℕ}
  (hloc : ∀ a c, a ≠ c → A (t, a) c = T c + arcNumber k a c * n)

include hA hloc in
/-- The regions keep the sides of the triangles. -/
theorem SameLabel.triangle_iff {a b : Fin 4} {j : ℕ} {p q : Point (2 * m)} (hp : p.OnFace a)
    (hq : q.OnFace a) (h : SameLabel A (t, a) p q) (hj : j < T b) :
    IsWithin A t b j p ↔ IsWithin A t b j q := by
  rcases eq_or_ne a b with rfl | hab
  · exact iff_of_false (not_isWithin_of_eq_zero hp) (not_isWithin_of_eq_zero hq)
  · exact h.isWithin_iff hA hp hq (by rw [hloc a b hab]; omega)

variable {Q : State g (2 * m)}
  (hrel : ∀ a p q, Q.rel (t, a) p q → SameLabel A (t, a) p q)

include hA hloc hrel in
/-- **Only middle segments can be joined along an edge**: if the segment of `p` is nearer to `b`
than that of a joined `r`, both are between the triangles of the two ends. -/
theorem faceLevel_bounds_of_conn {a b d : Fin 4} {p r : Point (2 * m)} (hbd : b ≠ d) (hab : a ≠ b)
    (had : a ≠ d) (hp : p.OnEdge b d) (hr : r.OnEdge b d) (h : Q.Conn t p r)
    (hlt : faceLevel A (t, a) b p < faceLevel A (t, a) b r) :
    T b ≤ faceLevel A (t, a) b p ∧
      faceLevel A (t, a) b r ≤ T b + (arcNumber k a b + arcNumber k a d) * n := by
  have hpa := hp.onFace hab had
  have hra := hr.onFace hab had
  have sp := faceLevel_add_faceLevel (A := A) (f := (t, a)) hbd.symm hp
  have sr := faceLevel_add_faceLevel (A := A) (f := (t, a)) hbd.symm hr
  rw [hloc a b hab, hloc a d had] at sp sr
  have pos : ∀ {x : Point (2 * m)} {u v : Fin 4}, u ≠ v → x.OnEdge u v →
      faceLevel A (t, a) u x < A (t, a) u + A (t, a) v → 0 < x.1 u := by
    intro x u v huv hx hl
    refine Nat.pos_of_ne_zero fun e => hl.ne ?_
    rw [faceLevel_of_edge huv.symm hx, e, Nat.sub_zero, segment_last]
  have key : ∀ u j, j < T u → (IsWithin A t u j p ↔ IsWithin A t u j r) := fun u j hj =>
    h.iff_of_forall_rel fun c x y hxy =>
      (hrel c x y hxy).triangle_iff hA hloc (Q.rel_mem' hxy).1 (Q.rel_mem' hxy).2.1 hj
  have hAb := hloc a b hab
  have hAd := hloc a d had
  constructor
  · by_contra hT
    rw [not_le] at hT
    have h' := (key b _ hT).1 ((isWithin_iff hA hpa).2
      ⟨pos hbd hp (by omega), le_rfl⟩)
    rw [isWithin_iff hA hra] at h'
    omega
  · by_contra hT
    rw [not_le, Nat.add_mul] at hT
    have hd : faceLevel A (t, a) d r < T d := by omega
    have h' := (key d _ hd).2 ((isWithin_iff hA hra).2
      ⟨pos hbd.symm hr.symm (by omega), le_rfl⟩)
    rw [isWithin_iff hA hpa] at h'
    omega

include hA hloc hrel in
/-- **The side of a square of the pieces is kept along regions.** `P` is the pair of corners on
one side of it. -/
theorem separatedSide_iff_of_rel (hk : 4 ≤ k.val) {P : Finset (Fin 4)}
    (hP : ∀ a c, a ≠ c → arcNumber k a c = 1 → (c ∈ P → ∀ e ∈ P, e ≠ a → e = c) ∧
      (c ∉ P → ∀ e, e ≠ a → e ≠ c → e ∈ P ∧ arcNumber k a e = 0))
    {i : ℕ} (hi : i < n) {c : Fin 4} {x y : Point (2 * m)} (hxy : Q.rel (t, c) x y) :
    (∃ e ∈ P, IsWithin A t e (T e + i) x) ↔ ∃ e ∈ P, IsWithin A t e (T e + i) y := by
  let side : ℕ → Point (2 * m) → Prop := fun i x => ∃ e ∈ P, IsWithin A t e (T e + i) x
  show side i x ↔ side i y
  obtain ⟨hx, hy, -, -⟩ := Q.rel_mem' hxy
  obtain ⟨u, hu⟩ : ∃ u, arcNumber k c u = 1 :=
    (by decide +kernel : ∀ (k : Fin 10) (c : Fin 4), 4 ≤ k.val → ∃ u, arcNumber k c u = 1) k c hk
  have hcu := ne_of_arcNumber hu
  have hAu : A (t, c) u = T u + n := by rw [hloc c u hcu, hu, one_mul]
  obtain ⟨hin, hout⟩ := hP c u hcu hu
  by_cases huP : u ∈ P
  · have : ∀ z : Point (2 * m), z.OnFace c → (side i z ↔ IsWithin A t u (T u + i) z) := by
      intro z hz
      refine ⟨?_, fun h => ⟨u, huP, h⟩⟩
      rintro ⟨e, he, hw⟩
      rcases eq_or_ne e c with rfl | hec
      · exact absurd hw (not_isWithin_of_eq_zero hz)
      · exact hin huP e he hec ▸ hw
    rw [this x hx, this y hy]
    exact (hrel c x y hxy).isWithin_iff hA hx hy (show _ < A (t, c) u by omega)
  · have : ∀ z : Point (2 * m), z.OnFace c →
        (side i z ↔ ¬ IsWithin A t u (T u + (n - 1 - i)) z) := by
      intro z hz
      rw [isWithin_iff hA hz]
      rcases Nat.eq_zero_or_pos (z.1 u) with hzu | hzu
      · refine iff_of_true ?_ fun h => h.1.ne' hzu
        -- the point is on the edge off the corner
        obtain ⟨-, e, -, he⟩ := z.exists_pos_and_onFace
        have hec : e ≠ c := fun h => he.ne' (h ▸ hz)
        have heu : e ≠ u := fun h => he.ne' (h ▸ hzu)
        obtain ⟨heP, he0⟩ := hout huP e hec heu
        rcases z.eq_corner_or_exists_other he with ⟨h, -⟩ | ⟨e', hee', he', -, hze⟩
        · exact ⟨e, heP, (isWithin_iff hA hz).2 ⟨he, by rw [faceLevel_of_eq h]; omega⟩⟩
        have he'c : e' ≠ c := fun h => he'.ne' (h ▸ hz)
        have he'u : e' ≠ u := fun h => he'.ne' (h ▸ hzu)
        obtain ⟨he'P, he'0⟩ := hout huP e' he'c he'u
        have hsum := faceLevel_add_faceLevel (A := A) (f := (t, c)) hee' hze
        rw [hloc c e hec.symm, hloc c e' he'c.symm, he0, he'0, Nat.zero_mul, Nat.add_zero,
          Nat.add_zero] at hsum
        by_cases hle : faceLevel A (t, c) e z ≤ T e + i
        · exact ⟨e, heP, (isWithin_iff hA hz).2 ⟨he, hle⟩⟩
        · exact ⟨e', he'P, (isWithin_iff hA hz).2 ⟨he', by omega⟩⟩
      rcases z.eq_corner_or_exists_other hzu with ⟨h, h0⟩ | ⟨e, heu, he, -, hze⟩
      · refine iff_of_false ?_ (not_not.2 ⟨hzu, by rw [faceLevel_of_eq h]; omega⟩)
        rintro ⟨e, he, hw⟩
        exact not_isWithin_of_eq_zero (h0 e fun eq => huP (eq ▸ he)) hw
      have hec : e ≠ c := fun h => he.ne' (h ▸ hz)
      obtain ⟨heP, he0⟩ := hout huP e hec heu
      have hsum := faceLevel_add_faceLevel (A := A) (f := (t, c)) heu hze
      rw [hAu, hloc c e hec.symm, he0, Nat.zero_mul, Nat.add_zero] at hsum
      constructor
      · rintro ⟨e', he', hw⟩
        obtain rfl : e' = e := by
          by_contra hne
          exact not_isWithin_of_eq_zero (hze e' (fun eq => huP (eq ▸ he')) hne) hw
        rw [isWithin_iff hA hz] at hw
        omega
      · intro hn
        exact ⟨e, heP, (isWithin_iff hA hz).2 ⟨he, by omega⟩⟩
    rw [this x hx, this y hy]
    exact not_congr ((hrel c x y hxy).isWithin_iff hA hx hy (show _ < A (t, c) u by omega))

include hA hloc hrel in
/-- **Without octagons a component meets an edge in one segment.** -/
theorem faceLevel_eq_of_conn_of_square (hk : 4 ≤ k.val) (hk7 : k.val < 7) {a b d : Fin 4}
    {p r : Point (2 * m)} (hbd : b ≠ d) (hab : a ≠ b) (had : a ≠ d) (hp : p.OnEdge b d)
    (hr : r.OnEdge b d) (h : Q.Conn t p r) :
    faceLevel A (t, a) b p = faceLevel A (t, a) b r := by
  obtain ⟨P, hP, hcross⟩ : ∃ P : Finset (Fin 4),
      (∀ a c, a ≠ c → arcNumber k a c = 1 →
        (c ∈ P → ∀ e ∈ P, e ≠ a → e = c) ∧
          (c ∉ P → ∀ e, e ≠ a → e ≠ c → e ∈ P ∧ arcNumber k a e = 0)) ∧
      ∀ a b d, a ≠ b → a ≠ d → b ≠ d → arcNumber k a b + arcNumber k a d ≠ 0 →
        arcNumber k a b + arcNumber k a d = 1 ∧ (b ∈ P ↔ d ∉ P) := by
    refine ⟨separatedCorners ⟨k.val, hk7⟩, ?_, ?_⟩
    · exact (by decide +kernel : ∀ k : Fin 7, 4 ≤ k.val → ∀ a c : Fin 4, a ≠ c →
        arcNumber (k.castLE (Nat.le_add_right 7 3)) a c = 1 →
          (c ∈ separatedCorners k → ∀ e ∈ separatedCorners k, e ≠ a → e = c) ∧
            (c ∉ separatedCorners k → ∀ e, e ≠ a → e ≠ c →
              e ∈ separatedCorners k ∧ arcNumber (k.castLE (Nat.le_add_right 7 3)) a e = 0))
        ⟨k.val, hk7⟩ hk
    · exact (by decide +kernel : ∀ k : Fin 7, 4 ≤ k.val → ∀ a b d : Fin 4, a ≠ b → a ≠ d → b ≠ d →
        let k' : Fin 10 := k.castLE (Nat.le_add_right 7 3)
        arcNumber k' a b + arcNumber k' a d ≠ 0 →
          arcNumber k' a b + arcNumber k' a d = 1 ∧
            (b ∈ separatedCorners k ↔ d ∉ separatedCorners k)) ⟨k.val, hk7⟩ hk
  -- the side of a square
  let side : ℕ → Point (2 * m) → Prop := fun i x => ∃ e ∈ P, IsWithin A t e (T e + i) x
  have hside : ∀ i, i < n → ∀ c x y, Q.rel (t, c) x y → (side i x ↔ side i y) :=
    fun _ hi _ _ _ hxy => separatedSide_iff_of_rel hA hloc hrel hk hP hi hxy
  -- a square between two segments of one edge has them on different sides
  have main : ∀ {b d : Fin 4} {p r : Point (2 * m)}, b ≠ d → a ≠ b → a ≠ d → b ∈ P →
      p.OnEdge b d → r.OnEdge b d → Q.Conn t p r →
      faceLevel A (t, a) b p ≠ faceLevel A (t, a) b r →
      arcNumber k a b + arcNumber k a d = 1 → d ∉ P → False := by
    intro b d p r hbd hab had hbP hp hr h hne hone hdP
    have aux : ∀ {p r : Point (2 * m)}, p.OnEdge b d → r.OnEdge b d → Q.Conn t p r →
        ¬ faceLevel A (t, a) b p < faceLevel A (t, a) b r := by
      intro p r hp hr h hlt
      obtain ⟨h₁, h₂⟩ := faceLevel_bounds_of_conn hA hloc hrel hbd hab had hp hr h hlt
      rw [hone, Nat.one_mul] at h₂
      have hpa := hp.onFace hab had
      have hpb : 0 < p.1 b := by
        refine Nat.pos_of_ne_zero fun e => hlt.not_ge ?_
        rw [faceLevel_of_edge hbd.symm hp, e, Nat.sub_zero, faceLevel_of_edge hbd.symm hr]
        exact segment_mono (Nat.sub_le _ _)
      have h' := (h.iff_of_forall_rel (hside (faceLevel A (t, a) b p - T b) (by omega))).1
        ⟨b, hbP, (isWithin_iff hA hpa).2 ⟨hpb, by omega⟩⟩
      obtain ⟨e, heP, hw⟩ := h'
      obtain rfl : e = b := by
        by_contra heb
        exact not_isWithin_of_eq_zero (hr e heb fun eq => hdP (eq ▸ heP)) hw
      rw [isWithin_iff hA (hr.onFace hab had)] at hw
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    exacts [aux hp hr h hlt, aux hr hp h.symm hlt]
  by_contra hne
  by_cases h0 : arcNumber k a b + arcNumber k a d = 0
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := faceLevel_bounds_of_conn hA hloc hrel hbd hab had hp hr h hlt
      rw [h0] at this
      omega
    · have := faceLevel_bounds_of_conn hA hloc hrel hbd hab had hr hp h.symm hlt
      rw [h0] at this
      omega
  obtain ⟨hone, hiff⟩ := hcross a b d hab had hbd h0
  by_cases hbP : b ∈ P
  · exact main hbd hab had hbP hp hr h hne hone (hiff.1 hbP)
  · have sp := faceLevel_add_faceLevel (A := A) (f := (t, a)) hbd.symm hp
    have sr := faceLevel_add_faceLevel (A := A) (f := (t, a)) hbd.symm hr
    refine main hbd.symm had hab (not_not.1 fun hd => hbP (hiff.2 hd)) hp.symm hr.symm h
      (by omega) (by omega) hbP

end NormalSurfaces
