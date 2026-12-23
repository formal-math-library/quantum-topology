/-
Slides across the vertices of a pants pattern.
-/
import Canon.Lemmas.Surface.PantsPattern.CornerCycle
import Canon.Lemmas.Surface.VertexSlide.Defs

/-!
# Slides across the vertices of a pants pattern

The ten corners at the vertex on a curve of a pants pattern are listed, in the order of the
corner permutation, by `Surface.PantsPattern.vertexCorner`.  This file evaluates the vocabulary
of the slides across a vertex (`Surface.IsSlideRun`, `Surface.slideShift`) on this list: a run
which starts at the corner with the index `a` and has the length `m` shifts the edge ends with
the indices `a, …, a + m` by `-1` and the other edge ends at the vertex by `1`.

## Main statements

* `Surface.PantsPattern.slideShift_vertexCorner`: the shift of the edge ends at the vertex of
  a run.
* `Surface.PantsPattern.slideShift_eq_zero_of_vert_ne`: the edge ends at the other vertices are
  not shifted.
* `Surface.PantsPattern.isSlideRun_vertexCorner_iff`: the conditions on a run, on the list of
  the ten corners.
-/

open Sum

namespace Surface

open IdealRealization

namespace PantsPattern

variable {P Γ : Type*} {Q : PantsPattern P Γ} {p p' : P} {j j' : Fin 3}

/-- **The shift of a slide at a vertex of a pants pattern.**  The slide of the run of the
length `m` which starts at the corner with the index `a` at the vertex on a curve shifts the
edge ends with the indices `a, …, a + m` by `-1` and the other edge ends at this vertex by
`1`. -/
theorem slideShift_vertexCorner (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (a i : ZMod 10) (m : ℕ) :
    slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' a) m (Q.vertexCorner p j p' j' i) =
      if (i - a).val ≤ m then -1 else 1 := by
  have key : (∃ k ≤ m, (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ k)
      (Q.vertexCorner p j p' j' a) = Q.vertexCorner p j p' j' i) ↔ (i - a).val ≤ m := by
    constructor
    · rintro ⟨k, hk, hki⟩
      rw [cornerPerm_pow_vertexCorner hc h, (vertexCorner_injective hc j j').eq_iff] at hki
      have e : i - a = (k : ZMod 10) := by
        rw [← hki]
        ring
      rw [e, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans hk
    · intro hle
      refine ⟨(i - a).val, hle, ?_⟩
      rw [cornerPerm_pow_vertexCorner hc h, ZMod.natCast_zmod_val, add_sub_cancel]
  have hsame : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side).SameCycle
      (Q.vertexCorner p j p' j' a) (Q.vertexCorner p j p' j' i) := by
    refine ⟨((i - a).val : ℤ), ?_⟩
    rw [cornerPerm_zpow_vertexCorner hc h, Int.cast_natCast, ZMod.natCast_zmod_val,
      add_sub_cancel]
  unfold slideShift
  by_cases hle : (i - a).val ≤ m
  · rw [if_pos (key.2 hle), if_pos hle]
  · rw [if_neg (fun h' => hle (key.1 h')), if_pos hsame, if_neg hle]

/-- A slide at a vertex of a pants pattern does not shift the edge ends at the other
vertices. -/
theorem slideShift_eq_zero_of_vert_ne {c q : (P × (Bool ⊕ Fin 3)) × Fin 3}
    (hv : Q.vert c.1 c.2 ≠ Q.vert q.1 q.2) (m : ℕ) :
    slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) c m q = 0 := by
  have hsame : ¬ (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side).SameCycle c q :=
    fun hs => hv (Q.sameCycle_cornerPerm_iff.1 hs)
  unfold slideShift
  rw [if_neg, if_neg hsame]
  rintro ⟨k, -, hk⟩
  exact hsame ⟨k, by rw [zpow_natCast]; exact hk⟩

/-- **The runs at a vertex of a pants pattern.**  The corners with the indices
`a, …, a + m - 1` at the vertex on a curve carry a run of corner numbers `x` which can be slid
across the vertex exactly when `m ≤ 8`, the numbers are positive on these corners and vanish on
the corners with the indices `a - 1` and `a + m`, an arc crosses the edge end with the index
`a`, and the arcs through which the strand enters and leaves the run are not the same. -/
theorem isSlideRun_vertexCorner_iff (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ} (a : ZMod 10)
    (m : ℕ) :
    IsSlideRun (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x
        (Q.vertexCorner p j p' j' a) m ↔
      m ≤ 8 ∧
      (∀ i < m, 0 < x (Q.vertexCorner p j p' j' (a + i)).1 (Q.vertexCorner p j p' j' (a + i)).2) ∧
      x (Q.vertexCorner p j p' j' (a - 1)).1 (Q.vertexCorner p j p' j' (a - 1)).2 = 0 ∧
      x (Q.vertexCorner p j p' j' (a + m)).1 (Q.vertexCorner p j p' j' (a + m)).2 = 0 ∧
      0 < x (Q.vertexCorner p j p' j' (a - 1)).1 ((Q.vertexCorner p j p' j' (a - 1)).2 + 2) ∧
      Q.vertexCorner p j p' j' (a + m) ≠
        ((Q.vertexCorner p j p' j' (a - 1)).1, (Q.vertexCorner p j p' j' (a - 1)).2 + 1) := by
  have hinv : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)⁻¹
      (Q.vertexCorner p j p' j' a) = Q.vertexCorner p j p' j' (a - 1) := by
    have h1 := cornerPerm_zpow_vertexCorner hc h (-1) a
    rw [zpow_neg_one] at h1
    rw [h1]
    congr 1
    push_cast
    ring
  have hpow := cornerPerm_pow_vertexCorner hc h (i := a)
  constructor
  · intro hr
    refine ⟨?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := hr.le
      rw [Q.minimalPeriod_cornerPerm] at h1
      omega
    · have h1 := hr.pos i hi
      rwa [hpow] at h1
    · have h1 := hr.zero_left
      rwa [hinv] at h1
    · have h1 := hr.zero_right
      rwa [hpow] at h1
    · have h1 := hr.pos_enter
      rwa [hinv] at h1
    · have h1 := hr.ne
      rwa [hpow, hinv] at h1
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · rw [Q.minimalPeriod_cornerPerm]
      omega
    · rw [hpow]
      exact h2 i hi
    · rw [hinv]
      exact h3
    · rw [hpow]
      exact h4
    · rw [hinv]
      exact h5
    · rw [hpow, hinv]
      exact h6

/-! ### The other end of an edge -/

/-- The first corner at a port starts the boundary curve. -/
theorem localSide_localCorner_zero :
    ∀ (c : Bool) (j : Fin 3), localSide c (localCorner c j 0).1 (localCorner c j 0).2 = inl j := by
  decide

/-- Each of the last four corners at a port starts an arc which ends or starts at this port. -/
theorem exists_localSide_localCorner_succ :
    ∀ (c : Bool) (j : Fin 3) (i : Fin 4), ∃ l b,
      localSide c (localCorner c j i.succ).1 (localCorner c j i.succ).2 = inr (l, b) ∧
        l ≠ j + 1 := by
  decide

/-- The arc which starts at one of the last four corners at a port ends at another port. -/
theorem localPort_localCorner_succ_add_one_ne :
    ∀ (c : Bool) (j : Fin 3) (i : Fin 4),
      localPort c (localCorner c j i.succ).1 ((localCorner c j i.succ).2 + 1) ≠ j := by
  decide

/-- An arc from the port `l` to the port `l + 1` has an end at every port other than
`l + 2`. -/
theorem localPort_eq_or_of_localSide_eq_inr :
    ∀ (c : Bool) (t : Bool ⊕ Fin 3) (k l : Fin 3) (b : Bool), localSide c t k = inr (l, b) →
      ∀ j : Fin 3, l ≠ j + 1 → localPort c t k = j ∨ localPort c t (k + 1) = j := by
  decide

variable (Q) in
/-- The first corner of a pair of pants at a port starts the loop on the curve at this port. -/
theorem side_portCorner_zero (p : P) (j : Fin 3) :
    Q.side (Q.portCorner p j 0).1 (Q.portCorner p j 0).2 = inl (Q.curve p j) := by
  rw [side_eq]
  exact congrArg (Sum.map (Q.curve p) (Prod.mk p)) (localSide_localCorner_zero (Q.colour p) j)

variable (Q) in
/-- Each of the last four corners of a pair of pants at a port starts an arc of this pair of
pants which has an end at this port. -/
theorem exists_side_portCorner_succ (p : P) (j : Fin 3) (i : Fin 4) :
    ∃ l b, Q.side (Q.portCorner p j i.succ).1 (Q.portCorner p j i.succ).2 = inr (p, l, b) ∧
      l ≠ j + 1 := by
  obtain ⟨l, b, hl, hne⟩ := exists_localSide_localCorner_succ (Q.colour p) j i
  refine ⟨l, b, ?_, hne⟩
  rw [side_eq]
  exact congrArg (Sum.map (Q.curve p) (Prod.mk p)) hl

variable (Q) in
/-- The arc which starts at one of the last four corners of a pair of pants at a port ends on
another curve. -/
theorem vert_portCorner_succ_add_one_ne (p : P) (j : Fin 3) (i : Fin 4) :
    Q.vert (Q.portCorner p j i.succ).1 ((Q.portCorner p j i.succ).2 + 1) ≠ Q.curve p j := by
  rw [vert_eq]
  exact fun e => localPort_localCorner_succ_add_one_ne (Q.colour p) j i (Q.curve_injective rfl e).2

/-- A side which is an arc from the port `l` to the port `l + 1` of a pair of pants has an end
on the curve at every port of this pair of pants other than `l + 2`. -/
theorem vert_eq_or_of_side_eq_inr {f : P × (Bool ⊕ Fin 3)} {k l : Fin 3} {b : Bool} {r : P}
    (hs : Q.side f k = inr (r, l, b)) {j₀ : Fin 3} (hl : l ≠ j₀ + 1) :
    Q.vert f k = Q.curve r j₀ ∨ Q.vert f (k + 1) = Q.curve r j₀ := by
  rw [side_eq] at hs
  rcases hls : localSide (Q.colour f.1) f.2 k with j₁ | ⟨l', b'⟩
  · rw [hls] at hs
    exact absurd hs (by simp)
  · rw [hls, Sum.map_inr, inr.injEq, Prod.mk.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    rw [vert_eq, vert_eq]
    rcases localPort_eq_or_of_localSide_eq_inr _ _ _ _ _ hls j₀ hl with h1 | h1
    · exact Or.inl (congrArg _ h1)
    · exact Or.inr (congrArg _ h1)

variable (Q) in
/-- The partner of a side starts at the corner which follows the corner at the end of the
side. -/
theorem partner_eq_cornerPerm (f : P × (Bool ⊕ Fin 3)) (l : Fin 3) :
    partner Q.side f l = cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side (f, l + 1) := by
  rw [cornerPerm_apply]
  change partner Q.side f l = partner Q.side f (l + 1 + 2)
  rw [add_one_add_two]

variable (Q) in
/-- The corner permutation keeps the curve of a corner. -/
theorem vert_cornerPerm (q : (P × (Bool ⊕ Fin 3)) × Fin 3) :
    Q.vert (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side q).1
        (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side q).2 = Q.vert q.1 q.2 :=
  (Q.sameCycle_cornerPerm_iff.1 ⟨1, by rw [zpow_one]⟩).symm

/-- A corner on the curve of a vertex is one of the ten corners at this vertex. -/
theorem exists_vertexCorner_eq_of_vert_eq (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) {q : (P × (Bool ⊕ Fin 3)) × Fin 3}
    (hq : Q.vert q.1 q.2 = Q.curve p j) : ∃ i, Q.vertexCorner p j p' j' i = q := by
  obtain ⟨p₁, j₁, p₁', j₁', i, hp₁, hp₁', h₁, rfl⟩ := Q.exists_vertexCorner_eq q (Q.colour p)
  rw [vert_vertexCorner h₁] at hq
  obtain ⟨rfl, rfl⟩ := Q.curve_injective hp₁ hq
  obtain ⟨rfl, rfl⟩ := Q.curve_injective (hp₁'.trans hc.symm) (h₁.trans h.symm)
  exact ⟨i, rfl⟩

end PantsPattern

end Surface
