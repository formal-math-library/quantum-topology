/-
The front seams of the pairs of pants of the closed pants model as two-sided sets.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsRegions
import Canon.Lemmas.Surface.PuncturedSectors

/-!
# The seams of the pairs of pants

Let `T` be a triangulation of a surface by the pattern `Q` of pairs of pants
(`Surface.PantsPattern`).  A *front arc* of a pair of pants `p` joins the vertices on two of its
curves (`Surface.PuncturedIdealTriangulation.frontArc`).  This file makes such an arc, continued
a little through its two ends into the pairs of pants on the other sides of the two curves, a
two-sided set: a closed set `L` with an open neighbourhood `N` of its part in the pair of pants
with its collars and a function `σ`, continuous on `N`, which vanishes on `N` exactly at the
points of `L`.  At the first end of the arc, on the curve `c`, the continuation is half of a
given front arc of the other pair of pants `p'` at `c`; the set and the sign of the function in
the collar of `c` do not depend on which of the two arcs, that of `p` or that of `p'`, was
continued by the other.

The function is given sector by sector (`Surface.ClosedRealization.exists_sectorFunction`): in
the two triangles along the arc it is the barycentric coordinate opposite to the arc, up to
sign; in the sector of another corner at one of the two ends it is `1` minus the coordinate of
the corner, up to sign.  The signs are read off the five corners of a pair of pants at a port,
in their order around the port (`Surface.PantsPattern.localRank`).

## Main result

* `Surface.PuncturedIdealTriangulation.exists_seamWalls`: the seams as two-sided sets.
-/

open Set Topology Sum

noncomputable section

namespace Surface

namespace PantsPattern

open PuncturedIdealTriangulation (frontArc)

variable {P Γ : Type*}

/-! ### The corners at a port of one pair of pants -/

/-- The index of the front arc between the ports `a` and `b` of a pair of pants: the front arc
`j` goes from the port `j` to the port `j + 1`. -/
private def arcIdx (a b : Fin 3) : Fin 3 := if b = a + 1 then a else b

/-- The side of a seam on which a corner lies.  Around a port of a pair of pants of the colour
`col` the five corners are passed from one end of the boundary curve to the other; the front arc
from this port to the port `m` separates them into the corners before it and the corners after
it, and the value is `1` on the one side and `-1` on the other, the same side of the two ends of
the boundary curve in both colours. -/
private def localSign (col : Bool) (m : Fin 3) (t : Bool ⊕ Fin 3) (j : Fin 3) : ℤ :=
  if col = decide ((if col then (if m = localPort col t j + 1 then 4 else 3)
    else (if m = localPort col t j + 1 then 1 else 2)) ≤ localRank col t j) then 1 else -1

/-- The value of the seam function at the end of the side which starts at a corner: `0` when
this side is the seam. -/
private def localU (col : Bool) (m : Fin 3) (t : Bool ⊕ Fin 3) (j : Fin 3) : ℤ :=
  if localSide col t j = inr (arcIdx (localPort col t j) m, false) then 0 else localSign col m t j

/-- The value of the seam function at the start of the side which ends at a corner: `0` when
this side is the seam. -/
private def localW (col : Bool) (m : Fin 3) (t : Bool ⊕ Fin 3) (j : Fin 3) : ℤ :=
  if localSide col t (j + 2) = inr (arcIdx (localPort col t j) m, false) then 0
  else localSign col m t j

/-- The front arc between two ports does not depend on their order. -/
private theorem arcIdx_comm : ∀ i k : Fin 3, k ≠ i → arcIdx k i = arcIdx i k := by
  decide

/-- Across an arc of a pair of pants, the seam functions of the two corners at the same end of
the arc take the same value at its other end. -/
private theorem localU_eq_localW_of_localSide_eq :
    ∀ (col : Bool) (t t' : Bool ⊕ Fin 3) (a b m : Fin 3), (t, a) ≠ (t', b) →
      localSide col t a = localSide col t' b → m ≠ localPort col t a →
      localU col m t a = localW col m t' (b + 1) := by
  decide

/-- Across a boundary curve, the seam functions of the two corners at the same end of the
curve, in pairs of pants of different colours, take the same value at its other end. -/
private theorem localU_eq_localW_of_inl :
    ∀ (col : Bool) (t t' : Bool ⊕ Fin 3) (a b j j' m m' : Fin 3), localSide col t a = inl j →
      localSide (!col) t' b = inl j' → localU col m t a = localW (!col) m' t' (b + 1) := by
  decide

/-- The two ends of a side on the front arc between two ports lie at these ports. -/
private theorem localPort_of_localSide_eq_arc :
    ∀ (col : Bool) (t : Bool ⊕ Fin 3) (s i k : Fin 3), k ≠ i →
      localSide col t s = inr (arcIdx i k, false) →
      (localPort col t s = i ∧ localPort col t (s + 1) = k) ∨
        (localPort col t s = k ∧ localPort col t (s + 1) = i) := by
  decide

/-- The sign of the seam function next to the front arc from the port `i` to the port `k`, in a
triangle along it. -/
private def arcSign (t : Bool ⊕ Fin 3) (i k : Fin 3) : ℤ :=
  if t = inl false then (if k = i + 2 then 1 else -1) else (if k = i + 2 then -1 else 1)

/-- The seam functions of the two ends of a side on the seam arc which starts at the first end
of the seam. -/
private theorem local_full :
    ∀ (col : Bool) (t : Bool ⊕ Fin 3) (s i k : Fin 3), k ≠ i →
      localSide col t s = inr (arcIdx i k, false) → localPort col t s = i →
      localU col k t s = 0 ∧ localW col i t (s + 1) = 0 ∧
        localW col k t s = -localU col i t (s + 1) ∧ localW col k t s = arcSign t i k := by
  decide

/-- The seam functions of the two ends of a side on the seam arc which starts at the second
end of the seam. -/
private theorem local_full' :
    ∀ (col : Bool) (t : Bool ⊕ Fin 3) (s i k : Fin 3), k ≠ i →
      localSide col t s = inr (arcIdx i k, false) → localPort col t s = k →
      localU col i t s = 0 ∧ localW col k t (s + 1) = 0 ∧
        -localW col i t s = localU col k t (s + 1) ∧ -localW col i t s = arcSign t i k := by
  decide

/-- The two sides at a corner are not both on the seam. -/
private theorem localU_ne_or_localW_ne :
    ∀ (col : Bool) (m : Fin 3) (t : Bool ⊕ Fin 3) (j : Fin 3),
      localU col m t j ≠ 0 ∨ localW col m t j ≠ 0 := by
  decide

/-- The two values of the seam function of a corner are not of opposite signs. -/
private theorem localU_mul_localW_nonneg :
    ∀ (col : Bool) (m : Fin 3) (t : Bool ⊕ Fin 3) (j : Fin 3),
      0 ≤ localU col m t j * localW col m t j := by
  decide

/-- The seam function of a corner vanishes at the end of the side which starts there only
when this side is the seam. -/
private theorem localSide_of_localU_eq_zero :
    ∀ (col : Bool) (m : Fin 3) (t : Bool ⊕ Fin 3) (j : Fin 3), localU col m t j = 0 →
      localSide col t j = inr (arcIdx (localPort col t j) m, false) := by
  decide

/-- The seam function of a corner vanishes at the start of the side which ends there only
when this side is the seam. -/
private theorem localSide_of_localW_eq_zero :
    ∀ (col : Bool) (m : Fin 3) (t : Bool ⊕ Fin 3) (j : Fin 3), localW col m t j = 0 →
      localSide col t (j + 2) = inr (arcIdx (localPort col t j) m, false) := by
  decide

/-- The two ends of an arc of a pair of pants lie at different ports. -/
private theorem localPort_ne_of_localSide_eq_inr :
    ∀ (col : Bool) (t : Bool ⊕ Fin 3) (j : Fin 3) (z : Fin 3 × Bool),
      localSide col t j = inr z → localPort col t j ≠ localPort col t (j + 1) := by
  decide

/-! ### The corners at the two ends of a seam -/

/-- Two ports of a pair of pants lie on different curves. -/
private theorem curve_ne {Q : PantsPattern P Γ} {p : P} {i k : Fin 3} (hk : k ≠ i) :
    Q.curve p k ≠ Q.curve p i := fun h =>
  hk (Q.curve_injective rfl h).2

/-- Two Boolean values that both differ from a third are equal. -/
private theorem bool_eq_of_ne {a b c : Bool} (h1 : a ≠ b) (h2 : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

variable [DecidableEq Γ] (Q : PantsPattern P Γ) (p : P) (i k k' k'' : Fin 3)

/-- The end of the seam at which a corner lies: `1` at the first end, the vertex on the curve at
the port `i` of `p`, and `-1` at the second end, the vertex on the curve at the port `k`; `0`
for the other corners. -/
private def seamSgn (f : P × (Bool ⊕ Fin 3)) (j : Fin 3) : ℤ :=
  if Q.vert f j = Q.curve p i then 1 else if Q.vert f j = Q.curve p k then -1 else 0

/-- The port to which the seam goes from the vertex of a corner, in the pair of pants of the
corner: at the first end the seam is the front arc of `p` to the port `k` and the front arc of
the other pair of pants to its port `k'`, at the second end the front arc of `p` to the port `i`
and the front arc of the other pair of pants to its port `k''`. -/
private def seamFar (f : P × (Bool ⊕ Fin 3)) (j : Fin 3) : Fin 3 :=
  if Q.vert f j = Q.curve p i then (if Q.colour f.1 = Q.colour p then k else k')
  else (if Q.colour f.1 = Q.colour p then i else k'')

/-- The value of the seam function of a corner at the end of the side which starts there. -/
private def seamU (f : P × (Bool ⊕ Fin 3)) (j : Fin 3) : ℝ :=
  ((seamSgn Q p i k f j * localU (Q.colour f.1) (seamFar Q p i k k' k'' f j) f.2 j : ℤ) : ℝ)

/-- The value of the seam function of a corner at the start of the side which ends there. -/
private def seamW (f : P × (Bool ⊕ Fin 3)) (j : Fin 3) : ℝ :=
  ((seamSgn Q p i k f j * localW (Q.colour f.1) (seamFar Q p i k k' k'' f j) f.2 j : ℤ) : ℝ)

variable {Q p i k k' k''}

/-- The corners at the two ends of the seam. -/
private theorem seamSgn_ne_zero_iff {f : P × (Bool ⊕ Fin 3)} {j : Fin 3} :
    seamSgn Q p i k f j ≠ 0 ↔ Q.vert f j = Q.curve p i ∨ Q.vert f j = Q.curve p k := by
  unfold seamSgn
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

section Seam

variable {p' p'' : P} {i' i'' : Fin 3} (hk : k ≠ i) (hk' : k' ≠ i') (hk'' : k'' ≠ i'')
  (hcol' : Q.colour p' ≠ Q.colour p) (hc' : Q.curve p' i' = Q.curve p i)
  (hcol'' : Q.colour p'' ≠ Q.colour p) (hc'' : Q.curve p'' i'' = Q.curve p k)

include hk hk' hk'' hcol' hc' hcol'' hc'' in
/-- At a corner at one of the two ends, the seam goes to another port than that of the
corner. -/
private theorem seamFar_ne {f : P × (Bool ⊕ Fin 3)} {j : Fin 3} (h : seamSgn Q p i k f j ≠ 0) :
    seamFar Q p i k k' k'' f j ≠ localPort (Q.colour f.1) f.2 j := by
  rw [seamSgn_ne_zero_iff] at h
  have hv := Q.vert_eq f j
  unfold seamFar
  by_cases h1 : Q.vert f j = Q.curve p i
  · rw [if_pos h1]
    by_cases h2 : Q.colour f.1 = Q.colour p
    · rw [if_pos h2, (Q.curve_injective h2 (hv.symm.trans h1)).2]
      exact hk
    · rw [if_neg h2, (Q.curve_injective (bool_eq_of_ne h2 hcol')
        ((hv.symm.trans h1).trans hc'.symm)).2]
      exact hk'
  · rw [if_neg h1]
    have h1' := h.resolve_left h1
    by_cases h2 : Q.colour f.1 = Q.colour p
    · rw [if_pos h2, (Q.curve_injective h2 (hv.symm.trans h1')).2]
      exact hk.symm
    · rw [if_neg h2, (Q.curve_injective (bool_eq_of_ne h2 hcol'')
        ((hv.symm.trans h1').trans hc''.symm)).2]
      exact hk''

/-- The corners of the triangles of `p` at the two ends of the seam. -/
private theorem seam_of_fst_eq {t : Bool ⊕ Fin 3} {j : Fin 3}
    (h : seamSgn Q p i k (p, t) j ≠ 0) :
    (localPort (Q.colour p) t j = i ∧ seamSgn Q p i k (p, t) j = 1 ∧
        seamFar Q p i k k' k'' (p, t) j = k) ∨
      (localPort (Q.colour p) t j = k ∧ seamSgn Q p i k (p, t) j = -1 ∧
        seamFar Q p i k k' k'' (p, t) j = i) := by
  rw [seamSgn_ne_zero_iff] at h
  have hv := Q.vert_eq (p, t) j
  by_cases h1 : Q.vert (p, t) j = Q.curve p i
  · left
    refine ⟨(Q.curve_injective rfl (hv.symm.trans h1)).2, if_pos h1, ?_⟩
    rw [seamFar, if_pos h1, if_pos rfl]
  · right
    have h1' := h.resolve_left h1
    refine ⟨(Q.curve_injective rfl (hv.symm.trans h1')).2, ?_, ?_⟩
    · rw [seamSgn, if_neg h1, if_pos h1']
    · rw [seamFar, if_neg h1, if_pos rfl]

omit [DecidableEq Γ] in
/-- A side is the seam arc exactly when it is the front arc of `p` between the ports `i` and
`k`, read in the triangles of `p`. -/
private theorem side_eq_frontArc_iff {f : P × (Bool ⊕ Fin 3)} {s : Fin 3} :
    Q.side f s = frontArc p i k ↔
      f.1 = p ∧ localSide (Q.colour f.1) f.2 s = inr (arcIdx i k, false) := by
  rw [Q.side_eq]
  rcases localSide (Q.colour f.1) f.2 s with j | x
  · simp [frontArc]
  · simp [frontArc, arcIdx, Prod.ext_iff]

omit [DecidableEq Γ] in
/-- A triangle has at most one side on the seam arc. -/
private theorem eq_of_side_eq_frontArc {f : P × (Bool ⊕ Fin 3)} {s s' : Fin 3}
    (h : Q.side f s = frontArc p i k) (h' : Q.side f s' = frontArc p i k) : s = s' := by
  have h1 := (side_eq_frontArc_iff.1 h).2
  have h2 := (side_eq_frontArc_iff.1 h').2
  exact (Prod.mk.inj (localSide_injOn _ f.2 f.2 s s' rfl (h1.trans h2.symm))).2

/-- The value of the seam function of a corner at one of the two ends vanishes when its value
in the pair of pants of the corner does. -/
private theorem seamU_eq_zero_iff {f : P × (Bool ⊕ Fin 3)} {j : Fin 3}
    (h : seamSgn Q p i k f j ≠ 0) : seamU Q p i k k' k'' f j = 0 ↔
      localU (Q.colour f.1) (seamFar Q p i k k' k'' f j) f.2 j = 0 := by
  rw [seamU, Int.cast_eq_zero, mul_eq_zero, or_iff_right h]

/-- The value of the seam function of a corner at one of the two ends vanishes when its value
in the pair of pants of the corner does. -/
private theorem seamW_eq_zero_iff {f : P × (Bool ⊕ Fin 3)} {j : Fin 3}
    (h : seamSgn Q p i k f j ≠ 0) : seamW Q p i k k' k'' f j = 0 ↔
      localW (Q.colour f.1) (seamFar Q p i k k' k'' f j) f.2 j = 0 := by
  rw [seamW, Int.cast_eq_zero, mul_eq_zero, or_iff_right h]

/-- The two sides at a corner are not both on the seam. -/
private theorem seamU_ne_or_seamW_ne {f : P × (Bool ⊕ Fin 3)} {j : Fin 3}
    (h : seamSgn Q p i k f j ≠ 0) :
    seamU Q p i k k' k'' f j ≠ 0 ∨ seamW Q p i k k' k'' f j ≠ 0 := by
  rw [Ne, Ne, seamU_eq_zero_iff h, seamW_eq_zero_iff h]
  exact localU_ne_or_localW_ne _ _ _ _

/-- The two values of the seam function of a corner are not of opposite signs. -/
private theorem seamU_mul_seamW_nonneg (f : P × (Bool ⊕ Fin 3)) (j : Fin 3) :
    0 ≤ seamU Q p i k k' k'' f j * seamW Q p i k k' k'' f j := by
  have h := localU_mul_localW_nonneg (Q.colour f.1) (seamFar Q p i k k' k'' f j) f.2 j
  have h2 : (0 : ℤ) ≤ (seamSgn Q p i k f j *
      localU (Q.colour f.1) (seamFar Q p i k k' k'' f j) f.2 j) *
      (seamSgn Q p i k f j * localW (Q.colour f.1) (seamFar Q p i k k' k'' f j) f.2 j) := by
    nlinarith [mul_nonneg (mul_self_nonneg (seamSgn Q p i k f j)) h]
  rw [seamU, seamW, ← Int.cast_mul]
  exact_mod_cast h2

/-- A side on the seam which starts at a corner is an arc: its two ends are different
vertices. -/
private theorem vert_ne_of_seamU_eq_zero {f : P × (Bool ⊕ Fin 3)} {j : Fin 3}
    (h : seamSgn Q p i k f j ≠ 0) (hu : seamU Q p i k k' k'' f j = 0) :
    Q.vert f j ≠ Q.vert f (j + 1) := by
  rw [seamU_eq_zero_iff h] at hu
  have hp := localPort_ne_of_localSide_eq_inr _ _ _ _ (localSide_of_localU_eq_zero _ _ _ _ hu)
  rw [Q.vert_eq, Q.vert_eq]
  exact fun h' => hp (Q.curve_injective rfl h').2

/-- A side on the seam which ends at a corner is an arc: its two ends are different
vertices. -/
private theorem vert_ne_of_seamW_eq_zero {f : P × (Bool ⊕ Fin 3)} {j : Fin 3}
    (h : seamSgn Q p i k f j ≠ 0) (hw : seamW Q p i k k' k'' f j = 0) :
    Q.vert f (j + 2) ≠ Q.vert f j := by
  rw [seamW_eq_zero_iff h] at hw
  have hp := localPort_ne_of_localSide_eq_inr _ _ _ _ (localSide_of_localW_eq_zero _ _ _ _ hw)
  rw [fin_three_add_two_add_one'] at hp
  rw [Q.vert_eq, Q.vert_eq]
  exact fun h' => hp (Q.curve_injective rfl h').2

include hk in
/-- In a triangle of `p`, a side on the seam which starts at a corner is the seam arc. -/
private theorem side_eq_frontArc_of_seamU_eq_zero {t : Bool ⊕ Fin 3} {j : Fin 3}
    (h : seamSgn Q p i k (p, t) j ≠ 0) (hu : seamU Q p i k k' k'' (p, t) j = 0) :
    Q.side (p, t) j = frontArc p i k := by
  rw [seamU_eq_zero_iff h] at hu
  have hl := localSide_of_localU_eq_zero _ _ _ _ hu
  refine side_eq_frontArc_iff.2 ⟨rfl, ?_⟩
  rcases seam_of_fst_eq (k' := k') (k'' := k'') h with ⟨h0, -, h2⟩ | ⟨h0, -, h2⟩
  · rw [hl, h0, h2]
  · rw [hl, h0, h2, arcIdx_comm i k hk]

include hk in
/-- In a triangle of `p`, a side on the seam which ends at a corner is the seam arc. -/
private theorem side_eq_frontArc_of_seamW_eq_zero {t : Bool ⊕ Fin 3} {j : Fin 3}
    (h : seamSgn Q p i k (p, t) j ≠ 0) (hw : seamW Q p i k k' k'' (p, t) j = 0) :
    Q.side (p, t) (j + 2) = frontArc p i k := by
  rw [seamW_eq_zero_iff h] at hw
  have hl := localSide_of_localW_eq_zero _ _ _ _ hw
  refine side_eq_frontArc_iff.2 ⟨rfl, ?_⟩
  rcases seam_of_fst_eq (k' := k') (k'' := k'') h with ⟨h0, -, h2⟩ | ⟨h0, -, h2⟩
  · rw [hl, h0, h2]
  · rw [hl, h0, h2, arcIdx_comm i k hk]

include hk in
/-- The two ends of the seam arc in a triangle along it. -/
private theorem seam_full {f : P × (Bool ⊕ Fin 3)} {s : Fin 3}
    (h : Q.side f s = frontArc p i k) :
    seamSgn Q p i k f s ≠ 0 ∧ seamSgn Q p i k f (s + 1) ≠ 0 ∧
      seamU Q p i k k' k'' f s = 0 ∧ seamW Q p i k k' k'' f (s + 1) = 0 ∧
      seamW Q p i k k' k'' f s = seamU Q p i k k' k'' f (s + 1) ∧
      seamW Q p i k k' k'' f s = (arcSign f.2 i k : ℝ) := by
  obtain ⟨q, t⟩ := f
  obtain ⟨hq, hl⟩ := side_eq_frontArc_iff.1 h
  simp only at hq hl
  subst hq
  have hv0 := Q.vert_eq (q, t) s
  have hv1 := Q.vert_eq (q, t) (s + 1)
  simp only at hv0 hv1
  rcases localPort_of_localSide_eq_arc _ t s i k hk hl with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have e0 : Q.vert (q, t) s = Q.curve q i := by rw [hv0, h0]
    have e1 : Q.vert (q, t) (s + 1) = Q.curve q k := by rw [hv1, h1]
    have e1' : Q.vert (q, t) (s + 1) ≠ Q.curve q i := e1 ▸ curve_ne hk
    have s0 : seamSgn Q q i k (q, t) s = 1 := if_pos e0
    have s1 : seamSgn Q q i k (q, t) (s + 1) = -1 := by rw [seamSgn, if_neg e1', if_pos e1]
    have f0 : seamFar Q q i k k' k'' (q, t) s = k := by rw [seamFar, if_pos e0, if_pos rfl]
    have f1 : seamFar Q q i k k' k'' (q, t) (s + 1) = i := by
      rw [seamFar, if_neg e1', if_pos rfl]
    obtain ⟨a1, a2, a3, a4⟩ := local_full _ t s i k hk hl h0
    refine ⟨by rw [s0]; norm_num, by rw [s1]; norm_num, ?_, ?_, ?_, ?_⟩
    · rw [seamU, s0, f0]
      simp only [a1, mul_zero, Int.cast_zero]
    · rw [seamW, s1, f1]
      simp only [a2, mul_zero, Int.cast_zero]
    · rw [seamW, seamU, s0, s1, f0, f1]
      simp only [a3]
      push_cast
      ring
    · rw [seamW, s0, f0]
      simp only [a4, one_mul]
  · have e1 : Q.vert (q, t) (s + 1) = Q.curve q i := by rw [hv1, h1]
    have e0 : Q.vert (q, t) s = Q.curve q k := by rw [hv0, h0]
    have e0' : Q.vert (q, t) s ≠ Q.curve q i := e0 ▸ curve_ne hk
    have s1 : seamSgn Q q i k (q, t) (s + 1) = 1 := if_pos e1
    have s0 : seamSgn Q q i k (q, t) s = -1 := by rw [seamSgn, if_neg e0', if_pos e0]
    have f1 : seamFar Q q i k k' k'' (q, t) (s + 1) = k := by
      rw [seamFar, if_pos e1, if_pos rfl]
    have f0 : seamFar Q q i k k' k'' (q, t) s = i := by rw [seamFar, if_neg e0', if_pos rfl]
    obtain ⟨a1, a2, a3, a4⟩ := local_full' _ t s i k hk hl h0
    refine ⟨by rw [s0]; norm_num, by rw [s1]; norm_num, ?_, ?_, ?_, ?_⟩
    · rw [seamU, s0, f0]
      simp only [a1, mul_zero, Int.cast_zero]
    · rw [seamW, s1, f1]
      simp only [a2, mul_zero, Int.cast_zero]
    · rw [seamW, seamU, s0, s1, f0, f1]
      simp only [← a3]
      push_cast
      ring
    · rw [seamW, s0, f0]
      simp only [← a4]
      push_cast
      ring

/-- The sign next to the seam arc is not zero. -/
private theorem arcSign_ne_zero (t : Bool ⊕ Fin 3) (i k : Fin 3) : (arcSign t i k : ℝ) ≠ 0 := by
  unfold arcSign
  split_ifs <;> norm_num

include hk hk' hk'' hcol' hc' hcol'' hc'' in
/-- The seam functions of the corners on the two sides of a glued side agree. -/
private theorem seam_glue (f : P × (Bool ⊕ Fin 3)) (a : Fin 3) (g : P × (Bool ⊕ Fin 3))
    (b : Fin 3) (hne : (f, a) ≠ (g, b)) (hs : Q.side f a = Q.side g b) :
    (seamSgn Q p i k f a ≠ 0 ↔ seamSgn Q p i k g (b + 1) ≠ 0) ∧
      seamU Q p i k k' k'' f a = seamW Q p i k k' k'' g (b + 1) ∧
      (Q.side f a = frontArc p i k ↔ Q.side g b = frontArc p i k) := by
  have hv : Q.vert f a = Q.vert g (b + 1) :=
    vert_eq_of_cornerGlued (cornerGlued_of_side_eq Q.side hs hne)
  have hsgn : seamSgn Q p i k f a = seamSgn Q p i k g (b + 1) := by
    unfold seamSgn
    rw [hv]
  refine ⟨by rw [hsgn], ?_, by rw [hs]⟩
  by_cases h0 : seamSgn Q p i k g (b + 1) = 0
  · rw [seamU, seamW, hsgn, h0, zero_mul, zero_mul]
  · have h0' : seamSgn Q p i k f a ≠ 0 := hsgn ▸ h0
    have key : localU (Q.colour f.1) (seamFar Q p i k k' k'' f a) f.2 a =
        localW (Q.colour g.1) (seamFar Q p i k k' k'' g (b + 1)) g.2 (b + 1) := by
      obtain ⟨q, t⟩ := f
      obtain ⟨q', t'⟩ := g
      rcases side_eq_side_iff.1 hs with ⟨j, j', h1, h2, h3⟩ | ⟨h1, z, h2, h3⟩
      · -- a curve: the two triangles lie in pairs of pants of different colours
        simp only at h1 h2 h3 ⊢
        have hcol : Q.colour q' = !Q.colour q := by
          by_contra hcon
          have hcc : Q.colour q = Q.colour q' := by
            cases hq : Q.colour q <;> cases hq' : Q.colour q' <;> simp_all
          obtain ⟨rfl, rfl⟩ := Q.curve_injective hcc h3
          have h4 := localSide_injOn _ t t' a b
            ((isRight_of_localSide_eq_inl _ _ _ _ h1).trans
              (isRight_of_localSide_eq_inl _ _ _ _ h2).symm) (h1.trans h2.symm)
          rw [Prod.mk.injEq] at h4
          exact hne (by rw [h4.1, h4.2])
        rw [hcol]
        exact localU_eq_localW_of_inl _ _ _ _ _ j j' _ _ h1 (by rw [← hcol]; exact h2)
      · simp only at h1 h2 h3 ⊢
        subst h1
        have hne' : (t, a) ≠ (t', b) := fun h4 => by
          rw [Prod.mk.injEq] at h4
          exact hne (by rw [h4.1, h4.2])
        have hfar : seamFar Q p i k k' k'' (q, t) a = seamFar Q p i k k' k'' (q, t') (b + 1) := by
          unfold seamFar
          rw [hv]
        rw [← hfar]
        exact localU_eq_localW_of_localSide_eq _ _ _ _ _ _ hne' (h2.trans h3.symm)
          (seamFar_ne hk hk' hk'' hcol' hc' hcol'' hc'' h0')
    rw [seamU, seamW, hsgn, key]

end Seam

/-- In the collar of the curve at the first end, the seam of `p` continued by the front arc of
`p'` and the seam of `p'` continued by the front arc of `p` have the same corners, with the same
seam functions. -/
private theorem seam_agree {p' : P} {i' : Fin 3} (hcol' : Q.colour p' ≠ Q.colour p)
    (hc' : Q.curve p' i' = Q.curve p i) {f : P × (Bool ⊕ Fin 3)} {j : Fin 3}
    (h : Q.vert f j = Q.curve p i) (k₁ k₂ : Fin 3) :
    seamSgn Q p i k f j ≠ 0 ∧ seamSgn Q p' i' k' f j ≠ 0 ∧
      seamU Q p i k k' k₁ f j = seamU Q p' i' k' k k₂ f j ∧
      seamW Q p i k k' k₁ f j = seamW Q p' i' k' k k₂ f j := by
  have h' : Q.vert f j = Q.curve p' i' := h.trans hc'.symm
  have s1 : seamSgn Q p i k f j = 1 := if_pos h
  have s2 : seamSgn Q p' i' k' f j = 1 := if_pos h'
  have hfar : seamFar Q p i k k' k₁ f j = seamFar Q p' i' k' k k₂ f j := by
    rw [seamFar, seamFar, if_pos h, if_pos h']
    by_cases h2 : Q.colour f.1 = Q.colour p
    · rw [if_pos h2, if_neg fun h3 => hcol' (h3.symm.trans h2)]
    · rw [if_neg h2, if_pos (bool_eq_of_ne h2 hcol')]
  refine ⟨by rw [s1]; norm_num, by rw [s2]; norm_num, ?_, ?_⟩
  · rw [seamU, seamU, s1, s2, hfar]
  · rw [seamW, seamW, s1, s2, hfar]

end PantsPattern

namespace PuncturedIdealTriangulation

open PantsPattern

variable {P Γ : Type*} {S : Type*} [TopologicalSpace S] {V : Set S}

/-- The three barycentric coordinates of a point of the closed triangle, at `j`, `j + 1` and `j +
2`, add up to `1`. -/
private theorem coord_sum (x : stdSimplex ℝ (Fin 3)) (j : Fin 3) :
    (x : Fin 3 → ℝ) j + (x : Fin 3 → ℝ) (j + 1) + (x : Fin 3 → ℝ) (j + 2) = 1 := by
  rw [← sum_fin_three]
  exact x.2.2

/-- In `Fin 3`, `j + 2 + 2 = j + 1`. -/
private theorem add_two_add_two (j : Fin 3) : j + 2 + 2 = j + 1 := by
  fin_cases j <;> rfl

/-- In `Fin 3`, `j + 1 + 1 = j + 2`. -/
private theorem add_one_add_one (j : Fin 3) : j + 1 + 1 = j + 2 := by
  fin_cases j <;> rfl

/-- In `Fin 3`, `j + 1` is different from `j`. -/
private theorem add_one_ne (j : Fin 3) : j + 1 ≠ j := by
  fin_cases j <;> decide

variable [DecidableEq Γ]
  (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
  (Q : PantsPattern P Γ) (hT : T.side = Q.side) {μ : Γ → S → ℝ}
  (hμ : ∀ c f x, μ c (T.faceMap f x) = ∑ k, if Q.vert f k = c then (x : Fin 3 → ℝ) k else 0)

/-! ### The masses at the vertices -/

include hμ in
/-- The mass at the vertex of a corner is at least the coordinate of the corner. -/
private theorem le_mass (f : P × (Bool ⊕ Fin 3)) (j : Fin 3) (x : stdSimplex ℝ (Fin 3)) :
    (x : Fin 3 → ℝ) j ≤ μ (Q.vert f j) (T.faceMap f x) := by
  rw [hμ]
  have h := Finset.single_le_sum
    (f := fun l => if Q.vert f l = Q.vert f j then (x : Fin 3 → ℝ) l else 0)
    (fun l _ => by
      split_ifs
      · exact x.2.1 l
      · exact le_rfl) (Finset.mem_univ j)
  simpa using h

include hμ in
/-- At the midpoint of an arc no mass is greater than `1 / 2`. -/
private theorem mass_le_half {f : P × (Bool ⊕ Fin 3)} {j : Fin 3} {x : stdSimplex ℝ (Fin 3)}
    (hx : (x : Fin 3 → ℝ) (j + 2) = 0) (hj : (x : Fin 3 → ℝ) j = 1 / 2)
    (hne : Q.vert f j ≠ Q.vert f (j + 1)) (v : Γ) : μ v (T.faceMap f x) ≤ 1 / 2 := by
  have h1 : (x : Fin 3 → ℝ) (j + 1) = 1 / 2 := by
    have := coord_sum x j
    linarith
  rw [hμ, sum_fin_three _ j, hx, hj, h1]
  by_cases ha : Q.vert f j = v
  · rw [if_pos ha, if_neg (fun hb => hne (ha.trans hb.symm))]
    split_ifs <;> norm_num
  · rw [if_neg ha]
    split_ifs <;> norm_num

include hμ in
/-- A corner with the coordinate at least `1 / 2` at a point of the collar of a curve lies on the
curve. -/
private theorem vert_eq_of_half_le {f : P × (Bool ⊕ Fin 3)} {j : Fin 3}
    {x : stdSimplex ℝ (Fin 3)} {c : Γ} (hx : 1 / 2 ≤ (x : Fin 3 → ℝ) j)
    (hz : 1 / 2 < μ c (T.faceMap f x)) : Q.vert f j = c := by
  by_contra hne
  have h1 := le_mass T Q hμ f j x
  have h2 := T.add_le_one_of_mass hμ hne (T.faceMap f x)
  linarith

/-! ### One seam -/

/-- The set `L`, its neighbourhood `N` and the function `σ` of a seam, given in the
triangles. -/
private structure IsSeamWall (p : P) (i k k' k'' : Fin 3) (L N : Set S) (σ : S → ℝ) : Prop where
  isClosed : IsClosed L
  isOpen : IsOpen N
  continuousOn : ContinuousOn σ N
  eq_zero_iff : ∀ z ∈ N, σ z = 0 ↔ z ∈ L
  mem_iff : ∀ f (x : stdSimplex ℝ (Fin 3)), T.faceMap f x ∈ L ↔
    ∃ j, seamSgn Q p i k f j ≠ 0 ∧ 1 / 2 ≤ (x : Fin 3 → ℝ) j ∧
      (seamU Q p i k k' k'' f j = 0 ∨ (x : Fin 3 → ℝ) (j + 1) = 0) ∧
      (seamW Q p i k k' k'' f j = 0 ∨ (x : Fin 3 → ℝ) (j + 2) = 0)
  mem_nhd_iff : ∀ f (x : stdSimplex ℝ (Fin 3)), T.faceMap f x ∈ N ↔
    (∃ j, seamSgn Q p i k f j ≠ 0 ∧ 1 / 2 < (x : Fin 3 → ℝ) j) ∨
      ∃ s, Q.side f s = frontArc p i k ∧ (x : Fin 3 → ℝ) (s + 2) < 1 / 2
  apply_of_sgn : ∀ f j (x : stdSimplex ℝ (Fin 3)), seamSgn Q p i k f j ≠ 0 →
    1 / 2 < (x : Fin 3 → ℝ) j → σ (T.faceMap f x) =
      seamU Q p i k k' k'' f j * (x : Fin 3 → ℝ) (j + 1) +
        seamW Q p i k k' k'' f j * (x : Fin 3 → ℝ) (j + 2)
  apply_of_side : ∀ f s (x : stdSimplex ℝ (Fin 3)), Q.side f s = frontArc p i k →
    (x : Fin 3 → ℝ) (s + 2) < 1 / 2 →
    σ (T.faceMap f x) = seamW Q p i k k' k'' f s * (x : Fin 3 → ℝ) (s + 2)

include hT in
/-- The seam of given data exists. -/
private theorem exists_isSeamWall {p p' p'' : P} {i k i' k' i'' k'' : Fin 3} (hk : k ≠ i)
    (hk' : k' ≠ i') (hk'' : k'' ≠ i'') (hcol' : Q.colour p' ≠ Q.colour p)
    (hc' : Q.curve p' i' = Q.curve p i) (hcol'' : Q.colour p'' ≠ Q.colour p)
    (hc'' : Q.curve p'' i'' = Q.curve p k) :
    ∃ (L N : Set S) (σ : S → ℝ), IsSeamWall T Q p i k k' k'' L N σ := by
  obtain ⟨L, N, σ, hLc, hNo, hσc, hz, hL, hN, hσ1, hσ2⟩ :=
    ClosedRealization.exists_sectorFunction (side := T.side)
      (fun f j => seamSgn Q p i k f j ≠ 0) (fun f s => Q.side f s = frontArc p i k)
      (seamU Q p i k k' k'') (seamW Q p i k k' k'')
      (by
        rw [hT]
        exact fun f a g b hne hs => seam_glue hk hk' hk'' hcol' hc' hcol'' hc'' f a g b hne hs)
      (fun f j => seamU_mul_seamW_nonneg f j)
      (fun f s h => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := seam_full (k' := k') (k'' := k'') hk h
        exact ⟨h1, h2, h3, h4, h5, h6 ▸ arcSign_ne_zero _ _ _⟩)
      (fun f s s' h h' => eq_of_side_eq_frontArc h h')
  have hsymm : ∀ f (x : stdSimplex ℝ (Fin 3)),
      T.toHomeomorph.symm (T.faceMap f x) = ClosedRealization.mk T.side f x := fun f x => by
    rw [faceMap, Homeomorph.symm_apply_apply]
  refine ⟨T.toHomeomorph.symm ⁻¹' L, T.toHomeomorph.symm ⁻¹' N,
    fun z => σ (T.toHomeomorph.symm z), hLc.preimage T.toHomeomorph.symm.continuous,
    hNo.preimage T.toHomeomorph.symm.continuous,
    hσc.comp T.toHomeomorph.symm.continuous.continuousOn fun z hz => hz,
    fun z hz' => hz _ hz', fun f x => ?_, fun f x => ?_, fun f j x hj hx => ?_,
    fun f s x hs hx => ?_⟩
  · rw [mem_preimage, hsymm]
    exact hL f x
  · rw [mem_preimage, hsymm]
    exact hN f x
  · rw [hsymm]
    exact hσ1 f j x hj hx
  · rw [hsymm]
    exact hσ2 f s x hs hx

section Wall

variable {T Q} {p : P} {i k k' k'' : Fin 3} {L N : Set S} {σ : S → ℝ}

include hμ in
/-- A point of the seam set lies in the neighbourhood, unless it is the midpoint of a front arc
of another pair of pants, at which no mass is greater than `1 / 2`. -/
private theorem IsSeamWall.mem_or (h : IsSeamWall T Q p i k k' k'' L N σ) (hk : k ≠ i)
    (f : P × (Bool ⊕ Fin 3)) (x : stdSimplex ℝ (Fin 3)) (hL : T.faceMap f x ∈ L) :
    T.faceMap f x ∈ N ∨ (f.1 ≠ p ∧ ∀ v, μ v (T.faceMap f x) ≤ 1 / 2) := by
  obtain ⟨j, hj, hx, hu, hw⟩ := (h.mem_iff f x).1 hL
  rcases hx.lt_or_eq with hx | hx
  · exact Or.inl ((h.mem_nhd_iff f x).2 (Or.inl ⟨j, hj, hx⟩))
  · have hsum := coord_sum x j
    rcases seamU_ne_or_seamW_ne (k' := k') (k'' := k'') hj with hU | hW
    · have h1 := hu.resolve_left hU
      have hW0 : seamW Q p i k k' k'' f j = 0 := hw.resolve_right fun h2 => by linarith
      by_cases hf : f.1 = p
      · left
        obtain ⟨q, t⟩ := f
        simp only at hf
        subst hf
        exact (h.mem_nhd_iff _ x).2 (Or.inr ⟨j + 2,
          side_eq_frontArc_of_seamW_eq_zero hk hj hW0, by rw [add_two_add_two, h1]; norm_num⟩)
      · right
        refine ⟨hf, fun v => mass_le_half T Q hμ (j := j + 2) (by rw [add_two_add_two]; exact h1)
          (by linarith) ?_ v⟩
        rw [fin_three_add_two_add_one']
        exact vert_ne_of_seamW_eq_zero hj hW0
    · have h2 := hw.resolve_left hW
      have hU0 : seamU Q p i k k' k'' f j = 0 := hu.resolve_right fun h1 => by linarith
      by_cases hf : f.1 = p
      · left
        obtain ⟨q, t⟩ := f
        simp only at hf
        subst hf
        exact (h.mem_nhd_iff _ x).2 (Or.inr ⟨j,
          side_eq_frontArc_of_seamU_eq_zero hk hj hU0, by rw [h2]; norm_num⟩)
      · right
        exact ⟨hf, fun v => mass_le_half T Q hμ h2 hx.symm (vert_ne_of_seamU_eq_zero hj hU0) v⟩

include hμ in
/-- The part of the seam set in the pair of pants with its collars lies in the neighbourhood. -/
private theorem IsSeamWall.inter_pantsCollar_subset (h : IsSeamWall T Q p i k k' k'' L N σ)
    (hk : k ≠ i) : L ∩ T.pantsCollar Q μ p ⊆ N := by
  rintro z ⟨hzL, hzY⟩
  rcases hzY with ⟨⟨t, x, rfl⟩, -⟩ | hzc
  · rcases h.mem_or hμ hk (p, t) x hzL with h1 | ⟨h1, -⟩
    · exact h1
    · exact absurd rfl h1
  · obtain ⟨j', hj'⟩ := mem_iUnion.1 hzc
    obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    rcases h.mem_or hμ hk f x hzL with h1 | ⟨-, h1⟩
    · exact h1
    · exact absurd hj' (not_lt.2 (h1 _))

/-- In the triangles of `p`, off the vertices, the seam set is the seam arc. -/
private theorem IsSeamWall.faceMap_mem_iff (h : IsSeamWall T Q p i k k' k'' L N σ) (hk : k ≠ i)
    (t : Bool ⊕ Fin 3) (x : stdSimplex ℝ (Fin 3)) (hx : ∀ l, (x : Fin 3 → ℝ) l ≠ 1) :
    T.faceMap (p, t) x ∈ L ↔
      ∃ l, Q.side (p, t) l = frontArc p i k ∧ (x : Fin 3 → ℝ) (l + 2) = 0 := by
  rw [h.mem_iff]
  constructor
  · rintro ⟨j, hj, -, hu, hw⟩
    have hsum := coord_sum x j
    by_cases hU0 : seamU Q p i k k' k'' (p, t) j = 0
    · by_cases hW0 : seamW Q p i k k' k'' (p, t) j = 0
      · exact absurd hW0 ((seamU_ne_or_seamW_ne hj).resolve_left fun h' => h' hU0)
      · exact ⟨j, side_eq_frontArc_of_seamU_eq_zero hk hj hU0, hw.resolve_left hW0⟩
    · have h1 := hu.resolve_left hU0
      by_cases hW0 : seamW Q p i k k' k'' (p, t) j = 0
      · exact ⟨j + 2, side_eq_frontArc_of_seamW_eq_zero hk hj hW0,
          by rw [add_two_add_two]; exact h1⟩
      · have h2 := hw.resolve_left hW0
        exact absurd (by linarith) (hx j)
  · rintro ⟨l, hl, hxl⟩
    obtain ⟨h1, h2, h3, h4, -, -⟩ := seam_full (k' := k') (k'' := k'') hk hl
    have hsum := coord_sum x l
    by_cases hc : 1 / 2 ≤ (x : Fin 3 → ℝ) l
    · exact ⟨l, h1, hc, Or.inl h3, Or.inr hxl⟩
    · exact ⟨l + 1, h2, by linarith, Or.inr (by rw [add_one_add_one]; exact hxl), Or.inl h4⟩

/-- The sign of the seam function next to the seam arc, in the front triangle of `p`. -/
private theorem IsSeamWall.apply_front (h : IsSeamWall T Q p i k k' k'' L N σ) (hk : k ≠ i)
    {l : Fin 3} (x : stdSimplex ℝ (Fin 3)) (hl : Q.side (p, inl false) l = frontArc p i k)
    (hx : (x : Fin 3 → ℝ) (l + 2) < 1 / 2) :
    if k = i + 2 then 0 ≤ σ (T.faceMap (p, inl false) x)
    else σ (T.faceMap (p, inl false) x) ≤ 0 := by
  have h0 : 0 ≤ (x : Fin 3 → ℝ) (l + 2) := x.2.1 _
  rw [h.apply_of_side _ l x hl hx, (seam_full (k' := k') (k'' := k'') hk hl).2.2.2.2.2]
  simp only [arcSign, if_true]
  split_ifs
  · rw [Int.cast_one, one_mul]
    exact h0
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul]
    exact neg_nonpos.2 h0

/-- The sign of the seam function next to the seam arc, in the hole triangle of `p` along
it. -/
private theorem IsSeamWall.apply_hole (h : IsSeamWall T Q p i k k' k'' L N σ) (hk : k ≠ i)
    {j l : Fin 3} (x : stdSimplex ℝ (Fin 3)) (hl : Q.side (p, inr j) l = frontArc p i k)
    (hx : (x : Fin 3 → ℝ) (l + 2) < 1 / 2) :
    if k = i + 2 then σ (T.faceMap (p, inr j) x) ≤ 0
    else 0 ≤ σ (T.faceMap (p, inr j) x) := by
  have h0 : 0 ≤ (x : Fin 3 → ℝ) (l + 2) := x.2.1 _
  rw [h.apply_of_side _ l x hl hx, (seam_full (k' := k') (k'' := k'') hk hl).2.2.2.2.2]
  simp only [arcSign, reduceCtorEq, if_false]
  split_ifs
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul]
    exact neg_nonpos.2 h0
  · rw [Int.cast_one, one_mul]
    exact h0

include hμ in
/-- The seam set stays away from the collars of the curves which are not at its two ends. -/
private theorem IsSeamWall.disjoint (h : IsSeamWall T Q p i k k' k'' L N σ) {d : Γ}
    (hd : d ≠ Q.curve p i) (hd' : d ≠ Q.curve p k) : Disjoint L {z | 1 / 2 < μ d z} := by
  refine Set.disjoint_left.2 fun z hzL hzd => ?_
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
  obtain ⟨j, hj, hxj, -, -⟩ := (h.mem_iff f x).1 hzL
  have h1 := le_mass T Q hμ f j x
  have hne : d ≠ Q.vert f j := by
    rcases seamSgn_ne_zero_iff.1 hj with h2 | h2 <;> rw [h2] <;> assumption
  have h2 := T.add_le_one_of_mass hμ hne (T.faceMap f x)
  have h3 : 1 / 2 < μ d (T.faceMap f x) := hzd
  linarith

variable {p' : P} {i' k₁ k₂ : Fin 3} {L' N' : Set S} {σ' : S → ℝ}

include hμ in
/-- In the collar of the curve at the first end, the seam set of `p` continued by the front arc
of `p'` lies in the seam set of `p'` continued by the front arc of `p`. -/
private theorem IsSeamWall.mem_of_mem (h : IsSeamWall T Q p i k k' k₁ L N σ)
    (h' : IsSeamWall T Q p' i' k' k k₂ L' N' σ') (hcol' : Q.colour p' ≠ Q.colour p)
    (hc' : Q.curve p' i' = Q.curve p i) {z : S} (hz : 1 / 2 < μ (Q.curve p i) z)
    (hL : z ∈ L) : z ∈ L' := by
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
  obtain ⟨j, -, hxj, hu, hw⟩ := (h.mem_iff f x).1 hL
  obtain ⟨-, s2, eU, eW⟩ := seam_agree (k := k) (k' := k') hcol' hc'
    (vert_eq_of_half_le T Q hμ hxj hz) k₁ k₂
  exact (h'.mem_iff f x).2 ⟨j, s2, hxj, eU ▸ hu, eW ▸ hw⟩

include hμ in
/-- In the sector of a corner in the collar of the curve at the first end, the two seam
functions agree. -/
private theorem IsSeamWall.apply_eq_apply (h : IsSeamWall T Q p i k k' k₁ L N σ)
    (h' : IsSeamWall T Q p' i' k' k k₂ L' N' σ') (hcol' : Q.colour p' ≠ Q.colour p)
    (hc' : Q.curve p' i' = Q.curve p i) {f : P × (Bool ⊕ Fin 3)} {j : Fin 3}
    {x : stdSimplex ℝ (Fin 3)} (hxj : 1 / 2 < (x : Fin 3 → ℝ) j)
    (hz : 1 / 2 < μ (Q.curve p i) (T.faceMap f x)) :
    σ (T.faceMap f x) = σ' (T.faceMap f x) := by
  obtain ⟨s1, s2, eU, eW⟩ := seam_agree (k := k) (k' := k') hcol' hc'
    (vert_eq_of_half_le T Q hμ hxj.le hz) k₁ k₂
  rw [h.apply_of_sgn f j x s1 hxj, h'.apply_of_sgn f j x s2 hxj, eU, eW]

end Wall

/-! ### The seams -/

include hT hμ in
/-- **(M-SEAM)** For a front arc `e` of `p` from the port `i` (on the curve `c`) to the port
`k`, and a front arc of the other pair of pants `p'` at `c`, from its port `i'` to its port
`k'`: a closed set `L`, which in the pair of pants `p` with its collars is `e` continued a
little through its two ends (at `c` along the given arc of `p'`), with a neighbourhood `N` of
this part and a function `σ` on `N` which vanishes exactly on `L`. -/
theorem exists_seamWalls :
    ∃ (L N : P × Fin 3 × Fin 3 → P × Fin 3 × Fin 3 → Set S)
      (σ : P × Fin 3 × Fin 3 → P × Fin 3 × Fin 3 → S → ℝ),
      ∀ (p p' : P) (i k i' k' : Fin 3), k ≠ i → k' ≠ i' → Q.colour p' ≠ Q.colour p →
        Q.curve p' i' = Q.curve p i →
        IsClosed (L (p, i, k) (p', i', k')) ∧ IsOpen (N (p, i, k) (p', i', k')) ∧
        ContinuousOn (σ (p, i, k) (p', i', k')) (N (p, i, k) (p', i', k')) ∧
        (∀ z ∈ N (p, i, k) (p', i', k'),
          σ (p, i, k) (p', i', k') z = 0 ↔ z ∈ L (p, i, k) (p', i', k')) ∧
        L (p, i, k) (p', i', k') ∩ T.pantsCollar Q μ p ⊆ N (p, i, k) (p', i', k') ∧
        -- in the triangles of `p`, off the vertices, `L` is the front arc
        (∀ (f : Bool ⊕ Fin 3) (x : stdSimplex ℝ (Fin 3)), (∀ l, (x : Fin 3 → ℝ) l ≠ 1) →
          (T.faceMap (p, f) x ∈ L (p, i, k) (p', i', k') ↔
            ∃ l, Q.side (p, f) l = frontArc p i k ∧ (x : Fin 3 → ℝ) (l + 2) = 0)) ∧
        -- the sign of `σ` next to the front arc: positive in the front triangle exactly when
        -- the arc arrives at the port `i`
        (∀ (l : Fin 3) (x : stdSimplex ℝ (Fin 3)), Q.side (p, .inl false) l = frontArc p i k →
          T.faceMap (p, .inl false) x ∈ N (p, i, k) (p', i', k') →
          (x : Fin 3 → ℝ) (l + 2) < 1 / 2 →
          if k = i + 2 then 0 ≤ σ (p, i, k) (p', i', k') (T.faceMap (p, .inl false) x)
          else σ (p, i, k) (p', i', k') (T.faceMap (p, .inl false) x) ≤ 0) ∧
        (∀ (j l : Fin 3) (x : stdSimplex ℝ (Fin 3)), Q.side (p, .inr j) l = frontArc p i k →
          T.faceMap (p, .inr j) x ∈ N (p, i, k) (p', i', k') →
          (x : Fin 3 → ℝ) (l + 2) < 1 / 2 →
          if k = i + 2 then σ (p, i, k) (p', i', k') (T.faceMap (p, .inr j) x) ≤ 0
          else 0 ≤ σ (p, i, k) (p', i', k') (T.faceMap (p, .inr j) x)) ∧
        -- `L` stays away from the other curves
        (∀ d, d ≠ Q.curve p i → d ≠ Q.curve p k →
          Disjoint (L (p, i, k) (p', i', k')) {z | 1 / 2 < μ d z}) ∧
        -- in the collar of `c` the two sets built from the same two arcs agree, with their sides
        L (p, i, k) (p', i', k') ∩ {z | 1 / 2 < μ (Q.curve p i) z} =
          L (p', i', k') (p, i, k) ∩ {z | 1 / 2 < μ (Q.curve p i) z} ∧
        ∀ z ∈ N (p, i, k) (p', i', k') ∩ N (p', i', k') (p, i, k), 1 / 2 < μ (Q.curve p i) z →
          (σ (p, i, k) (p', i', k') z < 0 ↔ σ (p', i', k') (p, i, k) z < 0) := by
  classical
  -- the pair of pants on the other side of the curve at a port
  choose P2 I2 hP2 hI2 using fun (p : P) (j : Fin 3) =>
    Q.exists_curve_eq (Q.curve p j) (!Q.colour p)
  have key : ∀ a b : P × Fin 3 × Fin 3, ∃ (L N : Set S) (σ : S → ℝ),
      a.2.2 ≠ a.2.1 → b.2.2 ≠ b.2.1 → Q.colour b.1 ≠ Q.colour a.1 →
      Q.curve b.1 b.2.1 = Q.curve a.1 a.2.1 →
      IsSeamWall T Q a.1 a.2.1 a.2.2 b.2.2 (I2 a.1 a.2.2 + 1) L N σ := by
    intro a b
    by_cases hab : a.2.2 ≠ a.2.1 ∧ b.2.2 ≠ b.2.1 ∧ Q.colour b.1 ≠ Q.colour a.1 ∧
        Q.curve b.1 b.2.1 = Q.curve a.1 a.2.1
    · obtain ⟨h1, h2, h3, h4⟩ := hab
      obtain ⟨L, N, σ, h⟩ := exists_isSeamWall T Q hT h1 h2 (add_one_ne (I2 a.1 a.2.2)) h3 h4
        (p'' := P2 a.1 a.2.2) (by rw [hP2]; cases Q.colour a.1 <;> simp) (hI2 a.1 a.2.2)
      exact ⟨L, N, σ, fun _ _ _ _ => h⟩
    · exact ⟨∅, ∅, 0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hab⟩
  choose L N σ h using key
  refine ⟨L, N, σ, fun p p' i k i' k' hk hk' hcol hc => ?_⟩
  have h₁ := h (p, i, k) (p', i', k') hk hk' hcol hc
  have h₂ := h (p', i', k') (p, i, k) hk' hk hcol.symm hc.symm
  refine ⟨h₁.isClosed, h₁.isOpen, h₁.continuousOn, h₁.eq_zero_iff,
    h₁.inter_pantsCollar_subset hμ hk, fun f x hx => h₁.faceMap_mem_iff hk f x hx,
    fun l x hl _ hx => h₁.apply_front hk x hl hx, fun j l x hl _ hx => h₁.apply_hole hk x hl hx,
    fun d hd hd' => h₁.disjoint hμ hd hd', ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hzL, hz⟩
      exact ⟨h₁.mem_of_mem hμ h₂ hcol hc hz hzL, hz⟩
    · rintro ⟨hzL, hz⟩
      exact ⟨h₂.mem_of_mem hμ h₁ hcol.symm hc.symm (hc ▸ hz) hzL, hz⟩
  · rintro z ⟨hz1, hz2⟩ hz
    obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    have heq : σ (p, i, k) (p', i', k') (T.faceMap f x) =
        σ (p', i', k') (p, i, k) (T.faceMap f x) := by
      rcases (h₁.mem_nhd_iff f x).1 hz1 with ⟨j, -, hxj⟩ | ⟨s, hs, -⟩
      · exact h₁.apply_eq_apply hμ h₂ hcol hc hxj hz
      · rcases (h₂.mem_nhd_iff f x).1 hz2 with ⟨j, -, hxj⟩ | ⟨s', hs', -⟩
        · exact (h₂.apply_eq_apply hμ h₁ hcol.symm hc.symm hxj (hc ▸ hz)).symm
        · have e1 := (side_eq_frontArc_iff.1 hs).1
          have e2 := (side_eq_frontArc_iff.1 hs').1
          exact absurd (congrArg Q.colour (e2.symm.trans e1)) hcol
    rw [heq]

end PuncturedIdealTriangulation

end Surface
