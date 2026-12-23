import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Fan
import Mathlib.Tactic.Module

/-!
# The triangles of the blocks in the plane

The triangles from the centres of the blocks to the segments of their rims are placed in the
plane: a point has one set of weights on them, and they cover the square.

## Main definitions

* `Canon.RunTube.planePoint`: the point of a numbered vertex of the plane.
* `Canon.RunTube.triangleVertices`: the vertices of a triangle.

## Main results

* `Canon.RunTube.planeWeight_eq`, `Canon.RunTube.exists_planeWeight`.
-/

noncomputable section

open Finset

namespace Canon.RunTube

open PLDisc (IsWeight)

variable {R : List Run}

/-- The centre of a block. -/
def centrePoint (B : Block) : ℝ × ℝ :=
  ((((B.1 : ℤ) : ℝ) + B.2.1) / 2, (((B.2.2.1 : ℤ) : ℝ) + B.2.2.2) / 2)

/-- A point of the plane with integer coordinates. -/
def cornerPoint (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- The point of a numbered vertex: centres of blocks, then corners. -/
def planePoint (R : List Run) (v : ℕ) : ℝ × ℝ :=
  if v < (blocks R).length then centrePoint ((blocks R).getD v 0)
  else cornerPoint ((corners R).getD (v - (blocks R).length) 0)

/-- The point at the distance `t` along a level or upright line. -/
def sidePoint (vertical : Bool) (h t : ℝ) : ℝ × ℝ := if vertical then (h, t) else (t, h)

/-- The vertices of a triangle. -/
def triangleVertices (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2}

/-- The number of a centre leads to the centre. -/
theorem planePoint_centre {B : Block} (hB : B ∈ blocks R) :
    planePoint R ((blocks R).idxOf B) = centrePoint B := by
  have h := List.idxOf_lt_length_iff.2 hB
  rw [planePoint, if_pos h, List.getD_eq_getElem _ _ h, List.getElem_idxOf]

/-- The number of a corner leads to the corner. -/
theorem planePoint_corner {p : ℤ × ℤ} (hp : p ∈ corners R) :
    planePoint R (cornerNumber R p) = cornerPoint p := by
  have h := List.idxOf_lt_length_iff.2 hp
  rw [planePoint, if_neg (by simp [cornerNumber]), cornerNumber, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ h, List.getElem_idxOf]

/-- A point of a line at an integer. -/
theorem cornerPoint_linePoint (vertical : Bool) (h x : ℤ) :
    cornerPoint (linePoint vertical h x) = sidePoint vertical h x := by
  cases vertical <;> rfl

/-- A mean of two points of a line. -/
theorem sidePoint_mean (vertical : Bool) (h x x' : ℝ) {β γ : ℝ} (hs : β + γ = 1) :
    β • sidePoint vertical h x + γ • sidePoint vertical h x' =
      sidePoint vertical h (β * x + γ * x') := by
  cases vertical <;> simp [sidePoint, ← add_mul, hs]

/-- The triangles of a block. -/
theorem mem_blockTriangles {B : Block} {t : ℕ × ℕ × ℕ} :
    t ∈ blockTriangles R B ↔ ∃ S ∈ blockSides B, ∃ x x',
      IsStep R S.1 S.2.1 S.2.2.1 S.2.2.2 x x' ∧ t = ((blocks R).idxOf B,
        cornerNumber R (linePoint S.1 S.2.1 x), cornerNumber R (linePoint S.1 S.2.1 x')) := by
  simp only [blockTriangles, List.mem_map, mem_rimSegments, mem_sideSegments]
  constructor
  · rintro ⟨_, ⟨S, hS, x, x', h, rfl⟩, rfl⟩
    exact ⟨S, hS, x, x', h, rfl⟩
  · rintro ⟨S, hS, x, x', h, rfl⟩
    exact ⟨_, ⟨S, hS, x, x', h, rfl⟩, rfl⟩

/-- A triangle is written in increasing numbers below the number of vertices of the plane. -/
theorem blockTriangle_lt {B : Block} (hB : B ∈ blocks R) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ blockTriangles R B) :
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < (blocks R).length + (corners R).length := by
  obtain ⟨S, -, x, x', h, rfl⟩ := mem_blockTriangles.1 ht
  obtain ⟨h1, h2, h3⟩ := cornerNumber_lt_of_segment h
  exact ⟨(List.idxOf_lt_length_iff.2 hB).trans_le h1, h2, h3⟩

/-- The weights of a segment as a function on the vertices. -/
def segmentWeight (R : List Run) (p q : ℤ × ℤ) (β γ : ℝ) : ℕ → ℝ :=
  Pi.single (cornerNumber R p) β + Pi.single (cornerNumber R q) γ

/-- A corner on a segment is one of its ends. -/
theorem segmentWeight_eq_single {vertical : Bool} {h lo hi x x' : ℤ}
    (s : IsStep R vertical h lo hi x x') {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : β + γ = 1)
    {k : ℤ × ℤ} (hk : k ∈ corners R)
    (he : sidePoint vertical h (β * x + γ * x') = cornerPoint k) :
    segmentWeight R (linePoint vertical h x) (linePoint vertical h x') β γ =
      Pi.single (cornerNumber R k) 1 := by
  obtain ⟨z, hz, hzk⟩ : ∃ z : ℤ, (z : ℝ) = β * x + γ * x' ∧ linePoint vertical h z = k := by
    cases vertical <;> simp only [sidePoint, cornerPoint, Prod.mk.injEq, Bool.false_eq_true,
      if_false, if_true] at he
    · exact ⟨k.1, he.1.symm, Prod.ext rfl (by exact_mod_cast he.2)⟩
    · exact ⟨k.2, he.2.symm, Prod.ext (by exact_mod_cast he.1) rfl⟩
  have hlt : (x : ℝ) < x' := by exact_mod_cast s.lt
  have hγ' : γ = 1 - β := by linarith
  subst hγ'
  have h1 : x ≤ z := by exact_mod_cast show (x : ℝ) ≤ z by rw [hz]; nlinarith
  have h2 : z ≤ x' := by exact_mod_cast show (z : ℝ) ≤ x' by rw [hz]; nlinarith
  have h3 : z = x ∨ z = x' := by
    by_contra hne
    push Not at hne
    exact s.no_between z (lt_of_le_of_ne h1 hne.1.symm) (lt_of_le_of_ne h2 hne.2) (hzk ▸ hk)
  rcases h3 with rfl | rfl
  · have : β = 1 := by nlinarith
    subst this
    simp [segmentWeight, hzk]
  · have : β = 0 := by nlinarith
    subst this
    simp [segmentWeight, hzk]

/-- Level and upright segments of rims do not cross. -/
theorem not_cross {B B' : Block} (hB : B ∈ blocks R) (hB' : B' ∈ blocks R)
    {S S' : Bool × ℤ × ℤ × ℤ} (hS : S ∈ blockSides B) (hS' : S' ∈ blockSides B')
    (hv : S.1 = false) (hv' : S'.1 = true) (h1 : S.2.2.1 < S'.2.1) (h2 : S'.2.1 < S.2.2.2)
    (h3 : S'.2.2.1 < S.2.1) (h4 : S.2.1 < S'.2.2.2) : False := by
  have := block_bounds hB
  have := block_bounds hB'
  simp only [blockSides, List.mem_cons, List.not_mem_nil, or_false] at hS hS'
  rcases hS with rfl | rfl | rfl | rfl <;> simp at hv h1 h2 h3 h4 <;>
    rcases hS' with rfl | rfl | rfl | rfl <;> simp at hv' h1 h2 h3 h4
  · obtain rfl := block_eq_of_cell hB hB' (x := B'.1) (y := B.2.2.1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · obtain rfl := block_eq_of_cell hB hB' (x := B'.2.1 - 1) (y := B.2.2.1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · obtain rfl := block_eq_of_cell hB hB' (x := B'.1) (y := B.2.2.2 - 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · obtain rfl := block_eq_of_cell hB hB' (x := B'.2.1 - 1) (y := B.2.2.2 - 1) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

/-- The least and greatest of a mean of two numbers. -/
theorem mean_mem {β γ x x' : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hs : β + γ = 1) (h : x < x') :
    x < β * x + γ * x' ∧ β * x + γ * x' < x' := by
  obtain rfl : γ = 1 - β := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- A point has one set of weights on the segments of the rims. -/
theorem segmentWeight_eq {B B' : Block} (hB : B ∈ blocks R) (hB' : B' ∈ blocks R)
    {S S' : Bool × ℤ × ℤ × ℤ} (hS : S ∈ blockSides B) (hS' : S' ∈ blockSides B') {x x' y y' : ℤ}
    (s : IsStep R S.1 S.2.1 S.2.2.1 S.2.2.2 x x')
    (s' : IsStep R S'.1 S'.2.1 S'.2.2.1 S'.2.2.2 y y') {β γ β' γ' : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : β + γ = 1) (hβ' : 0 ≤ β') (hγ' : 0 ≤ γ') (hs' : β' + γ' = 1)
    (he : sidePoint S.1 S.2.1 (β * x + γ * x') = sidePoint S'.1 S'.2.1 (β' * y + γ' * y')) :
    segmentWeight R (linePoint S.1 S.2.1 x) (linePoint S.1 S.2.1 x') β γ =
      segmentWeight R (linePoint S'.1 S'.2.1 y) (linePoint S'.1 S'.2.1 y') β' γ' := by
  obtain ⟨v, h, lo, hi⟩ := S
  obtain ⟨v', h', lo', hi'⟩ := S'
  simp only at s s' he ⊢
  have atCorner : ∀ k ∈ corners R, sidePoint v h (β * x + γ * x') = cornerPoint k →
      segmentWeight R (linePoint v h x) (linePoint v h x') β γ =
        segmentWeight R (linePoint v' h' y) (linePoint v' h' y') β' γ' := fun k hk e =>
    (segmentWeight_eq_single s hβ hγ hs hk e).trans
      (segmentWeight_eq_single s' hβ' hγ' hs' hk (he ▸ e)).symm
  by_cases h0 : β = 0
  · exact atCorner _ s.right_mem (by rw [cornerPoint_linePoint, h0, show γ = 1 by linarith]; simp)
  by_cases h1 : γ = 0
  · exact atCorner _ s.left_mem (by rw [cornerPoint_linePoint, h1, show β = 1 by linarith]; simp)
  by_cases h2 : β' = 0
  · exact atCorner _ s'.right_mem
      (by rw [he, cornerPoint_linePoint, h2, show γ' = 1 by linarith]; simp)
  by_cases h3 : γ' = 0
  · exact atCorner _ s'.left_mem
      (by rw [he, cornerPoint_linePoint, h3, show β' = 1 by linarith]; simp)
  obtain ⟨m1, m2⟩ := mean_mem (hβ.lt_of_ne' h0) (hγ.lt_of_ne' h1) hs
    (show (x : ℝ) < x' by exact_mod_cast s.lt)
  obtain ⟨m3, m4⟩ := mean_mem (hβ'.lt_of_ne' h2) (hγ'.lt_of_ne' h3) hs'
    (show (y : ℝ) < y' by exact_mod_cast s'.lt)
  by_cases hv : v = v'
  · subst hv
    obtain ⟨e1, e2⟩ : h = h' ∧ β * (x : ℝ) + γ * x' = β' * y + γ' * y' := by
      cases v <;> simp [sidePoint] at he <;> exact ⟨by tauto, by tauto⟩
    subst e1
    have exy : x = y := by
      rcases lt_trichotomy x y with h | h | h
      · have : (y : ℝ) < x' := by linarith
        exact absurd s'.left_mem (s.no_between y h (by exact_mod_cast this))
      · exact h
      · have : (x : ℝ) < y' := by linarith
        exact absurd s.left_mem (s'.no_between x h (by exact_mod_cast this))
    subst exy
    obtain rfl := s.right_eq s'
    have hlt : (x : ℝ) < x' := by exact_mod_cast s.lt
    obtain rfl : γ = 1 - β := by linarith
    obtain rfl : γ' = 1 - β' := by linarith
    obtain rfl : β = β' := mul_right_cancel₀ (sub_ne_zero.2 hlt.ne) (by linarith)
    rfl
  · exfalso
    have b1 : lo ≤ x ∧ x' ≤ hi ∧ lo' ≤ y ∧ y' ≤ hi' := ⟨s.lo_le, s.le_hi, s'.lo_le, s'.le_hi⟩
    cases v <;> cases v' <;> simp at hv <;> simp [sidePoint] at he
    · have a1 : x < h' := by exact_mod_cast show (x : ℝ) < h' by linarith [he.1]
      have a2 : h' < x' := by exact_mod_cast show (h' : ℝ) < x' by linarith [he.1]
      have a3 : y < h := by exact_mod_cast show (y : ℝ) < h by linarith [he.2]
      have a4 : h < y' := by exact_mod_cast show (h : ℝ) < y' by linarith [he.2]
      exact not_cross hB hB' hS hS' rfl rfl (by simp; omega) (by simp; omega) (by simp; omega)
        (by simp; omega)
    · have a1 : x < h' := by exact_mod_cast show (x : ℝ) < h' by linarith [he.2]
      have a2 : h' < x' := by exact_mod_cast show (h' : ℝ) < x' by linarith [he.2]
      have a3 : y < h := by exact_mod_cast show (y : ℝ) < h by linarith [he.1]
      have a4 : h < y' := by exact_mod_cast show (h : ℝ) < y' by linarith [he.1]
      exact not_cross hB' hB hS' hS rfl rfl (by simp; omega) (by simp; omega) (by simp; omega)
        (by simp; omega)

/-- The distance from the centre of a block to a side, measured across it. -/
theorem side_gauge {B : Block} (hB : B ∈ blocks R) {S : Bool × ℤ × ℤ × ℤ} (hS : S ∈ blockSides B)
    {t : ℝ} (ht : (S.2.2.1 : ℝ) ≤ t) (ht' : t ≤ S.2.2.2) :
    |(sidePoint S.1 S.2.1 t).1 - (centrePoint B).1| ≤ ((B.2.1 : ℝ) - B.1) / 2 ∧
      |(sidePoint S.1 S.2.1 t).2 - (centrePoint B).2| ≤ ((B.2.2.2 : ℝ) - B.2.2.1) / 2 ∧
      (|(sidePoint S.1 S.2.1 t).1 - (centrePoint B).1| = ((B.2.1 : ℝ) - B.1) / 2 ∨
        |(sidePoint S.1 S.2.1 t).2 - (centrePoint B).2| = ((B.2.2.2 : ℝ) - B.2.2.1) / 2) := by
  have h1 : (B.1 : ℝ) < B.2.1 := by exact_mod_cast (block_bounds hB).2.1
  have h2 : (B.2.2.1 : ℝ) < B.2.2.2 := by exact_mod_cast (block_bounds hB).2.2.2.2.1
  simp only [blockSides, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl <;>
    simp [sidePoint, centrePoint] at ht ht' ⊢
  · refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, .inr ?_⟩ <;>
      rw [abs_of_nonpos (by linarith)] <;> linarith
  · refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, .inr ?_⟩ <;>
      rw [abs_of_nonneg (by linarith)] <;> linarith
  · refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩, .inl ?_⟩ <;>
      rw [abs_of_nonpos (by linarith)] <;> linarith
  · refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩, .inl ?_⟩ <;>
      rw [abs_of_nonneg (by linarith)] <;> linarith

/-- Two blocks, one with a point in its inside and the other with that point, are equal. -/
theorem block_eq_of_point {B B' : Block} (hB : B ∈ blocks R) (hB' : B' ∈ blocks R) {u : ℝ × ℝ}
    (h1 : |u.1 - (centrePoint B).1| < ((B.2.1 : ℝ) - B.1) / 2)
    (h2 : |u.2 - (centrePoint B).2| < ((B.2.2.2 : ℝ) - B.2.2.1) / 2)
    (h1' : |u.1 - (centrePoint B').1| ≤ ((B'.2.1 : ℝ) - B'.1) / 2)
    (h2' : |u.2 - (centrePoint B').2| ≤ ((B'.2.2.2 : ℝ) - B'.2.2.1) / 2) : B = B' := by
  rw [abs_lt] at h1 h2
  rw [abs_le] at h1' h2'
  simp only [centrePoint] at h1 h2 h1' h2'
  have := block_bounds hB
  have := block_bounds hB'
  have e1 : B.1 < B'.2.1 := by exact_mod_cast show (B.1 : ℝ) < B'.2.1 by linarith
  have e2 : B'.1 < B.2.1 := by exact_mod_cast show (B'.1 : ℝ) < B.2.1 by linarith
  have e3 : B.2.2.1 < B'.2.2.2 := by exact_mod_cast show (B.2.2.1 : ℝ) < B'.2.2.2 by linarith
  have e4 : B'.2.2.1 < B.2.2.2 := by exact_mod_cast show (B'.2.2.1 : ℝ) < B.2.2.2 by linarith
  exact block_eq_of_cell hB hB' (x := max B.1 B'.1) (y := max B.2.2.1 B'.2.2.1) (le_max_left _ _)
    (by omega) (le_max_left _ _) (by omega) (le_max_right _ _) (by omega) (le_max_right _ _)
    (by omega)

/-- The weights on a triangle of a block: a share of the centre and a mean on the segment. -/
theorem exists_fan_form {B : Block} (hB : B ∈ blocks R) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ blockTriangles R B) {w : ℕ → ℝ} (hw : IsWeight (triangleVertices t) w) :
    ∃ S ∈ blockSides B, ∃ x x', IsStep R S.1 S.2.1 S.2.2.1 S.2.2.2 x x' ∧
      ∃ σ β γ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ β ∧ 0 ≤ γ ∧ β + γ = 1 ∧
        w = Pi.single ((blocks R).idxOf B) (1 - σ) +
          σ • segmentWeight R (linePoint S.1 S.2.1 x) (linePoint S.1 S.2.1 x') β γ ∧
        ∑ v ∈ triangleVertices t, w v • planePoint R v =
          centrePoint B + σ • (sidePoint S.1 S.2.1 (β * x + γ * x') - centrePoint B) := by
  obtain ⟨S, hS, x, x', s, rfl⟩ := mem_blockTriangles.1 ht
  obtain ⟨k1, k2, -⟩ := blockTriangle_lt hB ht
  simp only at k1 k2
  set i := (blocks R).idxOf B
  set p := cornerNumber R (linePoint S.1 S.2.1 x) with hp
  set q := cornerNumber R (linePoint S.1 S.2.1 x') with hq
  have sum3 : ∀ {E : Type} [AddCommMonoid E] (g : ℕ → E),
      ∑ v ∈ triangleVertices (i, p, q), g v = g i + (g p + g q) := fun g => by
    simp [triangleVertices, sum_insert, k1.ne, k2.ne, (k1.trans k2).ne]
  have hsum : w i + (w p + w q) = 1 := by rw [← sum3]; exact hw.sum_eq
  have hpt : ∑ v ∈ triangleVertices (i, p, q), w v • planePoint R v =
      w i • centrePoint B + (w p • sidePoint S.1 S.2.1 x + w q • sidePoint S.1 S.2.1 x') := by
    rw [sum3, planePoint_centre hB, hp, hq, planePoint_corner s.left_mem,
      planePoint_corner s.right_mem, cornerPoint_linePoint, cornerPoint_linePoint]
  set σ := w p + w q with hσ
  have hσ0 : 0 ≤ σ := add_nonneg (hw.nonneg _) (hw.nonneg _)
  obtain ⟨β, γ, hβ, hγ, hβγ, eβ, eγ⟩ : ∃ β γ : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ β + γ = 1 ∧
      σ * β = w p ∧ σ * γ = w q := by
    by_cases h0 : σ = 0
    · have := hw.nonneg p
      have := hw.nonneg q
      exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by rw [h0]; linarith, by rw [h0]; linarith⟩
    · exact ⟨w p / σ, w q / σ, div_nonneg (hw.nonneg _) hσ0, div_nonneg (hw.nonneg _) hσ0,
        by rw [← add_div, div_self h0], mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0⟩
  refine ⟨S, hS, x, x', s, σ, β, γ, hσ0, by have := hw.nonneg i; linarith, hβ, hγ, hβγ, ?_, ?_⟩
  · funext v
    have hwi : w i = 1 - σ := by linarith
    simp only [Pi.add_apply, Pi.smul_apply, segmentWeight, ← hp, ← hq, Pi.single_apply,
      smul_eq_mul]
    rcases eq_or_ne v i with rfl | hi
    · simp [k1.ne, (k1.trans k2).ne, hwi]
    rcases eq_or_ne v p with rfl | hv
    · simp [hi, k2.ne, eβ]
    rcases eq_or_ne v q with rfl | hv'
    · simp [hi, hv, eγ]
    · simp [hi, hv, hv', hw.eq_zero v (by simp [triangleVertices, hi, hv, hv'])]
  · rw [hpt, ← sidePoint_mean _ _ _ _ hβγ, ← eβ, ← eγ, show w i = 1 - σ by linarith]
    module

/-- A point of the plane has one set of weights on the triangles. -/
theorem planeWeight_eq {B B' : Block} (hB : B ∈ blocks R) (hB' : B' ∈ blocks R)
    {t t' : ℕ × ℕ × ℕ} (ht : t ∈ blockTriangles R B) (ht' : t' ∈ blockTriangles R B')
    {w w' : ℕ → ℝ} (hw : IsWeight (triangleVertices t) w) (hw' : IsWeight (triangleVertices t') w')
    (he : ∑ v ∈ triangleVertices t, w v • planePoint R v =
      ∑ v ∈ triangleVertices t', w' v • planePoint R v) : w = w' := by
  obtain ⟨S, hS, x, x', s, σ, β, γ, hσ, hσ1, hβ, hγ, hs, rfl, hu⟩ := exists_fan_form hB ht hw
  obtain ⟨S', hS', y, y', s', σ', β', γ', hσ', hσ1', hβ', hγ', hs', rfl, hu'⟩ :=
    exists_fan_form hB' ht' hw'
  rw [hu, hu'] at he
  set e := sidePoint S.1 S.2.1 (β * x + γ * x') with he_def
  set e' := sidePoint S'.1 S'.2.1 (β' * y + γ' * y') with he'_def
  have b : ∀ {x x' : ℤ} {β γ : ℝ} {lo hi : ℤ}, lo ≤ x → x < x' → x' ≤ hi → 0 ≤ β → 0 ≤ γ →
      β + γ = 1 → (lo : ℝ) ≤ β * x + γ * x' ∧ β * x + γ * x' ≤ hi := by
    intro x x' β γ lo hi h1 h2 h3 hβ hγ hs
    have := mul_le_mul_of_nonneg_left (show (lo : ℝ) ≤ x by exact_mod_cast h1) hβ
    have := mul_le_mul_of_nonneg_left (show (lo : ℝ) ≤ x' by exact_mod_cast h1.trans h2.le) hγ
    have := mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ hi by exact_mod_cast h2.le.trans h3) hβ
    have := mul_le_mul_of_nonneg_left (show (x' : ℝ) ≤ hi by exact_mod_cast h3) hγ
    obtain rfl : γ = 1 - β := by linarith
    exact ⟨by linarith, by linarith⟩
  obtain ⟨g1, g2, g3⟩ := side_gauge hB hS (b s.lo_le s.lt s.le_hi hβ hγ hs).1
    (b s.lo_le s.lt s.le_hi hβ hγ hs).2
  obtain ⟨g1', g2', g3'⟩ := side_gauge hB' hS' (b s'.lo_le s'.lt s'.le_hi hβ' hγ' hs').1
    (b s'.lo_le s'.lt s'.le_hi hβ' hγ' hs').2
  rw [← he_def] at g1 g2 g3
  rw [← he'_def] at g1' g2' g3'
  set u := centrePoint B + σ • (e - centrePoint B)
  have u1 : |u.1 - (centrePoint B).1| = σ * |e.1 - (centrePoint B).1| := by
    simp [u, abs_mul, abs_of_nonneg hσ]
  have u2 : |u.2 - (centrePoint B).2| = σ * |e.2 - (centrePoint B).2| := by
    simp [u, abs_mul, abs_of_nonneg hσ]
  have u1' : |u.1 - (centrePoint B').1| = σ' * |e'.1 - (centrePoint B').1| := by
    simp [he, abs_mul, abs_of_nonneg hσ']
  have u2' : |u.2 - (centrePoint B').2| = σ' * |e'.2 - (centrePoint B').2| := by
    simp [he, abs_mul, abs_of_nonneg hσ']
  have bx : ∀ {C : Block}, C ∈ blocks R → (0 : ℝ) < ((C.2.1 : ℝ) - C.1) / 2 ∧
      (0 : ℝ) < ((C.2.2.2 : ℝ) - C.2.2.1) / 2 := fun hC => by
    have h1 := Int.cast_lt (R := ℝ).2 (block_bounds hC).2.1
    have h2 := Int.cast_lt (R := ℝ).2 (block_bounds hC).2.2.2.2.1
    constructor <;> linarith
  obtain ⟨w1, w2⟩ := bx hB
  obtain ⟨w1', w2'⟩ := bx hB'
  have le1 : σ * |e.1 - (centrePoint B).1| ≤ σ * (((B.2.1 : ℝ) - B.1) / 2) :=
    mul_le_mul_of_nonneg_left g1 hσ
  have le2 : σ * |e.2 - (centrePoint B).2| ≤ σ * (((B.2.2.2 : ℝ) - B.2.2.1) / 2) :=
    mul_le_mul_of_nonneg_left g2 hσ
  have le1' : σ' * |e'.1 - (centrePoint B').1| ≤ σ' * (((B'.2.1 : ℝ) - B'.1) / 2) :=
    mul_le_mul_of_nonneg_left g1' hσ'
  have le2' : σ' * |e'.2 - (centrePoint B').2| ≤ σ' * (((B'.2.2.2 : ℝ) - B'.2.2.1) / 2) :=
    mul_le_mul_of_nonneg_left g2' hσ'
  have sc : ∀ {r z : ℝ}, r ≤ 1 → 0 < z → r * z ≤ z := fun hr hz => mul_le_of_le_one_left hz.le hr
  have sl : ∀ {r z : ℝ}, r < 1 → 0 < z → r * z < z := fun hr hz => mul_lt_of_lt_one_left hz hr
  have hσeq : σ = σ' := by
    by_cases hboth : σ = 1 ∧ σ' = 1
    · rw [hboth.1, hboth.2]
    have hBB : B = B' := by
      rcases hσ1.lt_or_eq with h | h
      · exact block_eq_of_point hB hB' (u := u) (u1 ▸ le1.trans_lt (sl h w1))
          (u2 ▸ le2.trans_lt (sl h w2)) (u1' ▸ le1'.trans (sc hσ1' w1'))
          (u2' ▸ le2'.trans (sc hσ1' w2'))
      · have h' : σ' < 1 := lt_of_le_of_ne hσ1' fun e => hboth ⟨h, e⟩
        exact (block_eq_of_point hB' hB (u := u) (u1' ▸ le1'.trans_lt (sl h' w1'))
          (u2' ▸ le2'.trans_lt (sl h' w2')) (u1 ▸ le1.trans (sc hσ1 w1))
          (u2 ▸ le2.trans (sc hσ1 w2))).symm
    subst hBB
    refine le_antisymm ?_ ?_
    · rcases g3 with g | g
      · refine le_of_mul_le_mul_right ?_ w1
        rw [← g, ← u1, u1', g]; exact le1'
      · refine le_of_mul_le_mul_right ?_ w2
        rw [← g, ← u2, u2', g]; exact le2'
    · rcases g3' with g | g
      · refine le_of_mul_le_mul_right ?_ w1
        rw [← g, ← u1', u1, g]; exact le1
      · refine le_of_mul_le_mul_right ?_ w2
        rw [← g, ← u2', u2, g]; exact le2
  subst hσeq
  rcases hσ1.lt_or_eq with h | h
  · have hBB : B = B' := block_eq_of_point hB hB' (u := u) (u1 ▸ le1.trans_lt (sl h w1))
      (u2 ▸ le2.trans_lt (sl h w2)) (u1' ▸ le1'.trans (sc hσ1' w1'))
      (u2' ▸ le2'.trans (sc hσ1' w2'))
    subst hBB
    by_cases h0 : σ = 0
    · simp [h0]
    · have hee : e = e' := by
        have := smul_right_injective (ℝ × ℝ) h0 (add_left_cancel he)
        simpa using this
      rw [segmentWeight_eq hB hB' hS hS' s s' hβ hγ hs hβ' hγ' hs' hee]
  · subst h
    have hee : e = e' := by simpa [u] using he
    rw [segmentWeight_eq hB hB' hS hS' s s' hβ hγ hs hβ' hγ' hs' hee]
    simp

/-- A point of a closed block is in line with the centre and a point of a side. -/
theorem exists_side_in_line {B : Block} (hB : B ∈ blocks R) {u : ℝ × ℝ}
    (h1 : (B.1 : ℝ) ≤ u.1) (h2 : u.1 ≤ B.2.1) (h3 : (B.2.2.1 : ℝ) ≤ u.2) (h4 : u.2 ≤ B.2.2.2) :
    ∃ S ∈ blockSides B, ∃ e : ℝ, (S.2.2.1 : ℝ) ≤ e ∧ e ≤ S.2.2.2 ∧ ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧
      u = centrePoint B + σ • (sidePoint S.1 S.2.1 e - centrePoint B) := by
  obtain ⟨-, hab, -, -, hcd, -⟩ := block_bounds hB
  have w1 : (B.1 : ℝ) < B.2.1 := by exact_mod_cast hab
  have w2 : (B.2.2.1 : ℝ) < B.2.2.2 := by exact_mod_cast hcd
  obtain ⟨hw, hhw⟩ : ∃ z, z = ((B.2.1 : ℝ) - B.1) / 2 := ⟨_, rfl⟩
  obtain ⟨hh, hhh⟩ : ∃ z, z = ((B.2.2.2 : ℝ) - B.2.2.1) / 2 := ⟨_, rfl⟩
  obtain ⟨cx, hcx⟩ : ∃ z, z = (centrePoint B).1 := ⟨_, rfl⟩
  obtain ⟨cy, hcy⟩ : ∃ z, z = (centrePoint B).2 := ⟨_, rfl⟩
  obtain ⟨ea, eb, ec, ed⟩ : (B.1 : ℝ) = cx - hw ∧ (B.2.1 : ℝ) = cx + hw ∧
      (B.2.2.1 : ℝ) = cy - hh ∧ (B.2.2.2 : ℝ) = cy + hh := by
    simp only [hcx, hcy, hhw, hhh, centrePoint]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hc : centrePoint B = (cx, cy) := Prod.ext hcx.symm hcy.symm
  obtain ⟨dx, hdx⟩ : ∃ z, u.1 = cx + z := ⟨u.1 - cx, by ring⟩
  obtain ⟨dy, hdy⟩ : ∃ z, u.2 = cy + z := ⟨u.2 - cy, by ring⟩
  have hw0 : 0 < hw := by linarith
  have hh0 : 0 < hh := by linarith
  have bdx : |dx| ≤ hw := abs_le.2 ⟨by linarith, by linarith⟩
  have bdy : |dy| ≤ hh := abs_le.2 ⟨by linarith, by linarith⟩
  by_cases hcase : |dx| * hh ≤ |dy| * hw
  · rcases eq_or_ne dy 0 with h0 | h0
    · refine ⟨(false, B.2.2.1, B.1, B.2.1), by simp [blockSides], B.1, le_rfl, w1.le, 0, le_rfl,
        zero_le_one, ?_⟩
      have : dx = 0 := abs_eq_zero.1 (le_antisymm (le_of_mul_le_mul_right
        (by simpa [h0] using hcase) hh0) (abs_nonneg _))
      simp [Prod.ext_iff, hc, hdx, hdy, this, h0]
    · have hay : 0 < |dy| := abs_pos.2 h0
      have hb' : |dx * hh / (|dy|)| ≤ hw := by
        rw [abs_div, abs_mul, abs_abs, abs_of_pos hh0, div_le_iff₀ hay]; linarith
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb'
      refine ⟨(false, if 0 < dy then B.2.2.2 else B.2.2.1, B.1, B.2.1),
        by split_ifs <;> simp [blockSides], cx + dx * hh / |dy|, by simp only; linarith,
        by simp only; linarith, |dy| / hh, div_nonneg hay.le hh0.le, (div_le_one hh0).2 bdy, ?_⟩
      refine Prod.ext ?_ ?_
      · simp [sidePoint, hc, hdx]; field_simp
      · split_ifs with hs
        · simp [sidePoint, hc, hdy, ed, abs_of_pos hs]; field_simp
        · simp [sidePoint, hc, hdy, ec, abs_of_neg (lt_of_le_of_ne (not_lt.1 hs) h0)]; field_simp
  · push Not at hcase
    have hax : 0 < |dx| := lt_of_le_of_ne (abs_nonneg _) fun h => by
      rw [← h, zero_mul] at hcase
      exact absurd hcase (not_lt.2 (mul_nonneg (abs_nonneg _) hw0.le))
    have hb' : |dy * hw / (|dx|)| ≤ hh := by
      rw [abs_div, abs_mul, abs_abs, abs_of_pos hw0, div_le_iff₀ hax]; linarith
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb'
    refine ⟨(true, if 0 < dx then B.2.1 else B.1, B.2.2.1, B.2.2.2),
      by split_ifs <;> simp [blockSides], cy + dy * hw / |dx|, by simp only; linarith,
      by simp only; linarith, |dx| / hw, div_nonneg hax.le hw0.le, (div_le_one hw0).2 bdx, ?_⟩
    refine Prod.ext ?_ ?_
    · split_ifs with hs
      · simp [sidePoint, hc, hdx, eb, abs_of_pos hs]; field_simp
      · simp [sidePoint, hc, hdx, ea,
          abs_of_neg (lt_of_le_of_ne (not_lt.1 hs) (abs_pos.1 hax))]; field_simp
    · simp [sidePoint, hc, hdy]; field_simp

/-- A share of a centre and weights on a segment are weights on a triangle. -/
theorem fanWeight {i p q : ℕ} (hip : i < p) (hpq : p < q) {σ β : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsWeight (triangleVertices (i, p, q))
        (Pi.single i (1 - σ) + σ • (Pi.single p β + Pi.single q (1 - β))) ∧
      ∀ g : ℕ → ℝ × ℝ, ∑ v ∈ triangleVertices (i, p, q),
        ((Pi.single i (1 - σ) + σ • (Pi.single p β + Pi.single q (1 - β)) : ℕ → ℝ) v) • g v =
          (1 - σ) • g i + σ • (β • g p + (1 - β) • g q) := by
  have h1 := hip.ne
  have h2 := hpq.ne
  have h3 := (hip.trans hpq).ne
  refine ⟨⟨fun v => ?_, fun v hv => ?_, ?_⟩, fun g => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have := mul_nonneg hσ hβ
    have := mul_nonneg hσ (show 0 ≤ 1 - β by linarith)
    split_ifs <;> linarith
  · simp only [triangleVertices, mem_insert, mem_singleton, not_or] at hv
    simp [hv.1, hv.2.1, hv.2.2]
  · simp [triangleVertices, sum_insert, h1, h2, h3, h1.symm, h2.symm, h3.symm]
    ring
  · simp [triangleVertices, sum_insert, h1, h2, h3, h1.symm, h2.symm, h3.symm, smul_smul]

/-- A point of a closed block has weights on one of its triangles. -/
theorem exists_planeWeight {B : Block} (hB : B ∈ blocks R) {u : ℝ × ℝ}
    (h1 : (B.1 : ℝ) ≤ u.1) (h2 : u.1 ≤ B.2.1) (h3 : (B.2.2.1 : ℝ) ≤ u.2) (h4 : u.2 ≤ B.2.2.2) :
    ∃ t ∈ blockTriangles R B, ∃ w, IsWeight (triangleVertices t) w ∧
      ∑ v ∈ triangleVertices t, w v • planePoint R v = u := by
  obtain ⟨S, hS, e, he1, he2, σ, hσ, hσ1, hu⟩ := exists_side_in_line hB h1 h2 h3 h4
  obtain ⟨hl, hr, hlt⟩ := side_ends hB hS
  obtain ⟨x, x', s, hxe, hex⟩ := exists_segment_through hlt hl hr he1 he2
  have ht := mem_blockTriangles.2 ⟨S, hS, x, x', s, rfl⟩
  obtain ⟨k1, k2, -⟩ := blockTriangle_lt hB ht
  have hlt' : (0 : ℝ) < x' - x := sub_pos.2 (by exact_mod_cast s.lt)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ((x' : ℝ) - e) / (x' - x) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := hβ ▸ div_nonneg (by linarith) hlt'.le
  have hβ1 : β ≤ 1 := hβ ▸ (div_le_one hlt').2 (by linarith)
  have hmean : β * x + (1 - β) * x' = e := by rw [hβ]; field_simp; ring
  obtain ⟨hw, hsum⟩ := fanWeight k1 k2 hσ hσ1 hβ0 hβ1
  refine ⟨_, ht, _, hw, ?_⟩
  rw [hsum, planePoint_centre hB, planePoint_corner s.left_mem, planePoint_corner s.right_mem,
    cornerPoint_linePoint, cornerPoint_linePoint, sidePoint_mean _ _ _ _ (add_sub_cancel β 1),
    hmean, hu]
  module

end Canon.RunTube

end
