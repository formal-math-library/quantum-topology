import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutGerms
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceRoutes

/-!
# The points of the arms

A point of an arm determines the side of the arm and its axis, and a step of a route holds points
of arms at the ends of the route only.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.arm_of_step`
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Canon Canon.Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout}

/-- The horizontal place of a point of a step. -/
theorem IsValid.coord_step (hP : P.IsValid) {x : Fin D.numCrossings × Fin 4} {a : ℕ}
    (ha : a < P.routeLength x) (b : ℝ) :
    AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot x a))
        (P.spotPoint (P.routeSpot x (a + 1))) b 0 =
          (P.routePoint x a).1 + b * (axisVector (P.routeStep x a)).1 ∧
      AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot x a))
        (P.spotPoint (P.routeSpot x (a + 1))) b 1 =
          (P.routePoint x a).2 + b * (axisVector (P.routeStep x a)).2 := by
  obtain ⟨d0, d1⟩ := hP.coord_step_sub ha
  obtain ⟨c0, c1⟩ : P.spotPoint (P.routeSpot x a) 0 = (P.routePoint x a).1 ∧
      P.spotPoint (P.routeSpot x a) 1 = (P.routePoint x a).2 := by
    rcases a.eq_zero_or_pos with rfl | h0
    · rw [show P.routeSpot x 0 = endSpot x from if_pos rfl, IsValid.routePoint_zero]
      exact ⟨(coord_endSpot x).1, (coord_endSpot x).2.1⟩
    · exact ⟨(coord_routeSpot h0 ha).1, (coord_routeSpot h0 ha).2.1⟩
  rw [AffineMap.lineMap_apply_module']
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d0, d1, c0, c1]
  constructor <;> ring

/-- A small multiple of a difference of two axes does not join two crossings, and a lattice point
off both ends is none of a step. -/
private theorem eq_of_mem {n m p q : ℤ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (-1 : ℤ) 1) (hq : q ∈ Set.Icc (-1 : ℤ) 1)
    (h : (n : ℝ) + r * p = m + r * q) (hd : (4 : ℤ) ∣ n - m) : n = m := by
  have hp' : |(p : ℝ) - q| ≤ 2 := by
    obtain ⟨p0, p1⟩ := hp
    obtain ⟨q0, q1⟩ := hq
    rify at p0 p1 q0 q1
    rw [abs_le]; constructor <;> linarith
  have : |((n - m : ℤ) : ℝ)| ≤ 2 := by
    rw [show ((n - m : ℤ) : ℝ) = -(r * ((p : ℝ) - q)) by push_cast; linarith, abs_neg, abs_mul,
      abs_of_nonneg hr.1]
    exact (mul_le_mul hr.2 hp' (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  have h2 : |n - m| ≤ 2 := by exact_mod_cast this
  rw [abs_le] at h2
  omega

/-- The coordinates of an axis are small. -/
theorem axisVector_mem (d : Fin 4) : (axisVector d).1 ∈ Set.Icc (-1 : ℤ) 1 ∧
    (axisVector d).2 ∈ Set.Icc (-1 : ℤ) 1 := by
  fin_cases d <;> simp [axisVector]

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- **A point of two arms** is at one height on both, on one axis. -/
theorem arm_unique {x y : Fin D.numCrossings × Fin 4} {r r' : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hr' : r' ∈ Set.Icc (0 : ℝ) 1)
    (h : AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot x 0)) (P.spotPoint (P.routeSpot x 1))
        r =
      AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot y 0)) (P.spotPoint (P.routeSpot y 1))
        r') :
    upperSign y = upperSign x ∧
      (P.armDirection y = P.armDirection x ∨ P.armDirection y = P.armDirection x + 2) := by
  have hL := hP.two_lt_routeLength x
  have hL' := hP.two_lt_routeLength y
  have z : ∀ z s, AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot z 0))
      (P.spotPoint (P.routeSpot z 1)) s 2 = (1 - s) * upperSign z := fun z s => by
    rw [AffineMap.lineMap_apply_module]
    exact (hP.coord_arm z s).2.2
  have e2 := congrArg (fun X : Space => X 2) h
  simp only [z] at e2
  have hσ : ∀ z : Fin D.numCrossings × Fin 4, upperSign z = 1 ∨ upperSign z = -1 := fun z => by
    unfold upperSign; split_ifs <;> simp
  have hrr : r = r' := by
    rcases hσ x with a | a <;> rcases hσ y with b | b <;> rw [a, b] at e2 <;>
      linarith [hr.2, hr'.2]
  subst hrr
  have e0 := congrArg (fun X : Space => X 0) h
  have e1 := congrArg (fun X : Space => X 1) h
  simp only [(hP.coord_step (show 0 < P.routeLength x by omega) r).1,
    (hP.coord_step (show 0 < P.routeLength y by omega) r).1, IsValid.routePoint_zero,
    hP.routeStep_zero] at e0
  simp only [(hP.coord_step (show 0 < P.routeLength x by omega) r).2,
    (hP.coord_step (show 0 < P.routeLength y by omega) r).2, IsValid.routePoint_zero,
    hP.routeStep_zero] at e1
  obtain ⟨x0, x1⟩ := axisVector_mem (P.armDirection x)
  obtain ⟨y0, y1⟩ := axisVector_mem (P.armDirection y)
  have hc : y.1 = x.1 := hP.crossingPoint_injective (Prod.ext
    (eq_of_mem hr y0 x0 e0.symm (by simp only [crossingPoint, abscissa]; omega))
    (eq_of_mem hr y1 x1 e1.symm (by simp only [crossingPoint, abscissa]; omega)))
  rcases hr.1.eq_or_lt with hr0 | hr0
  · subst hr0
    have hs : upperSign y = upperSign x := by simpa using e2.symm
    refine ⟨hs, ?_⟩
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := y
    obtain rfl : c' = c := hc
    simp only [armDirection, upperSign] at hs ⊢
    generalize P.first c' = f
    have hpar : (s' : ℕ) % 2 = (s : ℕ) % 2 := by
      split_ifs at hs <;> first | omega | norm_num at hs
    omega
  · rw [hc] at e0 e1
    have hd : P.armDirection y = P.armDirection x := by
      have a0 := mul_left_cancel₀ hr0.ne' (add_left_cancel e0)
      have a1 := mul_left_cancel₀ hr0.ne' (add_left_cancel e1)
      generalize P.armDirection x = d at a0 a1
      generalize P.armDirection y = d' at a0 a1
      fin_cases d <;> fin_cases d' <;> simp [axisVector] at a0 a1 ⊢ <;> linarith
    have hyx : y = x := by
      obtain ⟨c, s⟩ := x
      obtain ⟨c', s'⟩ := y
      obtain rfl : c' = c := hc
      exact Prod.ext rfl (armDirection_injective c' _ _ hd)
    exact ⟨by rw [hyx], .inl hd⟩

/-- **A step with a point of an arm** is at an end of its route, on the axis of the arm. -/
theorem arm_of_step {x y : Fin D.numCrossings × Fin 4} {a : ℕ} (ha : a < P.routeLength x) {b : ℝ}
    (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (h : AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot x a))
        (P.spotPoint (P.routeSpot x (a + 1))) b ∈
      segment ℝ (P.spotPoint (P.routeSpot y 0)) (P.spotPoint (P.routeSpot y 1))) :
    ((a = 0 ∨ a = 1 ∧ b = 0) ∧ upperSign y = upperSign x ∨
        a + 1 = P.routeLength x ∧ upperSign y = upperSign (D.edge x)) ∧
      (P.armDirection y = P.routeStep x a ∨ P.armDirection y = P.routeStep x a + 2) := by
  have hL := hP.two_lt_routeLength x
  rw [segment_eq_image_lineMap] at h
  obtain ⟨r, hr, hy⟩ := h
  rcases a.eq_zero_or_pos with rfl | h0
  · obtain ⟨hs, hd⟩ := hP.arm_unique ⟨hb.1, hb.2.le⟩ hr hy.symm
    rw [hP.routeStep_zero]
    exact ⟨.inl ⟨.inl rfl, hs⟩, hd⟩
  rcases Nat.lt_or_eq_of_le (show a + 1 ≤ P.routeLength x by omega) with hlt | heq
  · have hL' := hP.two_lt_routeLength y
    -- a level point of an arm is its foot
    have hz : AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot x a))
        (P.spotPoint (P.routeSpot x (a + 1))) b 2 = 0 := by
      obtain ⟨-, -, a2⟩ := coord_routeSpot (P := P) h0 ha
      obtain ⟨-, -, b2⟩ := coord_routeSpot (P := P) (show 0 < a + 1 by omega) hlt
      simp [AffineMap.lineMap_apply_module, a2, b2]
    rw [← hy, AffineMap.lineMap_apply_module, (hP.coord_arm y r).2.2] at hz
    obtain rfl : r = 1 := by
      rcases mul_eq_zero.1 hz with g | g
      · linarith
      · unfold upperSign at g; split_ifs at g <;> norm_num at g
    obtain ⟨s0, s1⟩ := hP.coord_step ha b
    obtain ⟨t0, t1⟩ := hP.coord_step (x := y) (a := 0) (by omega) 1
    rw [← hy, t0] at s0
    rw [← hy, t1] at s1
    simp only [IsValid.routePoint_zero, hP.routeStep_zero, one_mul] at s0 s1
    -- a lattice point inside the step is its start
    have hb0 : b = 0 := by
      obtain ⟨n, hn⟩ : ∃ n : ℤ, b = n := by
        generalize axisVector (P.armDirection y) = A at s0 s1
        generalize P.routeStep x a = d at s0 s1
        obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
        all_goals simp [axisVector] at s0 s1
        exacts [⟨(P.crossingPoint y.1).1 + A.1 - (P.routePoint x a).1, by push_cast; linarith⟩,
          ⟨(P.crossingPoint y.1).2 + A.2 - (P.routePoint x a).2,
            by push_cast; linarith⟩,
          ⟨(P.routePoint x a).1 - (P.crossingPoint y.1).1 - A.1,
            by push_cast; linarith⟩,
          ⟨(P.routePoint x a).2 - (P.crossingPoint y.1).2 - A.2,
            by push_cast; linarith⟩]
      subst hn
      obtain ⟨u, v⟩ := hb
      norm_cast at u v ⊢
      omega
    subst hb0
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    simp only [zero_mul, add_zero] at s0 s1
    have hpt : P.routePoint x (i + 1) + axisVector (P.armDirection y + 2) =
        P.crossingPoint y.1 := by
      rw [axisVector_add_two]
      ext <;> simp [← @Int.cast_inj ℝ] <;> linarith
    rcases hP.eq_of_add_eq_crossingPoint ha hpt with ⟨rfl, hd⟩ | ⟨g, -⟩
    · have hf : AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot x 0))
          (P.spotPoint (P.routeSpot x 1)) (1 : ℝ) =
        AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot y 0))
          (P.spotPoint (P.routeSpot y 1)) (1 : ℝ) := by
        rw [hy]; simp
      refine ⟨.inl ⟨.inr ⟨rfl, rfl⟩, (hP.arm_unique ⟨zero_le_one, le_rfl⟩
        ⟨zero_le_one, le_rfl⟩ hf).1⟩, ?_⟩
      rw [hP.routeStep_one]
      exact .inl (add_right_cancel hd)
    · omega
  · have hrev : AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot (D.edge x) 0))
        (P.spotPoint (P.routeSpot (D.edge x) 1)) (1 - b) =
        AffineMap.lineMap (k := ℝ) (P.spotPoint (P.routeSpot y 0))
          (P.spotPoint (P.routeSpot y 1)) r := by
      rw [hy, AffineMap.lineMap_apply_one_sub]
      congr 2
      · rw [← hP.routeSpot_edge ha.le, show P.routeLength x - a = 1 by omega]
      · rw [← hP.routeSpot_edge heq.le, show P.routeLength x - (a + 1) = 0 by omega]
    obtain ⟨hs, hd⟩ := hP.arm_unique ⟨by linarith [hb.2], by linarith [hb.1]⟩ hr hrev
    refine ⟨.inr ⟨heq, hs⟩, ?_⟩
    rw [show a = P.routeLength x - 1 by omega, hP.routeStep_last]
    rcases hd with g | g <;> rw [g]
    · exact .inr (by omega)
    · exact .inl rfl

end IsValid

end Canon.UnorientedDiagram.Layout
