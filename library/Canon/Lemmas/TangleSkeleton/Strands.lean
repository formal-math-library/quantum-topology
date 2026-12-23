/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TangleSkeleton.Figure

/-!
# Tangles of strands that run from the bottom to the top of the box

A family of `n` curves `s ↦ (x k s, y k s, z s)` with a common height function `z`, the curve `k`
running from the bottom point `k + 1` to the top point `perm k + 1`, is a tangle without circles
once the curves are regular, disjoint and inside the box. This file builds such tangles, a family
of them without double points in the `(x, z)`-plane,

* `Tangle.bowedStrands u`: the strands `s ↦ (1, 0, s)` and
  `s ↦ (2 - 2 sin² u · s (1 - s), s (1 - s), s)`,

and three of them whose pictures in the `(x, z)`-plane have exactly one kind of singularity each:

* `Tangle.cuspStrand`: one strand `s ↦ (1 - s (1 - s), s² (1 - s), 1/2 + 4 (s - 1/2)³)`, whose
  velocity at the middle is `(0, 1/4, 0)`, the direction of the viewer, and whose picture has a
  cusp there;
* `Tangle.tangentStrands`: the strands `s ↦ (1, 0, s)` and
  `s ↦ (2 - 4 s (1 - s), s (1 - s), s)`, whose pictures touch at `(1, 1/2)` and do not cross;
* `Tangle.tripleStrands`: the strands `s ↦ (1 + 2 s, s (1 - s), s)`, `s ↦ (2, 0, s)` and
  `s ↦ (3 - 2 s, - s (1 - s), s)`, whose pictures are three segments through `(2, 1/2)`.

## Main definitions

* `TangleSkeleton.permStrands`: the skeleton of `n` arcs from the bottom to the top.
* `Tangle.Strands`, `Tangle.Strands.toTangle`: the curves and their tangle.
-/

open Set
open scoped ContDiff

noncomputable section

/-- The skeleton of `n` arcs and no circle, the arc `k` running from the bottom point `k` to the
top point `σ k`. -/
def TangleSkeleton.permStrands {n : ℕ} (σ : Equiv.Perm (Fin n)) : TangleSkeleton where
  circles := 0
  arcs := n
  top := n
  bottom := n
  ends := (Equiv.prodComm _ _).trans <| (Equiv.boolProdEquivSum _).trans <|
    (Equiv.sumComm _ _).trans <| Equiv.sumCongr σ (Equiv.refl _)

namespace Tangle

/-- Curves `s ↦ (x k s, y k s, z s)` for `k < n` that make up a tangle in the box of width
`n + 1` and height `1`: the curve `k` starts at `(k + 1, 0, 0)` and ends at `(perm k + 1, 0, 1)`,
stays inside the box in between and is regular, and the curves are embedded and disjoint. -/
structure Strands (n : ℕ) where
  /-- The top end point of each strand. -/
  perm : Equiv.Perm (Fin n)
  /-- The coordinate `x` of the strands. -/
  x : Fin n → ℝ → ℝ
  /-- The coordinate `y` of the strands, the distance from the plane of the picture. -/
  y : Fin n → ℝ → ℝ
  /-- The height, common to the strands. -/
  z : ℝ → ℝ
  contDiff_x : ∀ k, ContDiff ℝ ∞ (x k)
  contDiff_y : ∀ k, ContDiff ℝ ∞ (y k)
  contDiff_z : ContDiff ℝ ∞ z
  x_zero : ∀ k, x k 0 = (k : ℕ) + 1
  x_one : ∀ k, x k 1 = (perm k : ℕ) + 1
  y_zero : ∀ k, y k 0 = 0
  y_one : ∀ k, y k 1 = 0
  z_zero : z 0 = 0
  z_one : z 1 = 1
  mem : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 1,
    x k s ∈ Ioo (0 : ℝ) (n + 1) ∧ y k s ∈ Ioo (-1 : ℝ) 1 ∧ z s ∈ Ioo (0 : ℝ) 1
  regular : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, deriv (x k) s ≠ 0 ∨ deriv (y k) s ≠ 0 ∨ deriv z s ≠ 0
  injective : ∀ k l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    x k s = x l t → y k s = y l t → z s = z t → k = l ∧ s = t

namespace Strands

variable {n : ℕ} (S : Strands n)

/-- The velocity of a strand. -/
theorem hasDerivAt_vec (k : Fin n) (s : ℝ) :
    HasDerivAt (fun s => (!₂[S.x k s, S.y k s, S.z s] : EuclideanSpace ℝ (Fin 3)))
      !₂[deriv (S.x k) s, deriv (S.y k) s, deriv S.z s] s :=
  EuclideanSurface.hasDerivAt_vec3
    ((S.contDiff_x k).differentiable (by simp)).differentiableAt.hasDerivAt
    ((S.contDiff_y k).differentiable (by simp)).differentiableAt.hasDerivAt
    (S.contDiff_z.differentiable (by simp)).differentiableAt.hasDerivAt

/-- The tangle of the strands. -/
def toTangle : Tangle (TangleSkeleton.permStrands S.perm) where
  width := n + 1
  height := 1
  width_pos := by positivity
  height_pos := one_pos
  circ i := i.elim0
  arc k s := !₂[S.x k s, S.y k s, S.z s]
  circ_contDiff i := i.elim0
  arc_contDiff k := contDiff_vec3 (S.contDiff_x k) (S.contDiff_y k) S.contDiff_z
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero k s hs h := by
    rw [(S.hasDerivAt_vec k s).deriv] at h
    have h0 : deriv (S.x k) s = 0 := by simpa using congrArg (· 0) h
    have h1 : deriv (S.y k) s = 0 := by simpa using congrArg (· 1) h
    have h2 : deriv S.z s = 0 := by simpa using congrArg (· 2) h
    rcases S.regular k s hs with h' | h' | h'
    · exact h' h0
    · exact h' h1
    · exact h' h2
  injective := by
    rintro (⟨i, _⟩ | ⟨k, s, hs⟩) (⟨i', _⟩ | ⟨l, t, ht⟩) h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · simp only [Sum.elim_inr] at h
      obtain ⟨rfl, rfl⟩ := S.injective k l s hs t ht (by simpa using congrArg (· 0) h)
        (by simpa using congrArg (· 1) h) (by simpa using congrArg (· 2) h)
      rfl
  topX k := (k : ℕ) + 1
  bottomX k := (k : ℕ) + 1
  topX_strictMono _ _ hab := (add_lt_add_iff_right 1).2 (Nat.cast_lt.2 hab)
  bottomX_strictMono _ _ hab := (add_lt_add_iff_right 1).2 (Nat.cast_lt.2 hab)
  topX_mem k := by
    have hk : ((k : ℕ) : ℝ) < n := by exact_mod_cast k.isLt
    exact ⟨by positivity, by linarith⟩
  bottomX_mem k := by
    have hk : ((k : ℕ) : ℝ) < n := by exact_mod_cast k.isLt
    exact ⟨by positivity, by linarith⟩
  arc_end k b := by
    change Fin n at k
    cases b
    · show !₂[S.x k 0, S.y k 0, S.z 0] = !₂[((k : ℕ) : ℝ) + 1, 0, 0]
      rw [S.x_zero, S.y_zero, S.z_zero]
    · show !₂[S.x k 1, S.y k 1, S.z 1] = !₂[((S.perm k : ℕ) : ℝ) + 1, 0, 1]
      rw [S.x_one, S.y_one, S.z_one]
  circ_mem i := i.elim0
  arc_mem k s hs := S.mem k s hs

/-- The arcs of the tangle of the strands. -/
theorem toTangle_arc (k : Fin n) (s : ℝ) :
    S.toTangle.arc k s = !₂[S.x k s, S.y k s, S.z s] :=
  rfl

/-- The velocity of the arcs of the tangle of the strands. -/
theorem deriv_toTangle_arc (k : Fin n) (s : ℝ) :
    deriv (S.toTangle.arc k) s = !₂[deriv (S.x k) s, deriv (S.y k) s, deriv S.z s] :=
  (S.hasDerivAt_vec k s).deriv

/-- A point of the skeleton of the strands lies on an arc. -/
theorem exists_eq_inr (p : (TangleSkeleton.permStrands S.perm).Point) :
    ∃ (k : Fin n) (s : unitInterval), p = .inr (k, s) := by
  rcases p with ⟨i, _⟩ | ⟨k, s⟩
  · exact i.elim0
  · exact ⟨k, s, rfl⟩

end Strands

/-! ### Two strands, one of them bowed towards the other -/

/-- The strands `s ↦ (1, 0, s)` and `s ↦ (2 - 2 sin² u · s (1 - s), s (1 - s), s)`. The second
strand is bowed towards the first by at most `1/2`; their pictures in the `(x, z)`-plane do not
meet. -/
def bowedStrands (u : ℝ) : Strands 2 where
  perm := 1
  x k s := (k : ℕ) + 1 - 2 * Real.sin u ^ 2 * (k : ℕ) * (s * (1 - s))
  y k s := (k : ℕ) * (s * (1 - s))
  z s := s
  contDiff_x _ := by fun_prop
  contDiff_y _ := by fun_prop
  contDiff_z := contDiff_id
  x_zero k := by simp
  x_one k := by simp
  y_zero _ := by simp
  y_one _ := by simp
  z_zero := rfl
  z_one := rfl
  mem k s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hq : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have hu : Real.sin u ^ 2 * (s * (1 - s)) ≤ 1 / 4 := by
      nlinarith [Real.sin_sq_le_one u, sq_nonneg (Real.sin u)]
    have hu' : 0 ≤ Real.sin u ^ 2 * (s * (1 - s)) := by positivity
    refine ⟨?_, ?_, h0, h1⟩
    · fin_cases k <;> constructor <;> norm_num <;> linarith
    · fin_cases k <;> constructor <;> norm_num <;> linarith
  regular _ s _ := Or.inr (Or.inr (by simp))
  injective k l s _ t _ hx hy hz := by
    obtain rfl : s = t := hz
    refine ⟨Fin.ext (Nat.cast_injective (R := ℝ) ?_), rfl⟩
    linear_combination hx + 2 * Real.sin u ^ 2 * hy

/-- The arcs of the bowed strands depend smoothly on the parameter and on the point. -/
theorem contDiff_bowedStrands_arc (k : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (bowedStrands p.1).toTangle.arc k p.2 := by
  show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
    (!₂[(k : ℕ) + 1 - 2 * Real.sin p.1 ^ 2 * (k : ℕ) * (p.2 * (1 - p.2)),
      (k : ℕ) * (p.2 * (1 - p.2)), p.2] : EuclideanSpace ℝ (Fin 3))
  exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

/-- The bowed strands rise at unit speed. -/
theorem deriv_bowedStrands_arc_two (u : ℝ) (k : Fin 2) (s : ℝ) :
    deriv ((bowedStrands u).toTangle.arc k) s 2 = 1 := by
  rw [Strands.deriv_toTangle_arc]
  exact (hasDerivAt_id' s).deriv

/-- Two points of the bowed strands over one point of the `(x, z)`-plane are equal. -/
theorem bowedStrands_eq_of_picture_eq (u : ℝ)
    (p q : (TangleSkeleton.permStrands (bowedStrands u).perm).Point)
    (hx : (bowedStrands u).toTangle.toFun p 0 = (bowedStrands u).toTangle.toFun q 0)
    (hz : (bowedStrands u).toTangle.toFun p 2 = (bowedStrands u).toTangle.toFun q 2) : p = q := by
  obtain ⟨k, s, rfl⟩ := (bowedStrands u).exists_eq_inr p
  obtain ⟨l, t, rfl⟩ := (bowedStrands u).exists_eq_inr q
  obtain rfl : s = t := Subtype.ext hz
  have hx' : ((k : ℕ) : ℝ) + 1 - 2 * Real.sin u ^ 2 * (k : ℕ) * ((s : ℝ) * (1 - s)) =
      ((l : ℕ) : ℝ) + 1 - 2 * Real.sin u ^ 2 * (l : ℕ) * ((s : ℝ) * (1 - s)) := hx
  have hq : (s : ℝ) * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]
  have hq0 : 0 ≤ (s : ℝ) * (1 - s) := mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)
  have hpos : 0 < 1 - 2 * Real.sin u ^ 2 * ((s : ℝ) * (1 - s)) := by
    nlinarith [Real.sin_sq_le_one u, sq_nonneg (Real.sin u)]
  have h0 : (((k : ℕ) : ℝ) - (l : ℕ)) * (1 - 2 * Real.sin u ^ 2 * ((s : ℝ) * (1 - s))) = 0 := by
    linear_combination hx'
  rcases mul_eq_zero.1 h0 with h | h
  · rw [show k = l from Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h))]
  · exact absurd h hpos.ne'

/-! ### A strand with a cusp in its picture -/

/-- The depth `s ↦ s² (1 - s)` has the derivative `2 s - 3 s²`. -/
theorem hasDerivAt_sq_mul_one_sub (s : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ 2 * (1 - s)) (2 * s - 3 * s ^ 2) s :=
  (((hasDerivAt_id' s).fun_pow 2).mul ((hasDerivAt_id' s).const_sub 1)).congr_deriv (by
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring)

/-- The height `s ↦ 1/2 + 4 (s - 1/2)³` has the derivative `12 (s - 1/2)²`. -/
theorem hasDerivAt_cubicHeight (s : ℝ) :
    HasDerivAt (fun s : ℝ => 1 / 2 + 4 * (s - 1 / 2) ^ 3) (12 * (s - 1 / 2) ^ 2) s :=
  (((((hasDerivAt_id' s).sub_const (1 / 2)).fun_pow 3).const_mul 4).const_add
    (1 / 2)).congr_deriv (by
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    ring)

/-- The strand `s ↦ (1 - s (1 - s), s² (1 - s), 1/2 + 4 (s - 1/2)³)` from `(1, 0, 0)` to
`(1, 0, 1)`. At its middle `(3/4, 1/8, 1/2)` the velocity is `(0, 1/4, 0)`, the direction of the
viewer, and the picture `u ↦ (3/4 + u², 1/2 + 4 u³)` in the `(x, z)`-plane has a cusp. -/
def cuspStrand : Strands 1 where
  perm := 1
  x _ s := 1 - s * (1 - s)
  y _ s := s ^ 2 * (1 - s)
  z s := 1 / 2 + 4 * (s - 1 / 2) ^ 3
  contDiff_x _ := by fun_prop
  contDiff_y _ := by fun_prop
  contDiff_z := by fun_prop
  x_zero k := by simp [Fin.val_eq_zero]
  x_one k := by simp [Fin.val_eq_zero]
  y_zero _ := by norm_num
  y_one _ := by norm_num
  z_zero := by norm_num
  z_one := by norm_num
  mem _ s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hq : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have hz : 1 / 2 + 4 * (s - 1 / 2) ^ 3 = s * ((2 * s - 3 / 2) ^ 2 + 3 / 4) := by ring
    have hz' : 1 - (1 / 2 + 4 * (s - 1 / 2) ^ 3) = (1 - s) * ((2 * s - 1 / 2) ^ 2 + 3 / 4) := by
      ring
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · nlinarith
    · norm_num
      linarith
    · nlinarith [mul_pos h0 hq]
    · nlinarith [mul_pos h0 hq]
    · rw [hz]
      positivity
    · rw [← sub_pos, hz']
      exact mul_pos (sub_pos.2 h1) (by positivity)
  regular _ s _ := by
    rw [(hasDerivAt_sq_mul_one_sub s).deriv, (hasDerivAt_cubicHeight s).deriv]
    by_cases h : s = 1 / 2
    · right
      left
      rw [h]
      norm_num
    · right
      right
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.2 h))
  injective k l s _ t _ _ _ h := by
    refine ⟨Subsingleton.elim k l, ?_⟩
    have h3 : (s - 1 / 2) ^ 3 = (t - 1 / 2) ^ 3 := by linarith
    have h1 := (Odd.strictMono_pow (by decide : Odd 3)).injective h3
    linarith

/-- The velocity of the strand with a cusp. -/
theorem deriv_cuspStrand_arc (k : Fin 1) (s : ℝ) :
    deriv (cuspStrand.toTangle.arc k) s =
      !₂[-(1 - 2 * s), 2 * s - 3 * s ^ 2, 12 * (s - 1 / 2) ^ 2] := by
  rw [Strands.deriv_toTangle_arc, show deriv (cuspStrand.x k) s = -(1 - 2 * s) from
    ((hasDerivAt_mul_one_sub s).const_sub 1).deriv, show deriv (cuspStrand.y k) s =
    2 * s - 3 * s ^ 2 from (hasDerivAt_sq_mul_one_sub s).deriv, show deriv cuspStrand.z s =
    12 * (s - 1 / 2) ^ 2 from (hasDerivAt_cubicHeight s).deriv]

/-- Two points of the strand with a cusp at one height are equal. -/
theorem cuspStrand_eq_of_apply_two_eq (p q : (TangleSkeleton.permStrands cuspStrand.perm).Point)
    (h : cuspStrand.toTangle.toFun p 2 = cuspStrand.toTangle.toFun q 2) : p = q := by
  obtain ⟨k, s, rfl⟩ := cuspStrand.exists_eq_inr p
  obtain ⟨l, t, rfl⟩ := cuspStrand.exists_eq_inr q
  obtain rfl : k = l := Subsingleton.elim (α := Fin 1) k l
  have h3 : ((s : ℝ) - 1 / 2) ^ 3 = ((t : ℝ) - 1 / 2) ^ 3 := by
    have h' : 1 / 2 + 4 * ((s : ℝ) - 1 / 2) ^ 3 = 1 / 2 + 4 * ((t : ℝ) - 1 / 2) ^ 3 := h
    linarith
  have h1 := (Odd.strictMono_pow (by decide : Odd 3)).injective h3
  rw [show s = t from Subtype.ext (by linarith)]

/-! ### Two strands whose pictures touch -/

/-- The strands `s ↦ (1, 0, s)` and `s ↦ (2 - 4 s (1 - s), s (1 - s), s)`. Their pictures in the
`(x, z)`-plane, a vertical segment and a parabola, touch at `(1, 1/2)` and meet nowhere else. -/
def tangentStrands : Strands 2 where
  perm := 1
  x k s := (k : ℕ) + 1 - 4 * (k : ℕ) * (s * (1 - s))
  y k s := (k : ℕ) * (s * (1 - s))
  z s := s
  contDiff_x _ := by fun_prop
  contDiff_y _ := by fun_prop
  contDiff_z := contDiff_id
  x_zero k := by simp
  x_one k := by simp
  y_zero _ := by simp
  y_one _ := by simp
  z_zero := rfl
  z_one := rfl
  mem k s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hq : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    refine ⟨?_, ?_, h0, h1⟩
    · fin_cases k <;> constructor <;> norm_num <;> linarith
    · fin_cases k <;> constructor <;> norm_num <;> linarith
  regular _ s _ := Or.inr (Or.inr (by simp))
  injective k l s _ t _ hx hy hz := by
    obtain rfl : s = t := hz
    refine ⟨Fin.ext (Nat.cast_injective (R := ℝ) ?_), rfl⟩
    linarith

/-- The velocity of the strands whose pictures touch. -/
theorem deriv_tangentStrands_arc (k : Fin 2) (s : ℝ) :
    deriv (tangentStrands.toTangle.arc k) s =
      !₂[-(4 * (k : ℕ) * (1 - 2 * s)), (k : ℕ) * (1 - 2 * s), 1] := by
  rw [Strands.deriv_toTangle_arc, show deriv (tangentStrands.x k) s =
    -(4 * (k : ℕ) * (1 - 2 * s)) from (((hasDerivAt_mul_one_sub s).const_mul
      (4 * ((k : ℕ) : ℝ))).const_sub (((k : ℕ) : ℝ) + 1)).deriv,
    show deriv (tangentStrands.y k) s = (k : ℕ) * (1 - 2 * s) from
      ((hasDerivAt_mul_one_sub s).const_mul ((k : ℕ) : ℝ)).deriv,
    show deriv tangentStrands.z s = 1 from (hasDerivAt_id' s).deriv]

/-- Two points of the strands whose pictures touch lie over one point of the `(x, z)`-plane
exactly when they have one parameter and are equal or the middles of the strands. -/
theorem tangentStrands_picture_eq_iff (k l : Fin 2) (s t : unitInterval) :
    tangentStrands.toTangle.toFun (.inr (k, s)) 0 = tangentStrands.toTangle.toFun (.inr (l, t)) 0 ∧
        tangentStrands.toTangle.toFun (.inr (k, s)) 2 =
          tangentStrands.toTangle.toFun (.inr (l, t)) 2 ↔
      s = t ∧ (k = l ∨ (s : ℝ) = 1 / 2) := by
  constructor
  · rintro ⟨hx, hz⟩
    obtain rfl : s = t := Subtype.ext hz
    refine ⟨rfl, ?_⟩
    have hx' : ((k : ℕ) : ℝ) + 1 - 4 * (k : ℕ) * ((s : ℝ) * (1 - s)) =
        ((l : ℕ) : ℝ) + 1 - 4 * (l : ℕ) * ((s : ℝ) * (1 - s)) := hx
    have h0 : (((k : ℕ) : ℝ) - (l : ℕ)) * (1 - 2 * (s : ℝ)) ^ 2 = 0 := by linear_combination hx'
    rcases mul_eq_zero.1 h0 with h | h
    · exact .inl (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h)))
    · exact .inr (by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h])
  · rintro ⟨rfl, rfl | h⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, rfl⟩
      show ((k : ℕ) : ℝ) + 1 - 4 * (k : ℕ) * ((s : ℝ) * (1 - s)) =
        ((l : ℕ) : ℝ) + 1 - 4 * (l : ℕ) * ((s : ℝ) * (1 - s))
      rw [h]
      ring

/-! ### Three strands whose pictures pass through one point -/

/-- The strands `s ↦ (1 + 2 s, s (1 - s), s)`, `s ↦ (2, 0, s)` and
`s ↦ (3 - 2 s, - s (1 - s), s)`. Their pictures in the `(x, z)`-plane are three segments through
the point `(2, 1/2)`, with different directions, which meet nowhere else. -/
def tripleStrands : Strands 3 where
  perm := Fin.revPerm
  x k s := (k : ℕ) + 1 + 2 * (1 - (k : ℕ)) * s
  y k s := (1 - (k : ℕ)) * (s * (1 - s))
  z s := s
  contDiff_x _ := by fun_prop
  contDiff_y _ := by fun_prop
  contDiff_z := contDiff_id
  x_zero k := by simp
  x_one k := by
    fin_cases k <;> simp [Fin.revPerm] <;> norm_num
  y_zero _ := by simp
  y_one _ := by simp
  z_zero := rfl
  z_one := rfl
  mem k s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hq : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    refine ⟨?_, ?_, h0, h1⟩
    · fin_cases k <;> constructor <;> norm_num <;> linarith
    · fin_cases k <;> constructor <;> norm_num <;> linarith
  regular _ s _ := Or.inr (Or.inr (by simp))
  injective k l s _ t _ hx hy hz := by
    obtain rfl : s = t := hz
    refine ⟨Fin.ext (Nat.cast_injective (R := ℝ) ?_), rfl⟩
    linear_combination (1 - 2 * s) * hx - 4 * hy

/-- The velocity of the three strands. -/
theorem deriv_tripleStrands_arc (k : Fin 3) (s : ℝ) :
    deriv (tripleStrands.toTangle.arc k) s =
      !₂[2 * (1 - ((k : ℕ) : ℝ)), (1 - ((k : ℕ) : ℝ)) * (1 - 2 * s), 1] := by
  rw [Strands.deriv_toTangle_arc, show deriv (tripleStrands.x k) s = 2 * (1 - ((k : ℕ) : ℝ)) from
      (((hasDerivAt_id' s).const_mul (2 * (1 - ((k : ℕ) : ℝ)))).const_add
        (((k : ℕ) : ℝ) + 1)).deriv.trans (mul_one _),
    show deriv (tripleStrands.y k) s = (1 - ((k : ℕ) : ℝ)) * (1 - 2 * s) from
      ((hasDerivAt_mul_one_sub s).const_mul (1 - ((k : ℕ) : ℝ))).deriv,
    show deriv tripleStrands.z s = 1 from (hasDerivAt_id' s).deriv]

/-- Two points of the three strands lie over one point of the `(x, z)`-plane exactly when they
have one parameter and are equal or the middles of the strands. -/
theorem tripleStrands_picture_eq_iff (k l : Fin 3) (s t : unitInterval) :
    tripleStrands.toTangle.toFun (.inr (k, s)) 0 = tripleStrands.toTangle.toFun (.inr (l, t)) 0 ∧
        tripleStrands.toTangle.toFun (.inr (k, s)) 2 =
          tripleStrands.toTangle.toFun (.inr (l, t)) 2 ↔
      s = t ∧ (k = l ∨ (s : ℝ) = 1 / 2) := by
  constructor
  · rintro ⟨hx, hz⟩
    obtain rfl : s = t := Subtype.ext hz
    refine ⟨rfl, ?_⟩
    have hx' : ((k : ℕ) : ℝ) + 1 + 2 * (1 - (k : ℕ)) * (s : ℝ) =
        ((l : ℕ) : ℝ) + 1 + 2 * (1 - (l : ℕ)) * (s : ℝ) := hx
    have h0 : (((k : ℕ) : ℝ) - (l : ℕ)) * (1 - 2 * (s : ℝ)) = 0 := by linear_combination hx'
    rcases mul_eq_zero.1 h0 with h | h
    · exact .inl (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h)))
    · exact .inr (by linarith)
  · rintro ⟨rfl, rfl | h⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, rfl⟩
      show ((k : ℕ) : ℝ) + 1 + 2 * (1 - (k : ℕ)) * (s : ℝ) =
        ((l : ℕ) : ℝ) + 1 + 2 * (1 - (l : ℕ)) * (s : ℝ)
      rw [h]
      ring

end Tangle
