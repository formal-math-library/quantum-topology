/-
Three strands on the two sides of a triple point, among vertical strands.
-/
import Canon.Lemmas.TangleSkeleton.Strands

/-!
# A triple point among vertical strands

Of `m` strands, the strands `i`, `i + 1` and `i + 2` (numbered from `0`) are
`s ↦ (i + 1 + 2 s, s (1 - s), s)`, `s ↦ (i + 2 + 3/2 sin u · s (1 - s), 0, s)` and
`s ↦ (i + 3 - 2 s, - s (1 - s), s)`, and the other strands are vertical. They form a tangle for
every `u`. The pictures of the first and of the third of the three strands cross at
`(i + 2, 1/2)`; the picture of the middle one passes through this point when `sin u = 0`, to the
right of it when `sin u > 0` and to the left when `sin u < 0`: the two diagrams of a triple
point, a third Reidemeister move apart.

## Main definitions

* `Tangle.tripleX`, `Tangle.tripleY`: the coordinates `x` and `y` of the strands.
* `Tangle.triplePoint m i hi u`: the strands.
* `Tangle.triplePointTangle m i hi u`: their tangle.

## Main statements

* `Tangle.triplePointTangle_picture_eq_iff`: the points of the strands over one point of the
  plane.
* `Tangle.deriv_triplePointTangle_arc`: the velocity of the strands.
* `Tangle.triplePointTangle_transverse`: the pictures of two of the strands are nowhere
  tangent.
* `Tangle.fixedEndIsotopic_triplePointTangle`: the tangles of the family are isotopic with fixed
  end points.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Tangle

/-! ### The coordinates of the strands -/

/-- The coordinate `x` of the strand `k`: `k + 1 + 2 (1 - d) s + 3/2 σ d (2 - d) s (1 - s)` with
`d = k - i` for the strands `i`, `i + 1`, `i + 2`, and `k + 1` for the others. -/
def tripleX (i : ℕ) (σ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (k : ℝ) + 1 + if i ≤ k ∧ k < i + 3 then
    2 * (1 - ((k : ℝ) - i)) * s + 3 / 2 * σ * (((k : ℝ) - i) * (2 - ((k : ℝ) - i))) * (s * (1 - s))
  else 0

/-- The coordinate `y` of the strand `k`: `(1 - d) s (1 - s)` with `d = k - i` for the strands
`i`, `i + 1`, `i + 2`, and `0` for the others. -/
def tripleY (i k : ℕ) (s : ℝ) : ℝ :=
  if i ≤ k ∧ k < i + 3 then (1 - ((k : ℝ) - i)) * (s * (1 - s)) else 0

theorem tripleX_of_mem {i k : ℕ} (hk : i ≤ k ∧ k < i + 3) (σ s : ℝ) :
    tripleX i σ k s = (k : ℝ) + 1 + (2 * (1 - ((k : ℝ) - i)) * s +
      3 / 2 * σ * (((k : ℝ) - i) * (2 - ((k : ℝ) - i))) * (s * (1 - s))) := by
  rw [tripleX, if_pos hk]

theorem tripleX_of_notMem {i k : ℕ} (hk : ¬ (i ≤ k ∧ k < i + 3)) (σ s : ℝ) :
    tripleX i σ k s = (k : ℝ) + 1 := by
  rw [tripleX, if_neg hk, add_zero]

theorem tripleY_of_mem {i k : ℕ} (hk : i ≤ k ∧ k < i + 3) (s : ℝ) :
    tripleY i k s = (1 - ((k : ℝ) - i)) * (s * (1 - s)) := by
  rw [tripleY, if_pos hk]

theorem tripleY_of_notMem {i k : ℕ} (hk : ¬ (i ≤ k ∧ k < i + 3)) (s : ℝ) :
    tripleY i k s = 0 := by
  rw [tripleY, if_neg hk]

/-- The three strands stay between `x = i + 1` and `x = i + 3`. -/
theorem tripleX_mem_Icc {i k : ℕ} (hk : i ≤ k ∧ k < i + 3) {σ s : ℝ} (hσ : |σ| ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : tripleX i σ k s ∈ Icc ((i : ℝ) + 1) (i + 3) := by
  obtain ⟨h0, h1⟩ := hs
  obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσ
  have hq : 0 ≤ s * (1 - s) := mul_nonneg h0 (sub_nonneg.2 h1)
  have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hb1 : σ * (s * (1 - s)) ≤ 1 / 4 := by nlinarith
  have hb2 : -(1 / 4) ≤ σ * (s * (1 - s)) := by nlinarith
  rw [tripleX_of_mem hk]
  obtain h | h | h : k = i ∨ k = i + 1 ∨ k = i + 2 := by omega
  · subst h
    constructor <;> nlinarith
  · subst h
    push_cast
    constructor <;> nlinarith
  · subst h
    push_cast
    constructor <;> nlinarith

/-- A vertical strand stands to the left of `x = i + 1` or to the right of `x = i + 3`. -/
theorem tripleX_notMem_Icc {i k : ℕ} (hk : ¬ (i ≤ k ∧ k < i + 3)) (σ s : ℝ) :
    tripleX i σ k s ∉ Icc ((i : ℝ) + 1) (i + 3) := by
  rw [tripleX_of_notMem hk]
  rintro ⟨h1, h2⟩
  rcases (by omega : k + 1 ≤ i ∨ i + 4 ≤ k + 1) with h | h
  · have h' : ((k : ℝ) + 1) ≤ i := by exact_mod_cast h
    linarith
  · have h' : ((i : ℝ) + 4) ≤ (k : ℝ) + 1 := by exact_mod_cast h
    linarith

/-- Two of the strands with one parameter are over one point of the plane only when they are
equal or both belong to the three strands and `1 - 2 s + 3/2 σ (2 - d - d') s (1 - s) = 0`. -/
theorem tripleX_eq_iff {i k l : ℕ} {σ s : ℝ} (hσ : |σ| ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    tripleX i σ k s = tripleX i σ l s ↔
      k = l ∨ ((i ≤ k ∧ k < i + 3) ∧ (i ≤ l ∧ l < i + 3) ∧ 1 - 2 * s +
        3 / 2 * σ * (2 - ((k : ℝ) - i) - ((l : ℝ) - i)) * (s * (1 - s)) = 0) := by
  constructor
  · intro hx
    by_cases hkl : k = l
    · exact .inl hkl
    right
    by_cases hk : i ≤ k ∧ k < i + 3 <;> by_cases hl : i ≤ l ∧ l < i + 3
    · refine ⟨hk, hl, ?_⟩
      rw [tripleX_of_mem hk, tripleX_of_mem hl] at hx
      have h0 : ((k : ℝ) - l) * (1 - 2 * s +
          3 / 2 * σ * (2 - ((k : ℝ) - i) - ((l : ℝ) - i)) * (s * (1 - s))) = 0 := by
        linear_combination hx
      exact (mul_eq_zero.1 h0).resolve_left fun e => hkl (Nat.cast_injective (sub_eq_zero.1 e))
    · exact absurd (hx ▸ tripleX_mem_Icc hk hσ hs) (tripleX_notMem_Icc hl σ s)
    · exact absurd (hx ▸ tripleX_mem_Icc hl hσ hs) (tripleX_notMem_Icc hk σ s)
    · rw [tripleX_of_notMem hk, tripleX_of_notMem hl] at hx
      exact absurd (Nat.cast_injective (add_right_cancel hx)) hkl
  · rintro (rfl | ⟨hk, hl, h⟩)
    · rfl
    · rw [tripleX_of_mem hk, tripleX_of_mem hl]
      linear_combination ((k : ℝ) - l) * h

/-- Two of the strands do not meet: points with one parameter and the same coordinates `x` and
`y` lie on one strand. -/
theorem eq_of_tripleX_eq_of_tripleY_eq {i k l : ℕ} {σ s : ℝ} (hσ : |σ| ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hx : tripleX i σ k s = tripleX i σ l s)
    (hy : tripleY i k s = tripleY i l s) : k = l := by
  rcases (tripleX_eq_iff hσ hs).1 hx with h | ⟨hk, hl, -⟩
  · exact h
  · rw [tripleX_of_mem hk, tripleX_of_mem hl] at hx
    rw [tripleY_of_mem hk, tripleY_of_mem hl] at hy
    refine Nat.cast_injective (R := ℝ) ?_
    linear_combination (1 - 2 * s) * hx -
      (4 - 3 / 2 * σ * (2 - ((k : ℝ) - i) - ((l : ℝ) - i)) * (1 - 2 * s)) * hy

/-- The derivative of the coordinate `x` of a strand. -/
theorem hasDerivAt_tripleX (i : ℕ) (σ : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (tripleX i σ k) (if i ≤ k ∧ k < i + 3 then
      2 * (1 - ((k : ℝ) - i)) + 3 / 2 * σ * (((k : ℝ) - i) * (2 - ((k : ℝ) - i))) * (1 - 2 * s)
    else 0) s := by
  by_cases hk : i ≤ k ∧ k < i + 3
  · rw [if_pos hk, show tripleX i σ k = fun s => (k : ℝ) + 1 + (2 * (1 - ((k : ℝ) - i)) * s +
      3 / 2 * σ * (((k : ℝ) - i) * (2 - ((k : ℝ) - i))) * (s * (1 - s))) from
        funext (tripleX_of_mem hk σ)]
    have h := ((((hasDerivAt_id' s).const_mul (2 * (1 - ((k : ℝ) - i)))).add
      ((hasDerivAt_mul_one_sub s).const_mul
        (3 / 2 * σ * (((k : ℝ) - i) * (2 - ((k : ℝ) - i)))))).const_add ((k : ℝ) + 1))
    rw [mul_one] at h
    exact h
  · rw [if_neg hk, show tripleX i σ k = fun _ => (k : ℝ) + 1 from
      funext (tripleX_of_notMem hk σ)]
    exact hasDerivAt_const s _

/-- The derivative of the coordinate `y` of a strand. -/
theorem hasDerivAt_tripleY (i k : ℕ) (s : ℝ) :
    HasDerivAt (tripleY i k)
      (if i ≤ k ∧ k < i + 3 then (1 - ((k : ℝ) - i)) * (1 - 2 * s) else 0) s := by
  by_cases hk : i ≤ k ∧ k < i + 3
  · rw [if_pos hk, show tripleY i k = fun s => (1 - ((k : ℝ) - i)) * (s * (1 - s)) from
      funext (tripleY_of_mem hk)]
    exact (hasDerivAt_mul_one_sub s).const_mul _
  · rw [if_neg hk, show tripleY i k = fun _ => (0 : ℝ) from funext (tripleY_of_notMem hk)]
    exact hasDerivAt_const s _

/-- The coordinate `x` of the strands depends smoothly on the parameters. -/
theorem contDiff_tripleX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i k : ℕ)
    {σ s : E → ℝ} (hσ : ContDiff ℝ ∞ σ) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ fun p => tripleX i (σ p) k (s p) := by
  unfold tripleX
  split_ifs <;> fun_prop

/-- The coordinate `y` of the strands depends smoothly on the parameter. -/
theorem contDiff_tripleY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i k : ℕ)
    {s : E → ℝ} (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ fun p => tripleY i k (s p) := by
  unfold tripleY
  split_ifs <;> fun_prop

/-! ### The strands and their tangle -/

/-- The permutation of the upper end points: the first and the third of the three strands
change places. -/
def triplePointPerm (m i : ℕ) (hi : i + 3 ≤ m) : Equiv.Perm (Fin m) :=
  Equiv.swap ⟨i, by omega⟩ ⟨i + 2, by omega⟩

/-- The upper end point of a strand. -/
theorem tripleX_one (m i : ℕ) (hi : i + 3 ≤ m) (σ : ℝ) (k : Fin m) :
    tripleX i σ k 1 = ((triplePointPerm m i hi k : Fin m) : ℕ) + 1 := by
  unfold triplePointPerm
  rw [Equiv.swap_apply_def]
  by_cases hk : i ≤ (k : ℕ) ∧ (k : ℕ) < i + 3
  · rw [tripleX_of_mem hk]
    obtain h | h | h : (k : ℕ) = i ∨ (k : ℕ) = i + 1 ∨ (k : ℕ) = i + 2 := by omega
    · rw [if_pos (Fin.ext h), h]
      push_cast
      ring
    · rw [if_neg (fun e => by have e' := congrArg Fin.val e; simp only at e'; omega),
        if_neg (fun e => by have e' := congrArg Fin.val e; simp only at e'; omega), h]
      push_cast
      ring
    · rw [if_neg (fun e => by have e' := congrArg Fin.val e; simp only at e'; omega),
        if_pos (Fin.ext h), h]
      push_cast
      ring
  · rw [tripleX_of_notMem hk,
      if_neg (fun e => hk (by have e' := congrArg Fin.val e; simp only at e'; omega)),
      if_neg (fun e => hk (by have e' := congrArg Fin.val e; simp only at e'; omega))]

/-- The `m` strands of which the strands `i`, `i + 1`, `i + 2` are
`s ↦ (i + 1 + 2 s, s (1 - s), s)`, `s ↦ (i + 2 + 3/2 sin u · s (1 - s), 0, s)` and
`s ↦ (i + 3 - 2 s, - s (1 - s), s)` and the others are vertical. -/
def triplePoint (m i : ℕ) (hi : i + 3 ≤ m) (u : ℝ) : Strands m where
  perm := triplePointPerm m i hi
  x k s := tripleX i (Real.sin u) k s
  y k s := tripleY i k s
  z s := s
  contDiff_x k := contDiff_tripleX i k contDiff_const contDiff_id
  contDiff_y k := contDiff_tripleY i k contDiff_id
  contDiff_z := contDiff_id
  x_zero k := by simp [tripleX]
  x_one k := tripleX_one m i hi (Real.sin u) k
  y_zero k := by simp [tripleY]
  y_one k := by simp [tripleY]
  z_zero := rfl
  z_one := rfl
  mem k s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hq : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have hkm : ((k : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    have him : (i : ℝ) + 3 ≤ m := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    by_cases hk : i ≤ (k : ℕ) ∧ (k : ℕ) < i + 3
    · have hx := tripleX_mem_Icc hk (abs_le.2 ⟨Real.neg_one_le_sin u, Real.sin_le_one u⟩)
        ⟨h0.le, h1.le⟩
      have hd0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) - i := sub_nonneg.2 (by exact_mod_cast hk.1)
      have hd2 : ((k : ℕ) : ℝ) - i ≤ 2 := by
        have : ((k : ℕ) : ℝ) + 1 ≤ (i : ℝ) + 3 := by exact_mod_cast hk.2
        linarith
      rw [tripleY_of_mem hk]
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨?_, ?_⟩, h0, h1⟩ <;> nlinarith
    · rw [tripleX_of_notMem hk, tripleY_of_notMem hk]
      exact ⟨⟨by positivity, by linarith⟩, ⟨by norm_num, by norm_num⟩, h0, h1⟩
  regular _ s _ := Or.inr (Or.inr (by simp))
  injective k l s hs t _ hx hy hz := by
    obtain rfl : s = t := hz
    exact ⟨Fin.ext (eq_of_tripleX_eq_of_tripleY_eq
      (abs_le.2 ⟨Real.neg_one_le_sin u, Real.sin_le_one u⟩) hs hx hy), rfl⟩

/-- The tangle of the strands, on the skeleton of `m` arcs from the bottom to the top of which
the first and the third of the three strands change places. -/
def triplePointTangle (m i : ℕ) (hi : i + 3 ≤ m) (u : ℝ) :
    Tangle (TangleSkeleton.permStrands (triplePointPerm m i hi)) :=
  (triplePoint m i hi u).toTangle

variable {m i : ℕ} (hi : i + 3 ≤ m)

/-- The points of the strands. -/
theorem triplePointTangle_toFun (u : ℝ) (k : Fin m) (s : unitInterval) :
    (triplePointTangle m i hi u).toFun (.inr (k, s)) =
      !₂[tripleX i (Real.sin u) k s, tripleY i k s, s] :=
  rfl

/-- The tangles of the strands lie in one box and have the same end points. -/
theorem triplePointTangle_box (u u' : ℝ) :
    (triplePointTangle m i hi u).width = (triplePointTangle m i hi u').width ∧
      (triplePointTangle m i hi u).height = (triplePointTangle m i hi u').height ∧
      (triplePointTangle m i hi u).topX = (triplePointTangle m i hi u').topX ∧
      (triplePointTangle m i hi u).bottomX = (triplePointTangle m i hi u').bottomX := by
  have key : ∀ S : Strands m, S.toTangle.width = (m : ℝ) + 1 ∧ S.toTangle.height = 1 ∧
      (∀ k, S.toTangle.topX k = ((k : ℕ) : ℝ) + 1) ∧
      ∀ k, S.toTangle.bottomX k = ((k : ℕ) : ℝ) + 1 := fun S =>
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨a1, a2, a3, a4⟩ := key (triplePoint m i hi u)
  obtain ⟨b1, b2, b3, b4⟩ := key (triplePoint m i hi u')
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, funext fun k => (a3 k).trans (b3 k).symm,
    funext fun k => (a4 k).trans (b4 k).symm⟩

/-- A point of the skeleton of the strands lies on an arc. -/
theorem triplePointTangle_exists_eq_inr
    (p : (TangleSkeleton.permStrands (triplePointPerm m i hi)).Point) :
    ∃ (k : Fin m) (s : unitInterval), p = .inr (k, s) := by
  rcases p with ⟨j, _⟩ | ⟨k, s⟩
  · exact j.elim0
  · exact ⟨k, s, rfl⟩

/-- The arcs of the strands depend smoothly on the point and on the parameter, which runs from
`u` to `u'`. -/
theorem contDiff_triplePointTangle_arc (u u' : ℝ) (k : Fin m) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (triplePointTangle m i hi (u + p.1 * (u' - u))).arc k p.2 := by
  show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
    (!₂[tripleX i (Real.sin (u + p.1 * (u' - u))) k p.2, tripleY i k p.2, p.2] :
      EuclideanSpace ℝ (Fin 3))
  exact contDiff_vec3 (contDiff_tripleX i k (by fun_prop) contDiff_snd)
    (contDiff_tripleY i k contDiff_snd) contDiff_snd

/-- The tangles of the strands are isotopic with fixed end points: the family over the
parameters between `u` and `u'` joins them. -/
theorem fixedEndIsotopic_triplePointTangle (u u' : ℝ) :
    (triplePointTangle m i hi u).FixedEndIsotopic (triplePointTangle m i hi u') := by
  refine ⟨fun v => triplePointTangle m i hi (u + v * (u' - u)), ?_, ?_,
    fun v => triplePointTangle_box hi _ _, fun j => j.elim0,
    contDiff_triplePointTangle_arc hi u u'⟩
  · show triplePointTangle m i hi (u + 0 * (u' - u)) = triplePointTangle m i hi u
    rw [zero_mul, add_zero]
  · show triplePointTangle m i hi (u + 1 * (u' - u)) = triplePointTangle m i hi u'
    rw [one_mul, add_sub_cancel]

/-- The velocity of the strands. -/
theorem deriv_triplePointTangle_arc (u : ℝ) (k : Fin m) (s : ℝ) :
    deriv ((triplePointTangle m i hi u).arc k) s =
      !₂[if i ≤ (k : ℕ) ∧ (k : ℕ) < i + 3 then 2 * (1 - (((k : ℕ) : ℝ) - i)) +
          3 / 2 * Real.sin u * ((((k : ℕ) : ℝ) - i) * (2 - (((k : ℕ) : ℝ) - i))) * (1 - 2 * s)
        else 0,
        if i ≤ (k : ℕ) ∧ (k : ℕ) < i + 3 then (1 - (((k : ℕ) : ℝ) - i)) * (1 - 2 * s) else 0,
        1] := by
  have e : deriv ((triplePointTangle m i hi u).arc k) s =
      !₂[deriv ((triplePoint m i hi u).x k) s, deriv ((triplePoint m i hi u).y k) s,
        deriv (triplePoint m i hi u).z s] :=
    (triplePoint m i hi u).deriv_toTangle_arc k s
  rw [e, show deriv ((triplePoint m i hi u).x k) s = _ from
      (hasDerivAt_tripleX i (Real.sin u) k s).deriv,
    show deriv ((triplePoint m i hi u).y k) s = _ from (hasDerivAt_tripleY i k s).deriv,
    show deriv (triplePoint m i hi u).z s = 1 from (hasDerivAt_id' s).deriv]

/-- Two points of the strands lie over one point of the `(x, z)`-plane exactly when they have
one parameter `s` and are equal or lie on two of the three strands, `k ≠ l`, with
`1 - 2 s + 3/2 sin u · (2 - (k - i) - (l - i)) · s (1 - s) = 0`. -/
theorem triplePointTangle_picture_eq_iff (u : ℝ) (k l : Fin m) (s t : unitInterval) :
    (triplePointTangle m i hi u).toFun (.inr (k, s)) 0 =
          (triplePointTangle m i hi u).toFun (.inr (l, t)) 0 ∧
        (triplePointTangle m i hi u).toFun (.inr (k, s)) 2 =
          (triplePointTangle m i hi u).toFun (.inr (l, t)) 2 ↔
      s = t ∧ (k = l ∨ ((i ≤ (k : ℕ) ∧ (k : ℕ) < i + 3) ∧ (i ≤ (l : ℕ) ∧ (l : ℕ) < i + 3) ∧
        1 - 2 * (s : ℝ) + 3 / 2 * Real.sin u *
          (2 - (((k : ℕ) : ℝ) - i) - (((l : ℕ) : ℝ) - i)) * ((s : ℝ) * (1 - s)) = 0)) := by
  have hσ : |Real.sin u| ≤ 1 := abs_le.2 ⟨Real.neg_one_le_sin u, Real.sin_le_one u⟩
  constructor
  · rintro ⟨hx, hz⟩
    obtain rfl : s = t := Subtype.ext hz
    have hx' : tripleX i (Real.sin u) k s = tripleX i (Real.sin u) l s := hx
    refine ⟨rfl, ?_⟩
    rcases (tripleX_eq_iff hσ s.2).1 hx' with h | h
    · exact .inl (Fin.ext h)
    · exact .inr h
  · rintro ⟨rfl, h⟩
    refine ⟨?_, rfl⟩
    show tripleX i (Real.sin u) k s = tripleX i (Real.sin u) l s
    refine (tripleX_eq_iff hσ s.2).2 ?_
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr h

/-- The pictures of two of the three strands are nowhere tangent to each other, for every
`u`. -/
theorem triplePointTangle_transverse (u : ℝ) {k l : Fin m} (hkl : k ≠ l)
    (hk : i ≤ (k : ℕ) ∧ (k : ℕ) < i + 3) (hl : i ≤ (l : ℕ) ∧ (l : ℕ) < i + 3) (s : unitInterval)
    (h : 1 - 2 * (s : ℝ) + 3 / 2 * Real.sin u *
      (2 - (((k : ℕ) : ℝ) - i) - (((l : ℕ) : ℝ) - i)) * ((s : ℝ) * (1 - s)) = 0) :
    deriv ((triplePointTangle m i hi u).arc k) s 0 *
        deriv ((triplePointTangle m i hi u).arc l) s 2 -
      deriv ((triplePointTangle m i hi u).arc k) s 2 *
        deriv ((triplePointTangle m i hi u).arc l) s 0 ≠ 0 := by
  rw [deriv_triplePointTangle_arc, deriv_triplePointTangle_arc, if_pos hk, if_pos hl]
  show (2 * (1 - (((k : ℕ) : ℝ) - i)) + 3 / 2 * Real.sin u *
        ((((k : ℕ) : ℝ) - i) * (2 - (((k : ℕ) : ℝ) - i))) * (1 - 2 * (s : ℝ))) * 1 -
      1 * (2 * (1 - (((l : ℕ) : ℝ) - i)) + 3 / 2 * Real.sin u *
        ((((l : ℕ) : ℝ) - i) * (2 - (((l : ℕ) : ℝ) - i))) * (1 - 2 * (s : ℝ))) ≠ 0
  have hkl' : ((k : ℕ) : ℝ) - (l : ℕ) ≠ 0 := fun e =>
    hkl (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 e)))
  have hq : 0 ≤ (s : ℝ) * (1 - s) := mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)
  intro e
  have e' : (((k : ℕ) : ℝ) - (l : ℕ)) * (-2 + 3 / 2 * Real.sin u *
      (2 - (((k : ℕ) : ℝ) - i) - (((l : ℕ) : ℝ) - i)) * (1 - 2 * (s : ℝ))) = 0 := by
    linear_combination e
  have e'' := (mul_eq_zero.1 e').resolve_left hkl'
  nlinarith [sq_nonneg (3 / 2 * Real.sin u * (2 - (((k : ℕ) : ℝ) - i) - (((l : ℕ) : ℝ) - i))),
    mul_nonneg (sq_nonneg (3 / 2 * Real.sin u *
      (2 - (((k : ℕ) : ℝ) - i) - (((l : ℕ) : ℝ) - i)))) hq]

end Tangle
