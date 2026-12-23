/-
The straight-line family between two tangles without closed components whose arcs have the same
heights: the strands `(1 - u) • T.arc i + u • T'.arc i`, the conditions under which they are the
arcs of a tangle for every `u` in `[0, 1]`, and the isotopy with free ends that the family gives,
for tangles and for framed tangles with the blackboard framing.
-/
import Canon.Tangle.Isotopy
import Canon.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.BlackboardFrame
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# The straight-line family between two tangles with the same heights

Two tangles `T` and `T'` without closed components, in the same box, are joined by the family of
strands `lineStrand T T' u i t = (1 - u) • T.arc i t + u • T'.arc i t`. When corresponding arcs
have the same height at every parameter, the heights do not change along the family, and two
conditions on the horizontal positions make every member a tangle:

* where the height of an arc is critical, the two arcs move in the same horizontal direction;
* two distinct points of `T` at the same height are in the same horizontal order in `T` and in
  `T'`, or lie over the same point of the plane `y = 0` in both and are in the same order in
  depth.

## Main results

* `TangleB.freeEndIsotopic_of_height_eq`: under these conditions `T` and `T'` are isotopic with
  free ends.
* `FramedTangleB.freeEndIsotopic_of_height_eq`: the same for framed tangles with the blackboard
  framing.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a : ℕ}

/-! ### A point between two real numbers -/

/-- A point between two real numbers of the same strict sign is not zero. -/
theorem lerp_ne_zero_of_mul_pos {x y u : ℝ} (h : 0 < x * y) (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * x + u * y ≠ 0 := by
  have key : ∀ p q : ℝ, 0 < p → 0 < q → 0 < (1 - u) * p + u * q := by
    intro p q hp hq
    rcases le_or_gt u (1 / 2) with h2 | h2
    · have h1 : 0 < (1 - u) * p := mul_pos (by linarith) hp
      have h3 : 0 ≤ u * q := mul_nonneg hu.1 hq.le
      linarith
    · have h1 : 0 ≤ (1 - u) * p := mul_nonneg (sub_nonneg.2 hu.2) hp.le
      have h3 : 0 < u * q := mul_pos (by linarith) hq
      linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact (key x y hx hy).ne'
  · have h1 := key (-x) (-y) (neg_pos.2 hx) (neg_pos.2 hy)
    intro h0
    linarith

/-! ### The strands of the straight-line family -/

/-- The point of parameter `t` on the `i`-th strand of the straight-line family from `T` to `T'`
at the time `u`: the point `(1 - u) • T.arc i t + u • T'.arc i t` of the line through the points
of parameter `t` on the `i`-th arcs of `T` and of `T'`. -/
noncomputable def lineStrand (T T' : TangleB a 0) (u : ℝ) (i : Fin a) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 - u) • T.arc i t + u • T'.arc i t

/-- The `x`-coordinate of a point of the straight-line family. -/
theorem lineStrand_fst (T T' : TangleB a 0) (u : ℝ) (i : Fin a) (t : ℝ) :
    (lineStrand T T' u i t).1 = (1 - u) * (T.arc i t).1 + u * (T'.arc i t).1 :=
  rfl

/-- The `y`-coordinate of a point of the straight-line family. -/
theorem lineStrand_snd_fst (T T' : TangleB a 0) (u : ℝ) (i : Fin a) (t : ℝ) :
    (lineStrand T T' u i t).2.1 = (1 - u) * (T.arc i t).2.1 + u * (T'.arc i t).2.1 :=
  rfl

/-- The `z`-coordinate of a point of the straight-line family. -/
theorem lineStrand_snd_snd (T T' : TangleB a 0) (u : ℝ) (i : Fin a) (t : ℝ) :
    (lineStrand T T' u i t).2.2 = (1 - u) * (T.arc i t).2.2 + u * (T'.arc i t).2.2 :=
  rfl

/-- At the time `0` the strands of the straight-line family are the arcs of the first tangle. -/
theorem lineStrand_time_zero (T T' : TangleB a 0) (i : Fin a) (t : ℝ) :
    lineStrand T T' 0 i t = T.arc i t := by
  simp [lineStrand]

/-- At the time `1` the strands of the straight-line family are the arcs of the second tangle. -/
theorem lineStrand_time_one (T T' : TangleB a 0) (i : Fin a) (t : ℝ) :
    lineStrand T T' 1 i t = T'.arc i t := by
  simp [lineStrand]

/-- The strands of the straight-line family are smooth. -/
theorem lineStrand_contDiff (T T' : TangleB a 0) (u : ℝ) (i : Fin a) :
    ContDiff ℝ ∞ (lineStrand T T' u i) :=
  ((T.arc_contDiff i).const_smul (1 - u)).add ((T'.arc_contDiff i).const_smul u)

/-- The strands of the straight-line family, run along a smooth function of time, are jointly
smooth in the time and the parameter. -/
theorem lineStrand_comp_contDiff (T T' : TangleB a 0) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (i : Fin a) : ContDiff ℝ ∞ fun p : ℝ × ℝ => lineStrand T T' (ρ p.1) i p.2 :=
  ((contDiff_const.sub (hρ.comp contDiff_fst)).smul ((T.arc_contDiff i).comp contDiff_snd)).add
    ((hρ.comp contDiff_fst).smul ((T'.arc_contDiff i).comp contDiff_snd))

/-- The velocity of a strand of the straight-line family lies between the velocities of the two
arcs. -/
theorem deriv_lineStrand (T T' : TangleB a 0) (u : ℝ) (i : Fin a) (t : ℝ) :
    deriv (lineStrand T T' u i) t = (1 - u) • deriv (T.arc i) t + u • deriv (T'.arc i) t := by
  have h1 : DifferentiableAt ℝ (T.arc i) t := ((T.arc_contDiff i).differentiable (by simp)) t
  have h2 : DifferentiableAt ℝ (T'.arc i) t := ((T'.arc_contDiff i).differentiable (by simp)) t
  exact ((h1.hasDerivAt.const_smul (1 - u)).add (h2.hasDerivAt.const_smul u)).deriv

/-! ### The strands are the arcs of a tangle -/

section Conditions

variable {T T' : TangleB a 0}

/-- Arcs with the same height on the parameter interval have velocities with the same vertical
component there. -/
theorem deriv_arc_snd_snd_eq_of_height_eq
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = (T'.arc i t).2.2) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (deriv (T'.arc i) t).2.2 = (deriv (T.arc i) t).2.2 := by
  have h1 : DifferentiableAt ℝ (T.arc i) t := ((T.arc_contDiff i).differentiable (by simp)) t
  have h2 : DifferentiableAt ℝ (T'.arc i) t := ((T'.arc_contDiff i).differentiable (by simp)) t
  rw [Curve.deriv_snd_snd h1, Curve.deriv_snd_snd h2]
  exact (deriv_eq_of_eqOn_Icc ht h1.snd.snd h2.snd.snd fun s hs => hz i s hs).symm

/-- The velocity of a strand of the straight-line family is nowhere parallel to the `y`-axis:
its vertical component is that of the first tangle, and where this vanishes its `x`-component
lies between two numbers of the same sign. -/
theorem deriv_lineStrand_ne (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = (T'.arc i t).2.2)
    (hturn : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 = 0 →
      0 < (deriv (T.arc i) t).1 * (deriv (T'.arc i) t).1)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (lineStrand T T' u i) t).1 ≠ 0 ∨ (deriv (lineStrand T T' u i) t).2.2 ≠ 0 := by
  rw [deriv_lineStrand]
  by_cases h0 : (deriv (T.arc i) t).2.2 = 0
  · exact Or.inl (lerp_ne_zero_of_mul_pos (hturn i t ht h0) hu)
  · refine Or.inr ?_
    show (1 - u) * (deriv (T.arc i) t).2.2 + u * (deriv (T'.arc i) t).2.2 ≠ 0
    rw [deriv_arc_snd_snd_eq_of_height_eq hz i ht]
    have e : (1 - u) * (deriv (T.arc i) t).2.2 + u * (deriv (T.arc i) t).2.2 =
        (deriv (T.arc i) t).2.2 := by ring
    rw [e]
    exact h0

/-- The strands of the straight-line family at a time in `[0, 1]` are injective and pairwise
disjoint: two of their points that coincide have the same height in the first tangle, and then
their `x`-coordinates or their `y`-coordinates differ. -/
theorem lineStrand_injective (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = (T'.arc i t).2.2)
    (hpair : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (T.arc i t).2.2 = (T.arc j t').2.2 → (i ≠ j ∨ t ≠ t') →
      0 < ((T.arc i t).1 - (T.arc j t').1) * ((T'.arc i t).1 - (T'.arc j t').1) ∨
      ((T.arc i t).1 = (T.arc j t').1 ∧ (T'.arc i t).1 = (T'.arc j t').1 ∧
        0 < ((T.arc i t).2.1 - (T.arc j t').2.1) * ((T'.arc i t).2.1 - (T'.arc j t').2.1)))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i j : Fin a) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : lineStrand T T' u i t = lineStrand T T' u j t') :
    i = j ∧ t = t' := by
  by_contra hne
  have h1 : (lineStrand T T' u i t).1 = (lineStrand T T' u j t').1 := by rw [h]
  have h2 : (lineStrand T T' u i t).2.1 = (lineStrand T T' u j t').2.1 := by rw [h]
  have h3 : (lineStrand T T' u i t).2.2 = (lineStrand T T' u j t').2.2 := by rw [h]
  rw [lineStrand_fst, lineStrand_fst] at h1
  rw [lineStrand_snd_fst, lineStrand_snd_fst] at h2
  rw [lineStrand_snd_snd, lineStrand_snd_snd, ← hz i t ht, ← hz j t' ht'] at h3
  have hzz : (T.arc i t).2.2 = (T.arc j t').2.2 := by linarith
  rcases hpair i j t ht t' ht' hzz (not_and_or.1 hne) with hx | ⟨-, -, hy⟩
  · exact lerp_ne_zero_of_mul_pos hx hu (by linarith)
  · exact lerp_ne_zero_of_mul_pos hy hu (by linarith)

/-- Between their end points the strands of the straight-line family at a time in `[0, 1]` stay
in the open box of the two tangles. -/
theorem lineStrand_mem_openBox (hw : T.width = T'.width) (hh : T.height = T'.height) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    lineStrand T T' u i t ∈ openBox T.width T.height := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T.arc_mem_openBox i t ht
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := T'.arc_mem_openBox i t ht
  rw [← hw] at h2'
  rw [← hh] at h6'
  have hx := Curve.lerp_mem_Ioo (Set.mem_Ioo.2 ⟨h1, h2⟩) (Set.mem_Ioo.2 ⟨h1', h2'⟩) hu
  have hy := Curve.lerp_mem_Ioo (Set.mem_Ioo.2 ⟨h3, h4⟩) (Set.mem_Ioo.2 ⟨h3', h4'⟩) hu
  have hzz := Curve.lerp_mem_Ioo (Set.mem_Ioo.2 ⟨h5, h6⟩) (Set.mem_Ioo.2 ⟨h5', h6'⟩) hu
  exact ⟨hx.1, hx.2, hy.1, hy.2, hzz.1, hzz.2⟩

/-- A point of a strand of the straight-line family at a time in `[0, 1]` lies on the end lines
of the box when the corresponding points of the two arcs do. -/
theorem lineStrand_mem_endLines (hw : T.width = T'.width)
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = (T'.arc i t).2.2) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : T.arc i t ∈ endLines T.width T.height) (h' : T'.arc i t ∈ endLines T'.width T'.height) :
    lineStrand T T' u i t ∈ endLines T.width T.height := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', -⟩ := h'
  rw [← hw] at h2'
  have hx := Curve.lerp_mem_Ioo (Set.mem_Ioo.2 ⟨h1, h2⟩) (Set.mem_Ioo.2 ⟨h1', h2'⟩) hu
  have e : (lineStrand T T' u i t).2.2 = (T.arc i t).2.2 := by
    rw [lineStrand_snd_snd, ← hz i t ht]
    ring
  refine ⟨hx.1, hx.2, ?_, ?_⟩
  · rw [lineStrand_snd_fst, h3, h3']
    ring
  · rw [e]
    exact h4

end Conditions

/-! ### The family and the isotopy -/

/-- The member at the time `u` in `[0, 1]` of the straight-line family from `T` to `T'`: the
tangle in the box of `T` whose `i`-th arc is the strand `lineStrand T T' u i`. -/
noncomputable def lineTangle (T T' : TangleB a 0) (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = (T'.arc i t).2.2)
    (hturn : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 = 0 →
      0 < (deriv (T.arc i) t).1 * (deriv (T'.arc i) t).1)
    (hpair : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (T.arc i t).2.2 = (T.arc j t').2.2 → (i ≠ j ∨ t ≠ t') →
      0 < ((T.arc i t).1 - (T.arc j t').1) * ((T'.arc i t).1 - (T'.arc j t').1) ∨
      ((T.arc i t).1 = (T.arc j t').1 ∧ (T'.arc i t).1 = (T'.arc j t').1 ∧
        0 < ((T.arc i t).2.1 - (T.arc j t').2.1) * ((T'.arc i t).2.1 - (T'.arc j t').2.1)))
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : TangleB a 0 :=
  ofStrands T.width T.height T.width_pos T.height_pos (lineStrand T T' u)
    (lineStrand_contDiff T T' u)
    (fun i t ht h0 => by
      rcases deriv_lineStrand_ne hz hturn hu i ht with h | h
      · exact h (by rw [h0]; rfl)
      · exact h (by rw [h0]; rfl))
    (fun i j _ ht _ ht' h => lineStrand_injective hz hpair hu i j ht ht' h)
    (fun i _ ht => lineStrand_mem_openBox hw hh hu i ht)
    (fun i => lineStrand_mem_endLines hw hz hu i (left_mem_Icc.2 zero_le_one) (T.arc_zero_mem i)
      (T'.arc_zero_mem i))
    (fun i => lineStrand_mem_endLines hw hz hu i (right_mem_Icc.2 zero_le_one) (T.arc_one_mem i)
      (T'.arc_one_mem i))

/-- The straight-line family, run along the smooth transition function so that its time stays
in `[0, 1]`, is a smooth family of tangles. -/
theorem isSmoothFamily_lineTangle (T T' : TangleB a 0) (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = (T'.arc i t).2.2)
    (hturn : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 = 0 →
      0 < (deriv (T.arc i) t).1 * (deriv (T'.arc i) t).1)
    (hpair : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (T.arc i t).2.2 = (T.arc j t').2.2 → (i ≠ j ∨ t ≠ t') →
      0 < ((T.arc i t).1 - (T.arc j t').1) * ((T'.arc i t).1 - (T'.arc j t').1) ∨
      ((T.arc i t).1 = (T.arc j t').1 ∧ (T'.arc i t).1 = (T'.arc j t').1 ∧
        0 < ((T.arc i t).2.1 - (T.arc j t').2.1) * ((T'.arc i t).2.1 - (T'.arc j t').2.1)))
    (hρ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1) :
    IsSmoothFamily fun s =>
      lineTangle T T' hw hh hz hturn hpair (Real.smoothTransition s) (hρ s) :=
  IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl)
    (fun i => lineStrand_comp_contDiff T T' Real.smoothTransition.contDiff i) (fun j => j.elim0)

/-- **The straight-line family.**  Let `T` and `T'` be tangles without closed components in the
same box whose arcs have the same height functions on `[0, 1]`.  Suppose that where the height of
an arc is critical the two arcs move in the same horizontal direction, and that of any two
distinct points of `T` at the same height either the one further left corresponds to the one
further left in `T'`, or they lie over the same point of the plane in both tangles and the one
in front corresponds to the one in front.  Then `T` and `T'` are isotopic with free ends: the
straight-line family from `T` to `T'` consists of tangles. -/
theorem freeEndIsotopic_of_height_eq {a : ℕ} {T T' : TangleB a 0} (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = (T'.arc i t).2.2)
    (hturn : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 = 0 →
      0 < (deriv (T.arc i) t).1 * (deriv (T'.arc i) t).1)
    (hpair : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (T.arc i t).2.2 = (T.arc j t').2.2 → (i ≠ j ∨ t ≠ t') →
      0 < ((T.arc i t).1 - (T.arc j t').1) * ((T'.arc i t).1 - (T'.arc j t').1) ∨
      ((T.arc i t).1 = (T.arc j t').1 ∧ (T'.arc i t).1 = (T'.arc j t').1 ∧
        0 < ((T.arc i t).2.1 - (T.arc j t').2.1) * ((T'.arc i t).2.1 - (T'.arc j t').2.1))) :
    T.FreeEndIsotopic T' := by
  have hρ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨T, IsRescaling.refl T,
    fun s => lineTangle T T' hw hh hz hturn hpair (Real.smoothTransition s) (hρ s),
    isSmoothFamily_lineTangle T T' hw hh hz hturn hpair hρ, ?_, ?_⟩
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0)
    show lineStrand T T' (Real.smoothTransition 0) i t = T.arc i t
    rw [Real.smoothTransition.zero, lineStrand_time_zero]
  · refine isReparam_of_eqOn hw hh (fun i t _ => ?_) (fun j => j.elim0)
    show T'.arc i t = lineStrand T T' (Real.smoothTransition 1) i t
    rw [Real.smoothTransition.one, lineStrand_time_one]

end TangleB

namespace FramedTangleB

/-- **The straight-line family, with the blackboard framing.**  Two framed tangles without closed
components, both with the blackboard framing, whose underlying tangles satisfy the hypotheses of
`TangleB.freeEndIsotopic_of_height_eq`, are isotopic with free ends as framed tangles. -/
theorem freeEndIsotopic_of_height_eq {a : ℕ} {T T' : FramedTangleB a 0} (hT : T.IsBlackboard)
    (hT' : T'.IsBlackboard) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = (T'.arc i t).2.2)
    (hturn : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 = 0 →
      0 < (deriv (T.arc i) t).1 * (deriv (T'.arc i) t).1)
    (hpair : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (T.arc i t).2.2 = (T.arc j t').2.2 → (i ≠ j ∨ t ≠ t') →
      0 < ((T.arc i t).1 - (T.arc j t').1) * ((T'.arc i t).1 - (T'.arc j t').1) ∨
      ((T.arc i t).1 = (T.arc j t').1 ∧ (T'.arc i t).1 = (T'.arc j t').1 ∧
        0 < ((T.arc i t).2.1 - (T.arc j t').2.1) * ((T'.arc i t).2.1 - (T'.arc j t').2.1))) :
    T.FreeEndIsotopic T' := by
  have hρ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have harc : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv ((TangleB.lineTangle T.toTangleB T'.toTangleB hw hh hz hturn hpair
        (Real.smoothTransition s) (hρ s)).arc i) t).1 ≠ 0 ∨
      (deriv ((TangleB.lineTangle T.toTangleB T'.toTangleB hw hh hz hturn hpair
        (Real.smoothTransition s) (hρ s)).arc i) t).2.2 ≠ 0 :=
    fun s i _ ht => TangleB.deriv_lineStrand_ne hz hturn (hρ s) i ht
  refine ⟨T, IsRescaling.refl T, fun s => blackboard _ (harc s) (fun j => j.elim0),
    isSmoothFamily_blackboard
      (TangleB.isSmoothFamily_lineTangle T.toTangleB T'.toTangleB hw hh hz hturn hpair hρ) harc
      (fun _ j => j.elim0), ?_, ?_⟩
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0)
      (fun i t ht => (hT.1 i t ht).symm) (fun j => j.elim0)
    show TangleB.lineStrand T.toTangleB T'.toTangleB (Real.smoothTransition 0) i t = T.arc i t
    rw [Real.smoothTransition.zero, TangleB.lineStrand_time_zero]
  · refine isReparam_of_eqOn hw hh (fun i t _ => ?_) (fun j => j.elim0)
      (fun i t ht => hT'.1 i t ht) (fun j => j.elim0)
    show T'.arc i t = TangleB.lineStrand T.toTangleB T'.toTangleB (Real.smoothTransition 1) i t
    rw [Real.smoothTransition.one, TangleB.lineStrand_time_one]

end FramedTangleB
