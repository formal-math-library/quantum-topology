import Canon.Lemmas.Tangle.Curves
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Oriented images of curves

The oriented image of a parametrised curve `γ : ℝ → ℝ × ℝ × ℝ` over a set `s` of times is the
set `TangleB.curveRays γ s` of the points `γ t`, `t ∈ s`, each with the open ray of positive
multiples of the velocity there.  It is unchanged by an increasing affine change of the time
and is translated with the curve; reversing the time reverses the rays.

The file also computes the oriented images of the explicit curves of
`Canon.Lemmas.Tangle.Curves`: a vertical strand, and the round circle as the union of its two
half circles.  Nothing here depends on the definition of a tangle.
-/

open Set

namespace TangleB

/-- The points of the curve `γ` at the times in `s`, each with the open ray of positive
multiples of the velocity there. -/
def curveRays (γ : ℝ → ℝ × ℝ × ℝ) (s : Set ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ t ∈ s, ∃ k : ℝ, 0 < k ∧ q = (γ t, k • deriv γ t)}

/-- Membership in the oriented image of a curve. -/
theorem mem_curveRays {γ : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ curveRays γ s ↔ ∃ t ∈ s, ∃ k : ℝ, 0 < k ∧ q = (γ t, k • deriv γ t) :=
  Iff.rfl

/-- The oriented image of a curve over a set of times is monotone in the set. -/
theorem curveRays_mono (γ : ℝ → ℝ × ℝ × ℝ) {s s' : Set ℝ} (h : s ⊆ s') :
    curveRays γ s ⊆ curveRays γ s' := by
  rintro q ⟨t, ht, k, hk, rfl⟩
  exact ⟨t, h ht, k, hk, rfl⟩

/-- The oriented image of a curve over a union of sets of times. -/
theorem curveRays_union (γ : ℝ → ℝ × ℝ × ℝ) (s s' : Set ℝ) :
    curveRays γ (s ∪ s') = curveRays γ s ∪ curveRays γ s' := by
  ext q
  constructor
  · rintro ⟨t, ht | ht, k, hk, rfl⟩
    · exact Or.inl ⟨t, ht, k, hk, rfl⟩
    · exact Or.inr ⟨t, ht, k, hk, rfl⟩
  · rintro (⟨t, ht, k, hk, rfl⟩ | ⟨t, ht, k, hk, rfl⟩)
    · exact ⟨t, Or.inl ht, k, hk, rfl⟩
    · exact ⟨t, Or.inr ht, k, hk, rfl⟩

/-- The oriented image of a curve only depends on the curve near the given times: two curves
with the same values and the same velocities at the times in `s` have the same oriented image
over `s`. -/
theorem curveRays_congr {γ γ' : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} (h : ∀ t ∈ s, γ' t = γ t)
    (h' : ∀ t ∈ s, deriv γ' t = deriv γ t) : curveRays γ' s = curveRays γ s := by
  ext q
  constructor
  · rintro ⟨t, ht, k, hk, rfl⟩
    exact ⟨t, ht, k, hk, by rw [h t ht, h' t ht]⟩
  · rintro ⟨t, ht, k, hk, rfl⟩
    exact ⟨t, ht, k, hk, by rw [h t ht, h' t ht]⟩

/-- Running a curve `γ` at the affine time `m t + b` with `0 < m` traces the same oriented
image, over the image of the set of times. -/
theorem curveRays_comp_affine (γ : ℝ → ℝ × ℝ × ℝ) {m : ℝ} (hm : 0 < m) (b : ℝ) (s : Set ℝ) :
    curveRays (fun t => γ (m * t + b)) s = curveRays γ ((fun t => m * t + b) '' s) := by
  have hderiv : ∀ t, deriv (fun t => γ (m * t + b)) t = m • deriv γ (m * t + b) := by
    intro t
    have h1 : deriv (fun t => γ (m * t + b)) t = m • deriv (fun u => γ (u + b)) (m * t) :=
      deriv_comp_mul_left m (fun u => γ (u + b)) t
    rw [h1, deriv_comp_add_const]
  ext q
  constructor
  · rintro ⟨t, ht, k, hk, rfl⟩
    refine ⟨m * t + b, ⟨t, ht, rfl⟩, k * m, mul_pos hk hm, ?_⟩
    rw [hderiv, smul_smul]
  · rintro ⟨_, ⟨t, ht, rfl⟩, k, hk, rfl⟩
    refine ⟨t, ht, k / m, div_pos hk hm, ?_⟩
    rw [hderiv, smul_smul, div_mul_cancel₀ k hm.ne']

/-- Running a curve backwards, at the time `1 - t`, traces the same points with the opposite
rays. -/
theorem curveRays_comp_one_sub (γ : ℝ → ℝ × ℝ × ℝ) (s : Set ℝ) :
    curveRays (fun t => γ (1 - t)) s =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1, -q.2)) '' curveRays γ ((fun t => 1 - t) '' s) := by
  have hderiv : ∀ t, deriv (fun t => γ (1 - t)) t = -deriv γ (1 - t) := by
    intro t
    have h1 : deriv (fun t => γ (1 - t)) t = -deriv γ (1 - t) := by
      simpa using deriv_comp_const_sub γ 1 t
    exact h1
  ext q
  constructor
  · rintro ⟨t, ht, k, hk, rfl⟩
    refine ⟨(γ (1 - t), k • deriv γ (1 - t)), ⟨1 - t, ⟨t, ht, rfl⟩, k, hk, rfl⟩, ?_⟩
    simp [hderiv]
  · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, k, hk, rfl⟩, rfl⟩
    refine ⟨t, ht, k, hk, ?_⟩
    simp [hderiv]

/-- Translating a curve by a vector `v` translates the points of its oriented image by `v` and
keeps the rays. -/
theorem image_add_curveRays (v : ℝ × ℝ × ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (s : Set ℝ) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + v, q.2)) '' curveRays γ s =
      curveRays (fun t => γ t + v) s := by
  have hderiv : ∀ t, deriv (fun t => γ t + v) t = deriv γ t := fun t => deriv_add_const _
  ext q
  constructor
  · rintro ⟨_, ⟨t, ht, k, hk, rfl⟩, rfl⟩
    exact ⟨t, ht, k, hk, by rw [hderiv]⟩
  · rintro ⟨t, ht, k, hk, rfl⟩
    exact ⟨(γ t, k • deriv γ t), ⟨t, ht, k, hk, rfl⟩, by rw [hderiv]⟩

/-- A curve of period one traces its whole oriented image during the times in `[0, 1]`. -/
theorem curveRays_univ_of_periodic {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Function.Periodic γ 1) :
    curveRays γ univ = curveRays γ (Icc 0 1) := by
  have hshift : ∀ n : ℤ, (fun x => γ (x + n)) = γ := by
    intro n
    funext x
    simpa using hγ.int_mul n x
  have hderiv : ∀ (n : ℤ) t, deriv γ (t + n) = deriv γ t := by
    intro n t
    have h := deriv_comp_add_const γ (n : ℝ) t
    rw [hshift n] at h
    exact h.symm
  refine subset_antisymm ?_ (curveRays_mono γ (subset_univ _))
  rintro q ⟨t, -, k, hk, rfl⟩
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, k, hk, ?_⟩
  have h1 : t = Int.fract t + (⌊t⌋ : ℤ) := (Int.fract_add_floor t).symm
  have h2 : γ t = γ (Int.fract t) := by
    conv_lhs => rw [h1]
    exact congrFun (hshift ⌊t⌋) (Int.fract t)
  have h3 : deriv γ t = deriv γ (Int.fract t) := by
    conv_lhs => rw [h1]
    exact hderiv ⌊t⌋ (Int.fract t)
  rw [h2, h3]

/-- A curve that runs over `[0, 1/2]` along `α` moved by `u`, at double speed, and over
`[1/2, 1]` along `β`, at double speed, has the oriented images of both as its oriented image. -/
theorem curveRays_Icc_of_double {γ α β : ℝ → ℝ × ℝ × ℝ} (u : ℝ × ℝ × ℝ)
    (hα : ∀ t, γ t = α (2 * t) + u) (hβ : ∀ t, γ t = β (2 * t - 1)) :
    curveRays γ (Icc 0 1) =
      curveRays β (Icc 0 1) ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + u, q.2)) '' curveRays α (Icc 0 1) := by
  have hsplit : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have h1 : curveRays γ (Icc 0 (1 / 2)) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + u, q.2)) '' curveRays α (Icc 0 1) := by
    rw [image_add_curveRays]
    have e : γ = fun t => (fun s => α s + u) (2 * t + 0) := by
      funext t
      simp [hα t]
    conv_lhs => rw [e]
    rw [curveRays_comp_affine (fun s => α s + u) (by norm_num : (0 : ℝ) < 2) 0,
      image_affine_Icc' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h2 : curveRays γ (Icc (1 / 2) 1) = curveRays β (Icc 0 1) := by
    have e : γ = fun t => β (2 * t + -1) := by
      funext t
      rw [hβ t, sub_eq_add_neg]
    conv_lhs => rw [e]
    rw [curveRays_comp_affine β (by norm_num : (0 : ℝ) < 2) (-1),
      image_affine_Icc' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  calc curveRays γ (Icc 0 1) = curveRays γ (Icc 0 (1 / 2) ∪ Icc (1 / 2) 1) := by rw [← hsplit]
    _ = _ := by rw [curveRays_union, h1, h2, union_comm]

/-! ### The explicit curves -/

/-- The oriented image of a vertical strand of height `h > 0` over the point `x`: the points
`(x, 0, z)` with `0 ≤ z ≤ h`, each with the vertical rays pointing downwards for a strand run
downwards and upwards otherwise. -/
theorem curveRays_strand (x : ℝ) {h : ℝ} (hh : 0 < h) (down : Bool) :
    curveRays (Curve.strand x h down) (Icc 0 1) =
      {q | q.1.1 = x ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ Icc 0 h ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧
        if down then q.2.2.2 < 0 else 0 < q.2.2.2} := by
  ext ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩⟩
  simp only [mem_curveRays, Curve.deriv_strand, mem_ofPred_eq, Prod.mk.injEq, Prod.smul_mk,
    smul_eq_mul, mul_zero, mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, k, hk, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
    · cases down
      · exact ⟨by simpa using mul_nonneg hh.le ht0, by simpa using mul_le_of_le_one_right hh.le ht1⟩
      · exact ⟨by simpa using mul_nonneg hh.le (sub_nonneg.2 ht1),
          by simpa using mul_le_of_le_one_right hh.le (by linarith : 1 - t ≤ 1)⟩
    · cases down
      · simpa using mul_pos hk hh
      · simpa using mul_pos hk hh
  · rintro ⟨rfl, rfl, ⟨hz0, hz1⟩, rfl, rfl, hv⟩
    cases down
    · refine ⟨p3 / h, ⟨div_nonneg hz0 hh.le, (div_le_one hh).2 hz1⟩, v3 / h,
        div_pos (by simpa using hv) hh, ?_, rfl, rfl, ?_⟩
      · simp only [Curve.strand, Bool.false_eq_true, if_false, Prod.mk.injEq, true_and]
        field_simp
      · simp only [Bool.false_eq_true, if_false]
        field_simp
    · refine ⟨1 - p3 / h, ⟨sub_nonneg.2 ((div_le_one hh).2 hz1), by
        linarith [div_nonneg hz0 hh.le]⟩, -v3 / h,
        div_pos (by simpa using hv) hh, ?_, rfl, rfl, ?_⟩
      · simp only [Curve.strand, if_true, Prod.mk.injEq, true_and]
        field_simp
        ring
      · simp only [if_true]
        field_simp

/-- The round circle about `(x, 0, z)` is the upper half circle about `(x, 0, 0)`, moved up by
`z` and run at double speed. -/
theorem Curve.circle_eq_arch_add (x z r : ℝ) :
    Curve.circle x z r = fun t => (fun s => Curve.arch x 0 (-r) r s + (0, 0, z)) (2 * t + 0) := by
  funext t
  simp only [Curve.circle, Curve.arch, Prod.mk_add_mk, add_zero, zero_add]
  rw [show Real.pi * (2 * t) = 2 * Real.pi * t by ring, add_comm z]
  simp [sub_eq_add_neg]

/-- The round circle about `(x, 0, z)` is the lower half circle about `(x, 0, z)`, run at double
speed and started half a turn late. -/
theorem Curve.circle_eq_arch (x z r : ℝ) :
    Curve.circle x z r = fun t => Curve.arch x z r (-r) (2 * t + -1) := by
  funext t
  simp only [Curve.circle, Curve.arch]
  rw [show Real.pi * (2 * t + -1) = 2 * Real.pi * t - Real.pi by ring, Real.cos_sub_pi,
    Real.sin_sub_pi]
  simp [sub_eq_add_neg]

/-- The oriented image of the round circle about `(x, 0, z)` consists of that of the lower half
circle about `(x, 0, z)`, run from left to right, and of that of the upper half circle about
`(x, 0, 0)`, run from right to left, moved up by `z`. -/
theorem curveRays_circle (x z r : ℝ) :
    curveRays (Curve.circle x z r) (Icc 0 1) =
      curveRays (Curve.arch x z r (-r)) (Icc 0 1) ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, z), q.2)) ''
          curveRays (Curve.arch x 0 (-r) r) (Icc 0 1) := by
  have hsplit : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have hcap : curveRays (Curve.circle x z r) (Icc 0 (1 / 2)) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, z), q.2)) ''
        curveRays (Curve.arch x 0 (-r) r) (Icc 0 1) := by
    rw [image_add_curveRays]
    conv_lhs => rw [Curve.circle_eq_arch_add]
    rw [curveRays_comp_affine (fun s => Curve.arch x 0 (-r) r s + (0, 0, z))
      (by norm_num : (0 : ℝ) < 2) 0, image_affine_Icc' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hcup : curveRays (Curve.circle x z r) (Icc (1 / 2) 1) =
      curveRays (Curve.arch x z r (-r)) (Icc 0 1) := by
    conv_lhs => rw [Curve.circle_eq_arch]
    rw [curveRays_comp_affine (Curve.arch x z r (-r)) (by norm_num : (0 : ℝ) < 2) (-1),
      image_affine_Icc' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  conv_lhs => rw [hsplit]
  rw [curveRays_union, hcap, hcup, union_comm]

end TangleB
