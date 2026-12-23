import Canon.Models.LinkingNumber.Mirror
import Canon.Models.LinkingNumber.Laws

noncomputable section

open Set Real
open scoped unitInterval

namespace Linking.Hopf

open Linking.Laws

variable {c : C(I × I, E) → ℤ}

/-- The first Hopf component `(cos 2πw, sin 2πw, 0)` in viewing coordinates. -/
def hopfA : C(I, E) := ⟨fun w => (sin (2 * π * w), 0, cos (2 * π * w)), by fun_prop⟩

/-- The second Hopf component `(1 + cos 2πw, 0, sin 2πw)` in viewing coordinates. -/
def hopfB : C(I, E) := ⟨fun w => (0, sin (2 * π * w), 1 + cos (2 * π * w)), by fun_prop⟩

/-- The coordinates of `hopfA`. -/
lemma hopfA_apply (w : I) : hopfA w = (sin (2 * π * w), 0, cos (2 * π * w)) := rfl

/-- The coordinates of `hopfB`. -/
lemma hopfB_apply (w : I) : hopfB w = (0, sin (2 * π * w), 1 + cos (2 * π * w)) := rfl

/-- The first component with its parameter turned back by `¼`. -/
def α' : C(I, E) := ⟨fun u => (-cos (2 * π * u), 0, sin (2 * π * u)), by fun_prop⟩

/-- Turning the parameter of the first component preserves the passages. -/
lemma pass_rot (hc : IsCount c) : pass c hopfA hopfB = pass c α' hopfB := by
  let A : C(I × I, E) := ⟨fun p => (sin (2 * π * p.2 - π / 2 * p.1), 0,
    cos (2 * π * p.2 - π / 2 * p.1)), by fun_prop⟩
  let B : C(I × I, E) := hopfB.comp ContinuousMap.snd
  have h := pass_homotopy hc A B ?_ (.inr fun t => ?_) (.inr fun t => ?_)
  · convert h using 2 <;> ext u : 1
    · simp [A, hopfA_apply]
    · rfl
    · show (-cos (2 * π * (u : ℝ)), (0 : ℝ), sin (2 * π * (u : ℝ))) =
        (sin (2 * π * u - π / 2 * ((1 : I) : ℝ)), 0,
          cos (2 * π * u - π / 2 * ((1 : I) : ℝ)))
      rw [Icc.coe_one, mul_one, sin_sub_pi_div_two, cos_sub_pi_div_two]
    · rfl
  · intro t u v h
    simp only [A, B, ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.snd_apply,
      hopfB_apply, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have := sin_sq_add_cos_sq (2 * π * u - π / 2 * t)
    have := sin_sq_add_cos_sq (2 * π * v)
    rw [h1, h3] at *
    rw [← h2] at *
    nlinarith
  · simp only [A, ContinuousMap.coe_mk, Icc.coe_zero, Icc.coe_one, mul_zero, mul_one, zero_sub]
    rw [show 2 * π - π / 2 * t = -(π / 2 * t) + 2 * π by ring, sin_add_two_pi, cos_add_two_pi]
  · simp [B, hopfB_apply]

/-- If `(a, b)` and `(e, d)` lie on the unit circle with `b = 0` and `e = 0`, then
`a ≠ 1 + d`. -/
lemma circ_key {a b e d : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hed : e ^ 2 + d ^ 2 = 1) (hb : b = 0)
    (he : e = 0) (h : a = 1 + d) : False := by
  subst hb he h
  have hd : d ^ 2 = 1 := by linarith
  nlinarith

/-- `α'` and the second component are disjoint. -/
lemma α'_ne (u v : I) : α' u ≠ hopfB v := by
  intro h
  simp only [α', ContinuousMap.coe_mk, hopfB_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact circ_key (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq (2 * π * v)) (by linarith) h2.symm h3

/-- The near half of `α'`: the arc `(-cos πw, 0, sin πw)` over the top. -/
def a₁ : C(I, E) := ⟨fun w => (-cos (π * w), 0, sin (π * w)), by fun_prop⟩

/-- The near half of the second component: the arc `(0, -sin πa, 1 - cos πa)`. -/
def b₂ : C(I, E) := ⟨fun a => (0, -sin (π * a), 1 - cos (π * a)), by fun_prop⟩

/-- The first half of `α'` is `a₁`. -/
lemma half₁_α' : half₁ α' = a₁ := by
  ext w : 1
  show α' (mid (w, 0)) = a₁ w
  simp only [α', a₁, ContinuousMap.coe_mk, mid_zero]
  rw [show 2 * π * ((w : ℝ) / 2) = π * w by ring]

/-- The second half of `hopfB` is `b₂`. -/
lemma half₂_hopfB : half₂ hopfB = b₂ := by
  ext a : 1
  show hopfB (mid (1, a)) = b₂ a
  rw [hopfB_apply]
  simp only [mid, b₂, ContinuousMap.coe_mk, Icc.coe_one, one_mul]
  rw [show 2 * π * ((1 + (a : ℝ)) / 2) = π * a + π by ring, sin_add_pi, cos_add_pi]
  ring_nf

/-- The far half of `α'` misses the ray of the second component. -/
lemma pass_far (hc : IsCount c) : pass c (half₂ α') hopfB = 0 := by
  refine hc.van _ fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
    ContinuousMap.snd_apply, half₂, α', ContinuousMap.coe_mk, hopfB_apply, mid, Icc.coe_one,
    one_mul, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3
  obtain ⟨⟨a, ha0, ha1⟩, ⟨v, hv0, hv1⟩⟩ := p
  dsimp only at h1 h2 h3
  have hs : sin (2 * π * ((1 + a) / 2)) ≤ 0 := by
    rw [← sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have := neg_one_le_cos (2 * π * v)
  have := sin_sq_add_cos_sq (2 * π * ((1 + a) / 2))
  have h0 : sin (2 * π * ((1 + a) / 2)) = 0 := by linarith
  rw [h0, show cos (2 * π * ((1 + a) / 2)) = 0 by linarith] at this
  norm_num at this

/-- The first half of the second component misses the ray of the near half of `α'`. -/
lemma pass_far₂ (hc : IsCount c) : pass c a₁ (half₁ hopfB) = 0 := by
  refine hc.van _ fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
    ContinuousMap.snd_apply, half₁, a₁, ContinuousMap.coe_mk, hopfB_apply, mid_zero,
    Prod.fst_sub, Prod.snd_sub] at h1 h2 h3
  obtain ⟨⟨w, hw0, hw1⟩, ⟨v, hv0, hv1⟩⟩ := p
  dsimp only at h1 h2 h3
  have hs : 0 ≤ sin (2 * π * (v / 2)) :=
    sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  exact circ_key (sin_sq_add_cos_sq (π * w)) (sin_sq_add_cos_sq (2 * π * (v / 2)))
    (by linarith) (by linarith) (by linarith)

/-- The passages of the Hopf link are those of the two near arcs. -/
lemma pass_arcs (hc : IsCount c) : pass c hopfA hopfB = pass c a₁ b₂ := by
  have hβ : hopfB 0 = hopfB 1 := by
    simp [hopfB_apply]
  rw [pass_rot hc, pass_split hc _ _ (.inl hβ) α'_ne, pass_far hc, add_zero, half₁_α']
  have hend : ∀ v, a₁ 0 - hopfB v ∉ ray ∧ a₁ 1 - hopfB v ∉ ray := fun v =>
    ⟨fun h => by have := h.1; simp [a₁, hopfB_apply] at this,
     fun h => by have := h.1; simp [a₁, hopfB_apply] at this⟩
  have hne : ∀ u v, a₁ u ≠ hopfB v := fun u v => by
    rw [← half₁_α']; exact α'_ne _ _
  rw [pass_split₂ hc _ _ hend hne, pass_far₂ hc, zero_add, half₂_hopfB]

/-- The horizontal segment `(w - ½, 1, 0)`. -/
def segA : C(I, E) := ⟨fun w => ((w : ℝ) - 1 / 2, 1, 0), by fun_prop⟩

/-- The rising vertical segment `(0, 0, a - ½)`. -/
def segB : C(I, E) := ⟨fun a => (0, 0, (a : ℝ) - 1 / 2), by fun_prop⟩

/-- `sin (πw) ≥ 0` for `w ∈ [0, 1]`. -/
lemma sin_pi_mul_nonneg (w : I) : 0 ≤ sin (π * w) :=
  sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le w.2.1)
    (mul_le_of_le_one_right pi_pos.le w.2.2)

/-- The two arcs are homotoped linearly to the two segments. -/
lemma pass_lin (hc : IsCount c) : pass c a₁ b₂ = pass c segA segB := by
  let A : C(I × I, E) := ⟨fun p =>
    (-(1 - (p.1 : ℝ)) * cos (π * p.2) + p.1 * ((p.2 : ℝ) - 1 / 2), (p.1 : ℝ),
      (1 - (p.1 : ℝ)) * sin (π * p.2)), by fun_prop⟩
  let B : C(I × I, E) := ⟨fun p => (0, -(1 - (p.1 : ℝ)) * sin (π * p.2),
    (1 - (p.1 : ℝ)) * (1 - cos (π * p.2)) + p.1 * ((p.2 : ℝ) - 1 / 2)), by fun_prop⟩
  have h := pass_homotopy hc A B ?_ (.inl fun t v => ⟨?_, ?_⟩) (.inl fun t u => ⟨?_, ?_⟩)
  · convert h using 2 <;> ext w : 1 <;> simp [A, B, a₁, b₂, segA, segB]
  · intro t u v h
    simp only [A, B, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hu := sin_pi_mul_nonneg u
    have hv := sin_pi_mul_nonneg v
    have ht : (t : ℝ) = 0 := by
      nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) hv]
    rw [ht] at h1 h2 h3
    exact circ_key (a := sin (π * u)) (b := cos (π * u)) (e := sin (π * v))
      (d := -cos (π * v)) (sin_sq_add_cos_sq _) (by rw [neg_sq]; exact sin_sq_add_cos_sq _)
      (by linarith) (by linarith) (by linarith)
  · intro h
    have := h.1
    simp [A, B] at this
    nlinarith [t.2.1, t.2.2]
  · intro h
    have := h.1
    simp [A, B] at this
    nlinarith [t.2.1, t.2.2]
  · intro h
    obtain ⟨h1, -, h3⟩ := h
    simp [A, B] at h1 h3
    have hu := sin_pi_mul_nonneg u
    have ht : (t : ℝ) = 0 := by
      nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) hu]
    rw [ht] at h1 h3
    have := sin_sq_add_cos_sq (π * u)
    simp at h1 h3
    rw [h1, h3] at this
    norm_num at this
  · intro h
    have h3 := h.2.2
    simp [A, B] at h3
    nlinarith [t.2.1, t.2.2, mul_le_mul_of_nonneg_left (sin_le_one (π * u))
      (sub_nonneg.2 t.2.2)]

/-- The segments are turned by `π` about the viewing ray into those of `pass_flip`. -/
lemma pass_turn (hc : IsCount c) : pass c segA segB = -1 := by
  let A : C(I × I, E) := ⟨fun p => (((p.2 : ℝ) - 1 / 2) * cos (π * p.1), 1,
    ((p.2 : ℝ) - 1 / 2) * sin (π * p.1)), by fun_prop⟩
  let B : C(I × I, E) := ⟨fun p => (-((p.2 : ℝ) - 1 / 2) * sin (π * p.1), 0,
    ((p.2 : ℝ) - 1 / 2) * cos (π * p.1)), by fun_prop⟩
  have h := pass_homotopy hc A B ?_ (.inl fun t v => ⟨?_, ?_⟩) (.inl fun t u => ⟨?_, ?_⟩)
  · rw [← pass_flip hc]
    convert h using 2 <;> ext w : 1 <;> simp [A, B, segA, segB, segV]
  · intro t u v h
    have := congrArg (fun p : E => p.2.1) h
    simp [A, B] at this
  all_goals
    intro h
    obtain ⟨h1, -, h3⟩ := h
    simp [A, B] at h1 h3
    have hp := sin_sq_add_cos_sq (π * t)
    have : (1 : ℝ) = 0 := by
      first
      | linear_combination -2 * (cos (π * t) * h1 + sin (π * t) * h3) - hp
      | linear_combination 2 * (cos (π * t) * h1 + sin (π * t) * h3) - hp
      | linear_combination 2 * (cos (π * t) * h3 - sin (π * t) * h1) - hp
      | linear_combination 2 * (sin (π * t) * h1 - cos (π * t) * h3) - hp
    norm_num at this

/-- The Hopf link passes `-1` times. -/
theorem pass_hopf (hc : IsCount c) : pass c hopfA hopfB = -1 := by
  rw [pass_arcs hc, pass_lin hc, pass_turn hc]

end Linking.Hopf
