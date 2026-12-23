import Canon.Models.SquareLoop
import Mathlib.Analysis.Normed.Group.AddCircle

open Real Set Metric

namespace SquareCylinder

/-- The distance from `τ` to the nearest integer.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
noncomputable def tri (τ : ℝ) : ℝ := ‖(τ : UnitAddCircle)‖

/-- The distance to the nearest integer is continuous.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem continuous_tri : Continuous tri := continuous_norm.comp continuous_quotient_mk'

/-- The distance to the nearest integer has period `1`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem tri_add_one (τ : ℝ) : tri (τ + 1) = tri τ := by
  simp only [tri, AddCircle.coe_add_period]

/-- Near `0` the distance to the nearest integer is the absolute value.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem tri_eq {τ : ℝ} (h1 : -1 / 2 ≤ τ) (h2 : τ ≤ 1 / 2) : tri τ = |τ| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2
    (by rw [abs_one, abs_le]; constructor <;> linarith)

/-- The loop of period `8` round the boundary of the square `[-1, 1]²`, linear on each side.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
noncomputable def Q (θ : ℝ) : ℝ × ℝ :=
  (2 - 4 * tri (7 / 16 - θ / 8) - 4 * tri (7 / 16 - θ / 8 - 1 / 4),
    4 * tri (7 / 16 - θ / 8) - 4 * tri (7 / 16 - θ / 8 - 1 / 4))

/-- The square loop is continuous.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem continuous_Q : Continuous Q := by
  unfold Q
  have := continuous_tri
  fun_prop

/-- The square loop has period `8`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem Q_periodic : Function.Periodic Q 8 := fun θ ↦ by
  have h1 : 7 / 16 - (θ + 8) / 8 = (7 / 16 - θ / 8 - 1) := by ring
  have h2 : 7 / 16 - (θ + 8) / 8 - 1 / 4 = (7 / 16 - θ / 8 - 1 / 4 - 1) := by ring
  have e1 := tri_add_one (7 / 16 - θ / 8 - 1)
  have e2 := tri_add_one (7 / 16 - θ / 8 - 1 / 4 - 1)
  rw [sub_add_cancel] at e1 e2
  simp only [Q]
  rw [h2, h1, ← e1, ← e2]

/-- The top side: `Q θ = (θ - 1/2, 1)` on `[-1/2, 3/2]`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem Q_top {θ : ℝ} (h1 : -1 / 2 ≤ θ) (h2 : θ ≤ 3 / 2) : Q θ = (θ - 1 / 2, 1) := by
  rw [Q, tri_eq (by linarith) (by linarith), tri_eq (by linarith) (by linarith),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ext <;> simp only <;> ring

/-- The right side: `Q θ = (1, 5/2 - θ)` on `[3/2, 7/2]`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem Q_right {θ : ℝ} (h1 : 3 / 2 ≤ θ) (h2 : θ ≤ 7 / 2) : Q θ = (1, 5 / 2 - θ) := by
  rw [Q, tri_eq (by linarith) (by linarith), tri_eq (by linarith) (by linarith),
    abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  ext <;> simp only <;> ring

/-- The bottom side: `Q θ = (9/2 - θ, -1)` on `[7/2, 11/2]`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem Q_bottom {θ : ℝ} (h1 : 7 / 2 ≤ θ) (h2 : θ ≤ 11 / 2) : Q θ = (9 / 2 - θ, -1) := by
  rw [Q, tri_eq (by linarith) (by linarith), tri_eq (by linarith) (by linarith),
    abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ext <;> simp only <;> ring

/-- The left side: `Q θ = (-1, θ - 13/2)` on `[11/2, 15/2]`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem Q_left {θ : ℝ} (h1 : 11 / 2 ≤ θ) (h2 : θ ≤ 15 / 2) : Q θ = (-1, θ - 13 / 2) := by
  have e := tri_add_one (7 / 16 - θ / 8 - 1 / 4)
  rw [tri_eq (by linarith) (by linarith), abs_of_nonneg (by linarith)] at e
  rw [Q, ← e, tri_eq (by linarith) (by linarith), abs_of_nonpos (by linarith)]
  ext <;> simp only <;> ring

/-- Reduction to one period: every `θ` is `θ₀ + 8 n` with `θ₀ ∈ [a, a + 8)`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem exists_reduce (a θ : ℝ) : ∃ (θ₀ : ℝ) (n : ℤ), θ₀ ∈ Ico a (a + 8) ∧ θ = θ₀ + n * 8 :=
  ⟨toIcoMod (by norm_num : (0 : ℝ) < 8) a θ, toIcoDiv (by norm_num : (0 : ℝ) < 8) a θ,
    toIcoMod_mem_Ico _ _ _, by
      rw [← self_sub_toIcoMod_eq_mul (by norm_num : (0 : ℝ) < 8) a θ]; ring⟩

/-- On one period the square loop is one of its four sides.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem Q_cases {θ : ℝ} (h1 : -1 / 2 ≤ θ) (h2 : θ < 15 / 2) :
    (θ ≤ 3 / 2 ∧ Q θ = (θ - 1 / 2, 1)) ∨ (3 / 2 ≤ θ ∧ θ ≤ 7 / 2 ∧ Q θ = (1, 5 / 2 - θ)) ∨
      (7 / 2 ≤ θ ∧ θ ≤ 11 / 2 ∧ Q θ = (9 / 2 - θ, -1)) ∨
      (11 / 2 ≤ θ ∧ Q θ = (-1, θ - 13 / 2)) := by
  rcases le_total θ (3 / 2) with h | h
  · exact Or.inl ⟨h, Q_top h1 h⟩
  rcases le_total θ (7 / 2) with h' | h'
  · exact Or.inr (Or.inl ⟨h, h', Q_right h h'⟩)
  rcases le_total θ (11 / 2) with h'' | h''
  · exact Or.inr (Or.inr (Or.inl ⟨h', h'', Q_bottom h' h''⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h'', Q_left h'' h2.le⟩))

/-- The square loop lies on the unit sphere of the sup norm.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem norm_Q (θ : ℝ) : ‖Q θ‖ = 1 := by
  obtain ⟨θ₀, n, ⟨h1, h2⟩, rfl⟩ := exists_reduce (-1 / 2) θ
  rw [Q_periodic.int_mul n θ₀]
  rcases Q_cases h1 (by linarith) with ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩ <;>
    rw [h, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  · rw [abs_one]; exact max_eq_right (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [abs_one]; exact max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [abs_neg, abs_one]; exact max_eq_right (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [abs_neg, abs_one]; exact max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The square loop is injective modulo its period.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem Q_eq_iff {θ θ' : ℝ} (h : Q θ = Q θ') : ∃ k : ℤ, θ' = θ + k * 8 := by
  obtain ⟨a, n, ⟨ha1, ha2⟩, rfl⟩ := exists_reduce (-1 / 2) θ
  obtain ⟨b, m, ⟨hb1, hb2⟩, rfl⟩ := exists_reduce (-1 / 2) θ'
  rw [Q_periodic.int_mul n a, Q_periodic.int_mul m b] at h
  suffices hab : a = b from ⟨m - n, by rw [hab]; push_cast; ring⟩
  rcases Q_cases ha1 (by linarith) with ⟨a1, h1⟩ | ⟨a1, a2, h1⟩ | ⟨a1, a2, h1⟩ | ⟨a1, h1⟩ <;>
  rcases Q_cases hb1 (by linarith) with ⟨b1, h2⟩ | ⟨b1, b2, h2⟩ | ⟨b1, b2, h2⟩ | ⟨b1, h2⟩ <;>
  rw [h1, h2, Prod.mk.injEq] at h <;> obtain ⟨e1, e2⟩ := h <;> linarith

/-- The square cylinder: the point over `(x, θ)` at scale `r`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
noncomputable def cyl (x θ r : ℝ) : (ℝ × ℝ) × ℝ :=
  ((x, 1 / 2 + r * (Q θ).1), -1 + r * (Q θ).2)

/-- The square cylinder depends continuously on `(x, θ, r)`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem continuous_cyl {α : Type*} [TopologicalSpace α] {f g h : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) :
    Continuous fun p ↦ cyl (f p) (g p) (h p) := by
  have hQ : Continuous fun p ↦ Q (g p) := continuous_Q.comp hg
  exact (hf.prodMk (continuous_const.add (hh.mul (continuous_fst.comp hQ)))).prodMk
    (continuous_const.add (hh.mul (continuous_snd.comp hQ)))

/-- The square cylinder has period `8` in `θ`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem cyl_add_int_mul (x θ r : ℝ) (k : ℤ) : cyl x (θ + k * 8) r = cyl x θ r := by
  simp only [cyl, Q_periodic.int_mul k θ]

/-- On the top side, at scale `1`, the square cylinder is the plane `z = 0`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem cyl_top {x θ : ℝ} (h1 : -1 / 2 ≤ θ) (h2 : θ ≤ 3 / 2) : cyl x θ 1 = ((x, θ), 0) := by
  simp only [cyl, Q_top h1 h2, one_mul, Prod.mk.injEq, true_and]
  constructor <;> ring

/-- Points of the square cylinder at positive scales agree only over the same `x`, at the same
scale, and at angles that agree modulo `8`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem cyl_inj {x θ r x' θ' r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : cyl x θ r = cyl x' θ' r') : x = x' ∧ r = r' ∧ ∃ k : ℤ, θ' = θ + k * 8 := by
  simp only [cyl, Prod.mk.injEq] at h
  obtain ⟨⟨hx, hy⟩, hz⟩ := h
  have hv : r • Q θ = r' • Q θ' := by
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]; linarith
    · simp only [Prod.smul_snd, smul_eq_mul]; linarith
  have hn := congrArg norm hv
  rw [norm_smul, norm_smul, norm_Q, norm_Q, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg hr'.le, mul_one, mul_one] at hn
  subst hn
  exact ⟨hx, rfl, Q_eq_iff (smul_right_injective _ hr.ne' hv)⟩

/-- A point of the square cylinder at scale `1` lies in the box `[0,1]² × [-1,1]` exactly when
`x ∈ [0, 1]` and `θ` is in `[0, 1]` modulo `8`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem cyl_mem_box_iff (x θ : ℝ) :
    cyl x θ 1 ∈ (Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1 ↔
      x ∈ Icc 0 1 ∧ ∃ k : ℤ, θ + k * 8 ∈ Icc 0 1 := by
  obtain ⟨a, n, ⟨ha1, ha2⟩, rfl⟩ := exists_reduce (-1 / 2) θ
  rw [cyl_add_int_mul]
  simp only [cyl, one_mul, mem_prod, mem_Icc]
  constructor
  · rintro ⟨⟨hx, hy1, hy2⟩, hz1, hz2⟩
    refine ⟨hx, -n, ?_⟩
    push_cast
    rcases Q_cases ha1 (by linarith) with ⟨a1, h⟩ | ⟨a1, a2, h⟩ | ⟨a1, a2, h⟩ | ⟨a1, h⟩ <;>
      rw [h] at hy1 hy2 hz1 hz2 <;> simp only at hy1 hy2 hz1 hz2 <;>
      constructor <;> linarith
  · rintro ⟨hx, k, hk1, hk2⟩
    have hk : (k : ℝ) + n = 0 := by
      have h3 : ((k + n : ℤ) : ℝ) * 8 ≤ 1 + 1 / 2 := by push_cast; linarith
      have h4 : -(15 / 2) < ((k + n : ℤ) : ℝ) * 8 := by push_cast; linarith
      have h5 : k + n < 1 := by exact_mod_cast (show ((k + n : ℤ) : ℝ) < 1 by linarith)
      have h6 : -1 < k + n := by exact_mod_cast (show (-1 : ℝ) < ((k + n : ℤ) : ℝ) by linarith)
      have : k + n = 0 := by omega
      exact_mod_cast this
    have ha : a ∈ Icc 0 1 := ⟨by nlinarith, by nlinarith⟩
    rw [Q_top (by linarith [ha.1]) (by linarith [ha.2])]
    simp only
    refine ⟨⟨hx, by linarith [ha.1], by linarith [ha.2]⟩, by norm_num, by norm_num⟩

/-- The rectangular frame swept by `c + ((a₀ + a₁ s) u₁, (b₀ + b₁ s) u₂)`, `u = sq t` on the
boundary of the square `[-1, 1]²`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
noncomputable def frame (c : ℝ × ℝ) (a₀ a₁ b₀ b₁ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (c.1 + (a₀ + a₁ * q.2) * (SquareLoop.sq q.1).1, c.2 + (b₀ + b₁ * q.2) * (SquareLoop.sq q.1).2)

/-- The frame sweep is continuous.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem continuous_frame (c : ℝ × ℝ) (a₀ a₁ b₀ b₁ : ℝ) : Continuous (frame c a₀ a₁ b₀ b₁) := by
  have hs : Continuous fun q : ℝ × ℝ ↦ SquareLoop.sq q.1 :=
    SquareLoop.continuous_sq.comp continuous_fst
  have hr : Continuous fun q : ℝ × ℝ ↦ a₀ + a₁ * q.2 :=
    continuous_const.add (continuous_const.mul continuous_snd)
  have hr' : Continuous fun q : ℝ × ℝ ↦ b₀ + b₁ * q.2 :=
    continuous_const.add (continuous_const.mul continuous_snd)
  exact (continuous_const.add (hr.mul (continuous_fst.comp hs))).prodMk
    (continuous_const.add (hr'.mul (continuous_snd.comp hs)))

/-- The frame sweep has period `1` in its first variable.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem frame_add_one (c : ℝ × ℝ) (a₀ a₁ b₀ b₁ t s : ℝ) :
    frame c a₀ a₁ b₀ b₁ (t + 1, s) = frame c a₀ a₁ b₀ b₁ (t, s) := by
  simp only [frame, SquareLoop.sq_add_one]

/-- A point of the square loop has coordinates in `[-1, 1]`, one of them `±1`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem sq_bounds (t : ℝ) : |(SquareLoop.sq t).1| ≤ 1 ∧ |(SquareLoop.sq t).2| ≤ 1 ∧
    (|(SquareLoop.sq t).1| = 1 ∨ |(SquareLoop.sq t).2| = 1) := by
  have h := SquareLoop.norm_sq t
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine ⟨h ▸ le_max_left _ _, h ▸ le_max_right _ _, ?_⟩
  rcases le_total |(SquareLoop.sq t).1| |(SquareLoop.sq t).2| with h' | h'
  · rw [max_eq_right h'] at h; exact Or.inr h
  · rw [max_eq_left h'] at h; exact Or.inl h

/-- The frame sweep is injective on `[0, 1) × [-1, 1]` when `0 < a₁ < a₀` and `0 < b₁ < b₀`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem frame_injOn {c : ℝ × ℝ} {a₀ a₁ b₀ b₁ : ℝ} (ha : 0 < a₁) (ha' : a₁ < a₀) (hb : 0 < b₁)
    (hb' : b₁ < b₀) : InjOn (frame c a₀ a₁ b₀ b₁) (Ico 0 1 ×ˢ Icc (-1) 1) := by
  rintro ⟨t, s⟩ ⟨ht, hs⟩ ⟨t', s'⟩ ⟨ht', hs'⟩ h
  simp only [mem_Icc] at hs hs'
  simp only [frame, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨u1, u2, hu⟩ := sq_bounds t
  obtain ⟨v1, v2, hv⟩ := sq_bounds t'
  have hA : 0 < a₀ + a₁ * s := by nlinarith
  have hA' : 0 < a₀ + a₁ * s' := by nlinarith
  have hB : 0 < b₀ + b₁ * s := by nlinarith
  have hB' : 0 < b₀ + b₁ * s' := by nlinarith
  have k1 := congrArg abs h1
  have k2 := congrArg abs h2
  rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hA'] at k1
  rw [abs_mul, abs_mul, abs_of_pos hB, abs_of_pos hB'] at k2
  have hss : s = s' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have e1 : a₀ + a₁ * s < a₀ + a₁ * s' := by nlinarith
      have e2 : b₀ + b₁ * s < b₀ + b₁ * s' := by nlinarith
      have f1 := mul_le_mul_of_nonneg_left u1 hA.le
      have f2 := mul_le_mul_of_nonneg_left u2 hB.le
      rcases hu with hu | hu <;> rcases hv with hv | hv <;>
        simp only [hu, hv, mul_one] at k1 k2 f1 f2 <;> linarith
    · have e1 : a₀ + a₁ * s' < a₀ + a₁ * s := by nlinarith
      have e2 : b₀ + b₁ * s' < b₀ + b₁ * s := by nlinarith
      have f1 := mul_le_mul_of_nonneg_left v1 hA'.le
      have f2 := mul_le_mul_of_nonneg_left v2 hB'.le
      rcases hu with hu | hu <;> rcases hv with hv | hv <;>
        simp only [hu, hv, mul_one] at k1 k2 f1 f2 <;> linarith
  subst hss
  have hq : SquareLoop.sq t = SquareLoop.sq t' :=
    Prod.ext (mul_left_cancel₀ hA.ne' h1) (mul_left_cancel₀ hB.ne' h2)
  have htt : t = t' := SquareLoop.sq_injOn ht ht' hq
  rw [htt]

/-- The frame sweep of `univ × [-1, 1]` is the rectangular frame: the outer rectangle of
half-sides `a₀ + a₁`, `b₀ + b₁` less the open inner one of half-sides `a₀ - a₁`, `b₀ - b₁`.
See more: none printed; a device of this library.
Catalogue: none; auxiliary to qt-con-the-four-ktg-operations. -/
theorem image_frame {c : ℝ × ℝ} {a₀ a₁ b₀ b₁ : ℝ} (ha : 0 < a₁) (ha' : a₁ < a₀) (hb : 0 < b₁)
    (hb' : b₁ < b₀) : frame c a₀ a₁ b₀ b₁ '' (univ ×ˢ Icc (-1) 1) =
      {p | |p.1 - c.1| ≤ a₀ + a₁ ∧ |p.2 - c.2| ≤ b₀ + b₁ ∧
        (a₀ - a₁ ≤ |p.1 - c.1| ∨ b₀ - b₁ ≤ |p.2 - c.2|)} := by
  ext ⟨x, y⟩
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_Icc, mem_ofPred_eq, Prod.exists,
    frame, Prod.mk.injEq]
  constructor
  · rintro ⟨t, s, ⟨hs1, hs2⟩, rfl, rfl⟩
    obtain ⟨u1, u2, hu⟩ := sq_bounds t
    have hA : 0 < a₀ + a₁ * s := by nlinarith
    have hB : 0 < b₀ + b₁ * s := by nlinarith
    simp only [add_sub_cancel_left, abs_mul, abs_of_pos hA, abs_of_pos hB]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rcases hu with hu | hu
    · left; rw [hu]; nlinarith
    · right; rw [hu]; nlinarith
  · rintro ⟨h1, h2, h3⟩
    set dx := x - c.1
    set dy := y - c.2
    set s := max ((|dx| - a₀) / a₁) ((|dy| - b₀) / b₁) with hsdef
    have hsa : (|dx| - a₀) / a₁ ≤ s := le_max_left _ _
    have hsb : (|dy| - b₀) / b₁ ≤ s := le_max_right _ _
    rw [div_le_iff₀ ha] at hsa
    rw [div_le_iff₀ hb] at hsb
    have hs1 : -1 ≤ s := by
      rcases h3 with h3 | h3
      · exact le_trans (by rw [le_div_iff₀ ha]; linarith) (le_max_left _ _)
      · exact le_trans (by rw [le_div_iff₀ hb]; linarith) (le_max_right _ _)
    have hs2 : s ≤ 1 := max_le (by rw [div_le_iff₀ ha]; linarith)
      (by rw [div_le_iff₀ hb]; linarith)
    have hA : 0 < a₀ + a₁ * s := by nlinarith
    have hB : 0 < b₀ + b₁ * s := by nlinarith
    have hmax : |dx| = a₀ + a₁ * s ∨ |dy| = b₀ + b₁ * s := by
      rcases le_total ((|dx| - a₀) / a₁) ((|dy| - b₀) / b₁) with hl | hl
      · right
        have : s = (|dy| - b₀) / b₁ := max_eq_right hl
        rw [this]; field_simp; ring
      · left
        have : s = (|dx| - a₀) / a₁ := max_eq_left hl
        rw [this]; field_simp; ring
    have hu : ‖((a₀ + a₁ * s)⁻¹ * dx, (b₀ + b₁ * s)⁻¹ * dy)‖ = 1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_inv, abs_inv, abs_of_pos hA, abs_of_pos hB]
      have q1 : (a₀ + a₁ * s)⁻¹ * |dx| ≤ 1 := by
        rw [inv_mul_le_iff₀ hA]; linarith
      have q2 : (b₀ + b₁ * s)⁻¹ * |dy| ≤ 1 := by
        rw [inv_mul_le_iff₀ hB]; linarith
      rcases hmax with hm | hm
      · rw [hm, inv_mul_cancel₀ hA.ne']; exact max_eq_left q2
      · rw [hm, inv_mul_cancel₀ hB.ne']; exact max_eq_right q1
    obtain ⟨t, ht⟩ := SquareLoop.exists_sq_eq hu
    refine ⟨t, s, ⟨hs1, hs2⟩, ?_, ?_⟩
    · rw [ht]; simp only [dx]; field_simp; ring
    · rw [ht]; simp only [dy]; field_simp; ring

end SquareCylinder
