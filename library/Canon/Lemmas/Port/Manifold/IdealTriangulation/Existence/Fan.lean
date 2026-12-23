import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealTriangulation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The fan of a disc

A point of the open disc and finitely many points of the circle cut the closed disc into a fan of
triangles with straight radii and circular outer sides. Each of them is the image of the standard
triangle under a map that is injective off the first corner, which goes to the centre of the fan.

## Main definitions

* `Port.discRay z θ s`: the point at parameter `s` on the segment from `z` to `e^{iθ}`.
* `Port.fanMap z a b`: the triangle of the fan over the arc from angle `a` to angle `b`.
-/

noncomputable section

open Complex Set Metric
open scoped Real

namespace Port

/-- The point at parameter `s` on the segment from `z` to the point of angle `θ` of the circle. -/
def discRay (z : ℂ) (θ s : ℝ) : ℂ := (1 - s : ℝ) * z + (s : ℝ) * exp (θ * I)

/-- The triangle of the fan with centre `z` over the arc from `a` to `b`; the first corner goes to
the centre and the opposite side runs along the arc. -/
def fanMap (z : ℂ) (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  discRay z (a + p 1 / (p 0 + p 1) * (b - a)) (p 0 + p 1)

variable {z : ℂ} {a b s s' θ θ' : ℝ}

lemma continuous_discRay (z : ℂ) : Continuous fun p : ℝ × ℝ => discRay z p.1 p.2 := by
  unfold discRay; fun_prop

@[simp] lemma discRay_zero (z : ℂ) (θ : ℝ) : discRay z θ 0 = z := by simp [discRay]

@[simp] lemma discRay_one (z : ℂ) (θ : ℝ) : discRay z θ 1 = exp (θ * I) := by simp [discRay]

lemma discRay_sub (z : ℂ) (θ s : ℝ) : discRay z θ s - z = (s : ℂ) * (exp (θ * I) - z) := by
  simp [discRay]; ring

lemma norm_discRay_lt (hz : ‖z‖ < 1) (hs : s ∈ Ico (0 : ℝ) 1) : ‖discRay z θ s‖ < 1 := by
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, norm_exp_ofReal_mul_I, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hs.1, abs_of_pos (by linarith [hs.2] : 0 < 1 - s)]
  nlinarith [hs.2]

/-- Two angles less than a full turn apart with the same point of the circle are equal. -/
lemma eq_of_exp_mul_I (h : exp (θ * I) = exp (θ' * I)) (hd : |θ - θ'| < 2 * π) : θ = θ' := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have hn' : θ - θ' = n * (2 * π) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  rw [hn', abs_mul, abs_of_pos Real.two_pi_pos] at hd
  have : |(n : ℝ)| < 1 := by
    by_contra! hc
    nlinarith [Real.pi_pos]
  have h0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [h0] at hn'
  simpa [sub_eq_zero] using hn'

/-- A point other than the centre is on one segment only, at one parameter. -/
lemma discRay_inj (hz : ‖z‖ < 1) (hs : 0 < s) (hs' : 0 < s')
    (h : discRay z θ s = discRay z θ' s') : s = s' ∧ exp (θ * I) = exp (θ' * I) := by
  have key : ∀ {θ θ' s s' : ℝ}, 0 < s → 0 < s' → discRay z θ s = discRay z θ' s' → ¬ s < s' :=
    fun {θ θ' s s'} hs hs' h hlt => by
      have h' : (s : ℂ) * (exp (θ * I) - z) = (s' : ℂ) * (exp (θ' * I) - z) := by
        rw [← discRay_sub, ← discRay_sub, h]
      have hne : (s' : ℂ) ≠ 0 := by exact_mod_cast hs'.ne'
      have e : exp (θ' * I) = discRay z θ (s / s') := by
        apply mul_left_cancel₀ hne
        simp only [discRay]
        push_cast
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hne]
        linear_combination -h'
      have := norm_discRay_lt (θ := θ) hz
        ⟨(div_pos hs hs').le, (div_lt_one hs').2 hlt⟩
      rw [← e, norm_exp_ofReal_mul_I] at this
      exact lt_irrefl 1 this
  have hss : s = s' := le_antisymm (not_lt.1 (key hs' hs h.symm)) (not_lt.1 (key hs hs' h))
  refine ⟨hss, ?_⟩
  subst hss
  have hne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simpa [discRay, hne] using h

/-- Every point of the disc other than the centre is on a segment. -/
lemma exists_discRay_eq {w : ℂ} (hw : ‖w‖ < 1) (hwz : w ≠ z) (c : ℝ) :
    ∃ θ ∈ Ico c (c + 2 * π), ∃ s ∈ Ioo (0 : ℝ) 1, discRay z θ s = w := by
  have hd : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hwz)
  set g : ℝ → ℝ := fun l => ‖z + (l : ℂ) * (w - z)‖
  have hg : Continuous g := by fun_prop
  set L := max 1 ((‖z‖ + 1) / ‖w - z‖)
  have hL : 1 ≤ g L := by
    have h1 : ‖(L : ℂ) * (w - z)‖ ≤ g L + ‖z‖ := by
      simpa using norm_sub_le (z + (L : ℂ) * (w - z)) z
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
    have : ‖z‖ + 1 ≤ L * ‖w - z‖ := (div_le_iff₀ hd).1 (le_max_right _ _)
    linarith
  obtain ⟨l, hl, hl1⟩ := intermediate_value_Icc (le_max_left 1 _ : (1 : ℝ) ≤ L) hg.continuousOn
    (show (1 : ℝ) ∈ Icc (g 1) (g L) from ⟨by simpa [g] using hw.le, hL⟩)
  have hl0 : 1 < l := lt_of_le_of_ne hl.1 fun e => by simp [g, ← e] at hl1; linarith
  obtain ⟨θ₀, hθ₀⟩ := (norm_eq_one_iff (z + (l : ℂ) * (w - z))).1 hl1
  obtain ⟨θ, hθ, hθe⟩ := Function.Periodic.exists_mem_Ico
    (f := fun t : ℝ => exp (t * I)) (c := 2 * π) (fun t => by
      simp only; push_cast; rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]) Real.two_pi_pos θ₀ c
  refine ⟨θ, hθ, 1 / l, ⟨by positivity, by rw [div_lt_one (by positivity)]; exact hl0⟩, ?_⟩
  simp only [discRay, ← hθe, hθ₀]
  have : (l : ℂ) ≠ 0 := by exact_mod_cast (by linarith : l ≠ 0)
  push_cast
  field_simp
  ring

lemma mem_sides_iff {p : EuclideanSpace ℝ (Fin 2)} :
    (p ∈ stdTriangleSide 0 ↔ p 1 = 0 ∧ p 0 ∈ Ioo (0 : ℝ) 1) ∧
      (p ∈ stdTriangleSide 1 ↔ p 0 + p 1 = 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1) ∧
      (p ∈ stdTriangleSide 2 ↔ p 0 = 0 ∧ p 1 ∈ Ioo (0 : ℝ) 1) := by
  have hext : ∀ q : EuclideanSpace ℝ (Fin 2), p 0 = q 0 → p 1 = q 1 → q = p := fun q h₀ h₁ => by
    ext i; fin_cases i <;> simp [h₀, h₁]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    simp [stdTriangleVertex]; exact ⟨hy, by linarith⟩
  · rintro ⟨h1, h0, h0'⟩
    refine ⟨1 - p 0, p 0, by linarith, h0, by ring, hext _ ?_ ?_⟩ <;> simp [stdTriangleVertex, h1]
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    simp [stdTriangleVertex]; exact ⟨hxy, hy, by linarith⟩
  · rintro ⟨hs, h0, h1⟩
    refine ⟨1 - p 1, p 1, by linarith, h0, by ring, hext _ ?_ ?_⟩ <;> simp [stdTriangleVertex]
    linarith
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    simp [stdTriangleVertex]; exact ⟨hx, by linarith⟩
  · rintro ⟨h0, h1, h1'⟩
    refine ⟨p 1, 1 - p 1, h1, by linarith, by ring, hext _ ?_ ?_⟩ <;> simp [stdTriangleVertex, h0]

lemma continuousOn_fanMap (z : ℂ) (a b : ℝ) : ContinuousOn (fanMap z a b) stdTriangle := by
  intro p hp
  by_cases h : p 0 + p 1 = 0
  · have hp' : fanMap z a b p = z := by simp [fanMap, h]
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    have hc : Continuous fun q : EuclideanSpace ℝ (Fin 2) => (q 0 + q 1) * (1 + ‖z‖) := by fun_prop
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hc.continuousAt ε hε
    refine ⟨δ, hδ, fun {q} hq hd => ?_⟩
    have hs : 0 ≤ q 0 + q 1 := add_nonneg hq.1 hq.2.1
    have := hδε hd
    rw [h, zero_mul, Real.dist_eq, sub_zero] at this
    rw [dist_eq, hp', fanMap, discRay_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    refine lt_of_le_of_lt ?_ ((le_abs_self _).trans_lt this)
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hs
    rw [norm_exp_ofReal_mul_I]
  · refine ((continuous_discRay z).continuousAt.comp
      (f := fun q : EuclideanSpace ℝ (Fin 2) =>
        (a + q 1 / (q 0 + q 1) * (b - a), q 0 + q 1)) ?_).continuousWithinAt
    have h0 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) => q 0) p := by fun_prop
    have h1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) => q 1) p := by fun_prop
    exact (((h1.div (h0.add h1) h).mul continuousAt_const).const_add a).prodMk (h0.add h1)

variable (hz : ‖z‖ < 1) (hab : a < b) (hb : b ≤ a + 2 * π)

include hz hab hb in
lemma injOn_fanMap : InjOn (fanMap z a b) stdTriangleInterior := by
  intro p hp q hq h
  have sp : 0 < p 0 + p 1 := add_pos hp.1 hp.2.1
  have sq : 0 < q 0 + q 1 := add_pos hq.1 hq.2.1
  obtain ⟨hs, he⟩ := discRay_inj hz sp sq h
  have hmem : ∀ r : EuclideanSpace ℝ (Fin 2), r ∈ stdTriangleInterior →
      r 1 / (r 0 + r 1) ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨div_pos hr.2.1 (add_pos hr.1 hr.2.1),
      (div_lt_one (add_pos hr.1 hr.2.1)).2 (by linarith [hr.1])⟩
  have e := eq_of_exp_mul_I he (by
    rw [show a + p 1 / (p 0 + p 1) * (b - a) - (a + q 1 / (q 0 + q 1) * (b - a))
      = (p 1 / (p 0 + p 1) - q 1 / (q 0 + q 1)) * (b - a) by ring, abs_mul, abs_of_pos
        (sub_pos.2 hab)]
    have hp' := hmem p hp
    have hq' := hmem q hq
    have : |p 1 / (p 0 + p 1) - q 1 / (q 0 + q 1)| < 1 :=
      abs_lt.2 ⟨by linarith [hp'.1, hq'.2], by linarith [hp'.2, hq'.1]⟩
    nlinarith [abs_nonneg (p 1 / (p 0 + p 1) - q 1 / (q 0 + q 1))])
  have e' : p 1 / (p 0 + p 1) = q 1 / (q 0 + q 1) :=
    mul_right_cancel₀ (sub_ne_zero.2 hab.ne') (add_left_cancel e)
  have e1 : p 1 = q 1 := by
    rw [hs, div_left_inj' sq.ne'] at e'
    exact e'
  ext i; fin_cases i
  · show p 0 = q 0; linarith
  · exact e1

omit hz hb in
include hab in
/-- The open triangle covers the open sector. -/
lemma image_fanMap_interior : fanMap z a b '' stdTriangleInterior =
    (fun p : ℝ × ℝ => discRay z p.1 p.2) '' (Ioo a b ×ˢ Ioo 0 1) := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    have sp : 0 < p 0 + p 1 := add_pos hp.1 hp.2.1
    have h : p 1 / (p 0 + p 1) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hp.2.1 sp, (div_lt_one sp).2 (by linarith [hp.1])⟩
    exact ⟨(a + p 1 / (p 0 + p 1) * (b - a), p 0 + p 1),
      ⟨⟨by nlinarith [h.1], by nlinarith [h.2]⟩, sp, hp.2.2⟩, rfl⟩
  · rintro ⟨⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩
    set l := (θ - a) / (b - a)
    have hl : l ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [hθ.1]) (sub_pos.2 hab),
        (div_lt_one (sub_pos.2 hab)).2 (by linarith [hθ.2])⟩
    refine ⟨!₂[s * (1 - l), s * l], ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa using mul_pos hs.1 (sub_pos.2 hl.2)
    · simpa using mul_pos hs.1 hl.1
    · simpa [← mul_add] using hs.2
    · simp only [fanMap, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_add, sub_add_cancel,
        mul_one]
      rw [mul_div_cancel_left₀ _ hs.1.ne']
      congr 1
      show a + l * (b - a) = θ
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
      ring

include hz in
omit hab hb in
lemma injOn_discRay (θ : ℝ) : InjOn (discRay z θ) (Icc 0 1) := by
  intro s _ s' _ h
  have e : ((s : ℂ) - s') * (exp (θ * I) - z) = 0 := by
    rw [sub_mul, ← discRay_sub, ← discRay_sub, h, sub_self]
  have hne : exp (θ * I) - z ≠ 0 := sub_ne_zero.2 fun e' => by
    rw [← e', norm_exp_ofReal_mul_I] at hz; exact lt_irrefl _ hz
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hne)

include hz in
omit hab hb in
/-- The sides at the centre go onto the radii. -/
lemma bijOn_fanMap_radii :
    BijOn (fanMap z a b) (stdTriangleSide 0) (discRay z a '' Ioo 0 1) ∧
      BijOn (fanMap z a b) (stdTriangleSide 2) (discRay z b '' Ioo 0 1) := by
  obtain ⟨h0, -, h2⟩ := (mem_sides_iff (p := (0 : EuclideanSpace ℝ (Fin 2))))
  have hi := fun θ => (injOn_discRay hz θ).mono Ioo_subset_Icc_self
  refine ⟨⟨fun p hp => ?_, fun p hp q hq h => ?_, fun w hw => ?_⟩,
    ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨e, h⟩ := mem_sides_iff.1.1 hp
    exact ⟨p 0, h, by simp [fanMap, e]⟩
  · obtain ⟨e, hp'⟩ := mem_sides_iff.1.1 hp
    obtain ⟨e', hq'⟩ := mem_sides_iff.1.1 hq
    simp only [fanMap, e, e', zero_div, zero_mul, add_zero] at h
    ext i; fin_cases i
    · exact hi a hp' hq' h
    · exact e.trans e'.symm
  · obtain ⟨s, hs, rfl⟩ := hw
    exact ⟨!₂[s, 0], mem_sides_iff.1.2 ⟨by simp, by simpa using hs⟩, by simp [fanMap]⟩
  · obtain ⟨e, h⟩ := mem_sides_iff.2.2.1 hp
    exact ⟨p 1, h, by simp [fanMap, e, h.1.ne']⟩
  · obtain ⟨e, hp'⟩ := mem_sides_iff.2.2.1 hp
    obtain ⟨e', hq'⟩ := mem_sides_iff.2.2.1 hq
    simp [fanMap, e, e', hp'.1.ne', hq'.1.ne'] at h
    ext i; fin_cases i
    · exact e.trans e'.symm
    · exact hi b hp' hq' h
  · obtain ⟨s, hs, rfl⟩ := hw
    exact ⟨!₂[0, s], mem_sides_iff.2.2.2 ⟨by simp, by simpa using hs⟩,
      by simp [fanMap, hs.1.ne']⟩

include hab hb in
omit hz in
/-- The far side goes onto the arc. -/
lemma bijOn_fanMap_arc :
    BijOn (fanMap z a b) (stdTriangleSide 1) ((fun θ : ℝ => exp (θ * I)) '' Ioo a b) := by
  have hval : ∀ p ∈ stdTriangleSide 1,
      p 1 ∈ Ioo (0 : ℝ) 1 ∧ fanMap z a b p = exp (((a + p 1 * (b - a) : ℝ) : ℂ) * I) :=
    fun p hp => by
      obtain ⟨e, h⟩ := mem_sides_iff.2.1.1 hp
      exact ⟨h, by simp [fanMap, e]⟩
  refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun w hw => ?_⟩
  · obtain ⟨h, e⟩ := hval p hp
    exact ⟨a + p 1 * (b - a), ⟨by nlinarith [h.1], by nlinarith [h.2]⟩, e.symm⟩
  · obtain ⟨hp', e⟩ := hval p hp
    obtain ⟨hq', e'⟩ := hval q hq
    rw [e, e'] at h
    have := eq_of_exp_mul_I h (by
      rw [abs_lt]; constructor <;> nlinarith [hp'.1, hp'.2, hq'.1, hq'.2])
    have h1 : p 1 = q 1 := mul_right_cancel₀ (sub_ne_zero.2 hab.ne') (add_left_cancel this)
    ext i; fin_cases i
    · show p 0 = q 0
      linarith [(mem_sides_iff.2.1.1 hp).1, (mem_sides_iff.2.1.1 hq).1]
    · exact h1
  · obtain ⟨θ, hθ, rfl⟩ := hw
    set l := (θ - a) / (b - a)
    have hl : l ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [hθ.1]) (sub_pos.2 hab),
        (div_lt_one (sub_pos.2 hab)).2 (by linarith [hθ.2])⟩
    have hm : (!₂[1 - l, l] : EuclideanSpace ℝ (Fin 2)) ∈ stdTriangleSide 1 :=
      mem_sides_iff.2.1.2 ⟨by simp, by simpa using hl⟩
    refine ⟨_, hm, (hval _ hm).2.trans ?_⟩
    simp [l, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]

end Port

end
