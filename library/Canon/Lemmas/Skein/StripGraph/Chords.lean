/-
Pairs of points on the unit circle and the connected sets of the disc joining them.
-/
import Canon.Lemmas.Skein.Punctured.Planar
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Linked pairs of points of the circle

For four points `a, b, c, d` of the unit circle with arguments `α, β, γ, δ` (measured after a
rotation) the pairs `{a, b}` and `{c, d}` are linked when `(γ - α) (γ - β) ((δ - α) (δ - β))` is
negative.

## Main results

* `Skein.disjoint_segment_of_unlinked`: the chords of unlinked pairs are disjoint.
* `Skein.inter_nonempty_of_linked`: path connected subsets of the closed disc joining linked
  pairs meet.
-/

open Set Metric Real

noncomputable section

namespace Skein

/-- The double area of the triangle on three points of the circle, by half the differences of
their arguments. -/
theorem im_conj_mul_sub_exp (a b c : ℝ) :
    ((starRingEnd ℂ) (Complex.exp (b * Complex.I) - Complex.exp (a * Complex.I)) *
      (Complex.exp (c * Complex.I) - Complex.exp (a * Complex.I))).im =
      4 * (sin ((b - a) / 2) * sin ((c - b) / 2) * sin ((c - a) / 2)) := by
  have e : ∀ x : ℝ, Complex.exp (x * Complex.I) = ⟨cos x, sin x⟩ := fun x => by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  rw [e, e, e]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  set p := (b - a) / 2 with hp
  set q := (c - b) / 2 with hq
  have hb : b = a + 2 * p := by linarith
  have hc : c = a + 2 * p + 2 * q := by linarith
  have hca : (c - a) / 2 = p + q := by linarith
  rw [hca, hb, hc, show a + 2 * p + 2 * q = a + (2 * p + 2 * q) by ring]
  simp only [cos_add, sin_add, cos_two_mul, sin_two_mul]
  have h1 := sin_sq_add_cos_sq a
  have h2 := sin_sq_add_cos_sq p
  have h3 := sin_sq_add_cos_sq q
  grobner

/-- The chords of two unlinked pairs of points with arguments in an interval shorter than a turn
are disjoint. -/
theorem disjoint_segment_exp_of_unlinked {α β γ δ : ℝ} (hab : |β - α| < 2 * π)
    (hca : |γ - α| < 2 * π) (hcb : |γ - β| < 2 * π) (hda : |δ - α| < 2 * π)
    (hdb : |δ - β| < 2 * π) (hne : α ≠ β)
    (h : 0 < (γ - α) * (γ - β) * ((δ - α) * (δ - β))) :
    Disjoint (segment ℝ (Complex.exp (α * Complex.I)) (Complex.exp (β * Complex.I)))
      (segment ℝ (Complex.exp (γ * Complex.I)) (Complex.exp (δ * Complex.I))) := by
  set A := Complex.exp (α * Complex.I)
  set B := Complex.exp (β * Complex.I)
  let ℓ : ℂ → ℝ := fun z => ((starRingEnd ℂ) (B - A) * (z - A)).im
  have hlin : ∀ (x y : ℂ) (s t : ℝ), s + t = 1 → ℓ (s • x + t • y) = s * ℓ x + t * ℓ y := by
    intro x y s t hst
    simp only [ℓ, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    have ht : t = 1 - s := by linarith
    rw [ht]
    ring
  -- the sign of half a difference
  have hsin : ∀ {x : ℝ}, |x| < 2 * π → x ≠ 0 → 0 < sin (x / 2) * x := by
    intro x hx hx0
    rw [abs_lt] at hx
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact mul_pos_of_neg_of_neg (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)) h
    · exact mul_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) h
  have hne1 : γ - α ≠ 0 ∧ γ - β ≠ 0 ∧ δ - α ≠ 0 ∧ δ - β ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at h
  have hsb : sin ((β - α) / 2) ≠ 0 := fun h0 => by
    have := hsin hab (sub_ne_zero.2 hne.symm)
    simp [h0] at this
  have hpos : 0 < ℓ (Complex.exp (γ * Complex.I)) * ℓ (Complex.exp (δ * Complex.I)) := by
    simp only [ℓ, A, B, im_conj_mul_sub_exp]
    have h1 := mul_pos (mul_pos (hsin hca hne1.1) (hsin hcb hne1.2.1))
      (mul_pos (hsin hda hne1.2.2.1) (hsin hdb hne1.2.2.2))
    have h2 : 0 < sin ((γ - β) / 2) * sin ((γ - α) / 2) *
        (sin ((δ - β) / 2) * sin ((δ - α) / 2)) := by
      refine pos_of_mul_pos_left ?_ h.le
      linarith
    have h3 : 0 < sin ((β - α) / 2) * sin ((β - α) / 2) := mul_self_pos.2 hsb
    nlinarith [mul_pos h3 h2]
  have hA : ℓ A = 0 := by simp [ℓ]
  have hB : ℓ B = 0 := by
    simp only [ℓ]
    rw [mul_comm, Complex.mul_conj]
    simp
  rw [Set.disjoint_left]
  rintro z ⟨s, t, hs, ht, hst, rfl⟩ ⟨s', t', hs', ht', hst', hz⟩
  have h1 : ℓ (s • A + t • B) = 0 := by rw [hlin _ _ _ _ hst, hA, hB]; ring
  rw [← hz, hlin _ _ _ _ hst'] at h1
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rcases hs'.lt_or_eq with hs0 | hs0
    · nlinarith [mul_pos hs0 hc, mul_nonneg ht' hd.le]
    · subst hs0
      nlinarith
  · rcases hs'.lt_or_eq with hs0 | hs0
    · nlinarith [mul_neg_of_pos_of_neg hs0 hc, mul_nonpos_of_nonneg_of_nonpos ht' hd.le]
    · subst hs0
      nlinarith

/-- Path connected subsets of the closed disc through the points of arguments `α, γ` and
`β, δ` meet when `α < β < γ < δ < α + 2π`. -/
theorem inter_nonempty_of_interlaced {α β γ δ : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ < δ)
    (h4 : δ < α + 2 * π) {K L : Set ℂ} (hK : IsPathConnected K) (hL : IsPathConnected L)
    (hKd : K ⊆ closedBall 0 1) (hLd : L ⊆ closedBall 0 1)
    (hKa : Complex.exp (α * Complex.I) ∈ K) (hKc : Complex.exp (γ * Complex.I) ∈ K)
    (hLb : Complex.exp (β * Complex.I) ∈ L) (hLd' : Complex.exp (δ * Complex.I) ∈ L) :
    (K ∩ L).Nonempty := by
  -- four spirals which leave the disc towards the directions of the axes
  let ang : ℝ → ℝ → ℝ → ℝ := fun x e r => (1 - r) * x + r * e
  let P : ℝ → ℝ → ℝ → ℂ := fun x e r => ((1 + r : ℝ) : ℂ) * Complex.exp (ang x e r * Complex.I)
  let S : ℝ → ℝ → Set ℂ := fun x e => P x e '' Icc 0 1
  have hS : ∀ x e, IsPathConnected (S x e) := fun x e =>
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image
      (by simp only [P, ang]; fun_prop)
  have hnorm : ∀ x e, ∀ r ∈ Icc (0 : ℝ) 1, ‖P x e r‖ = 1 + r := fun x e r hr => by
    simp only [P, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs]
    exact abs_of_pos (by linarith [hr.1])
  have hP0 : ∀ x e, P x e 0 = Complex.exp (x * Complex.I) := fun x e => by simp [P, ang]
  have hsep : ∀ x e x' e', x < x' → x' < x + 2 * π → e < e' → e' < e + 2 * π →
      Disjoint (S x e) (S x' e') := by
    intro x e x' e' hx hx' he he'
    rw [Set.disjoint_left]
    rintro z ⟨r, hr, rfl⟩ ⟨r', hr', hz⟩
    obtain rfl : r' = r := by
      have := congrArg norm hz
      rw [hnorm _ _ _ hr, hnorm _ _ _ hr'] at this
      linarith
    have hne : ((1 + r' : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      linarith [hr'.1]
    have hexp := mul_left_cancel₀ hne hz
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have hk' : ang x' e' r' = ang x e r' + k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    simp only [ang] at hk'
    have hlo : 0 < (1 - r') * (x' - x) + r' * (e' - e) := by
      rcases hr'.1.lt_or_eq with h0 | h0
      · nlinarith [mul_pos h0 (sub_pos.2 he), hr'.2]
      · subst h0; linarith
    have hhi : (1 - r') * (x' - x) + r' * (e' - e) < 2 * π := by
      rcases hr'.1.lt_or_eq with h0 | h0
      · nlinarith [mul_pos h0 (sub_pos.2 he'), hr'.2]
      · subst h0; linarith
    have hk0 : (0 : ℝ) < k := by nlinarith [pi_pos]
    have hk1 : (k : ℝ) < 1 := by nlinarith [pi_pos]
    have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
    have hk1' : k < 1 := by exact_mod_cast hk1
    omega
  have hin : ∀ {M : Set ℂ}, M ⊆ closedBall 0 1 → ∀ x e, ∀ z ∈ S x e, z ∈ M →
      z = Complex.exp (x * Complex.I) := by
    rintro M hM x e z ⟨r, hr, rfl⟩ hzM
    have h5 := mem_closedBall_zero_iff.1 (hM hzM)
    rw [hnorm _ _ _ hr] at h5
    obtain rfl : r = 0 := le_antisymm (by linarith) hr.1
    exact hP0 x e
  have hmem : ∀ x e, Complex.exp (x * Complex.I) ∈ S x e := fun x e =>
    ⟨0, left_mem_Icc.2 zero_le_one, hP0 x e⟩
  set K' := S α π ∪ K ∪ S γ (2 * π) with hK'def
  set L' := S β (3 * π / 2) ∪ L ∪ S δ (5 * π / 2) with hL'def
  have hK' : IsPathConnected K' :=
    (((hS _ _).union hK ⟨_, hmem _ _, hKa⟩).union (hS _ _)
      ⟨_, Or.inr hKc, hmem _ _⟩)
  have hL' : IsPathConnected L' :=
    (((hS _ _).union hL ⟨_, hmem _ _, hLb⟩).union (hS _ _)
      ⟨_, Or.inr hLd', hmem _ _⟩)
  have hbound : ∀ {M : Set ℂ}, M ⊆ closedBall 0 1 → ∀ x e x' e', ∀ z ∈ S x e ∪ M ∪ S x' e',
      ‖z‖ ≤ 2 := by
    rintro M hM x e x' e' z ((⟨r, hr, rfl⟩ | hz) | ⟨r, hr, rfl⟩)
    · rw [hnorm _ _ _ hr]; linarith [hr.2]
    · linarith [mem_closedBall_zero_iff.1 (hM hz)]
    · rw [hnorm _ _ _ hr]; linarith [hr.2]
  have hend : ∀ x e, ((2 * cos e : ℝ), (2 * sin e : ℝ)) ∈
      (fun z : ℂ => (z.re, z.im)) '' S x e := fun x e =>
    ⟨P x e 1, ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩, by
      simp [P, ang, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; norm_num⟩
  have hc : Continuous fun z : ℂ => (z.re, z.im) := by fun_prop
  have e32 : cos (3 * π / 2) = 0 ∧ sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_two,
      sin_pi_div_two]
    simp
  have e52 : cos (5 * π / 2) = 0 ∧ sin (5 * π / 2) = 1 := by
    rw [show 5 * π / 2 = π / 2 + 2 * π by ring, cos_add_two_pi, sin_add_two_pi]
    simp
  have hre : ∀ z : ℂ, ‖z‖ ≤ 2 → -2 ≤ z.re ∧ z.re ≤ 2 ∧ -2 ≤ z.im ∧ z.im ≤ 2 := fun z hz =>
    ⟨(abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1,
      (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).2,
      (abs_le.1 ((Complex.abs_im_le_norm z).trans hz)).1,
      (abs_le.1 ((Complex.abs_im_le_norm z).trans hz)).2⟩
  obtain ⟨y, ⟨z, hzK, rfl⟩, w, hwL, hw⟩ := Punctured.exists_mem_inter_of_crossing
    (hK'.image hc) (hL'.image hc)
    (image_mono (f := fun z : ℂ => (z.re, z.im)) (fun _ h => Or.inl (Or.inl h)) (hend α π))
    (image_mono (f := fun z : ℂ => (z.re, z.im)) (fun _ h => Or.inr h) (hend γ (2 * π)))
    (image_mono (f := fun z : ℂ => (z.re, z.im)) (fun _ h => Or.inl (Or.inl h))
      (hend β (3 * π / 2)))
    (image_mono (f := fun z : ℂ => (z.re, z.im)) (fun _ h => Or.inr h) (hend δ (5 * π / 2)))
    (by
      rintro _ ⟨z, hz, rfl⟩
      have := hre z (hbound hLd _ _ _ _ z hz)
      simp only [cos_pi, cos_two_pi]
      constructor <;> linarith)
    (by
      rintro _ ⟨z, hz, rfl⟩
      have := hre z (hbound hKd _ _ _ _ z hz)
      simp only [e32.2, e52.2]
      constructor <;> linarith)
  obtain rfl : w = z := by
    simp only [Prod.mk.injEq] at hw
    exact Complex.ext hw.1 hw.2
  rcases hzK with (hz | hz) | hz <;> rcases hwL with (hw' | hw') | hw'
  · exact absurd hw' (Set.disjoint_left.1 (hsep _ _ _ _ h1 (by linarith) (by linarith [pi_pos])
      (by linarith [pi_pos])) hz)
  · exact ⟨w, by rw [hin hLd _ _ w hz hw']; exact hKa, hw'⟩
  · exact absurd hw' (Set.disjoint_left.1 (hsep _ _ _ _ (by linarith) h4 (by linarith [pi_pos])
      (by linarith [pi_pos])) hz)
  · exact ⟨w, hz, by rw [hin hKd _ _ w hw' hz]; exact hLb⟩
  · exact ⟨w, hz, hw'⟩
  · exact ⟨w, hz, by rw [hin hKd _ _ w hw' hz]; exact hLd'⟩
  · exact absurd hz (Set.disjoint_left.1 (hsep _ _ _ _ h2 (by linarith) (by linarith [pi_pos])
      (by linarith [pi_pos])) hw')
  · exact ⟨w, by rw [hin hLd _ _ w hz hw']; exact hKc, hw'⟩
  · exact absurd hw' (Set.disjoint_left.1 (hsep _ _ _ _ h3 (by linarith) (by linarith [pi_pos])
      (by linarith [pi_pos])) hz)

/-- The chords of unlinked pairs of points of the circle, none of them at the cut of the
arguments rotated by `u`, are disjoint. -/
theorem disjoint_segment_of_unlinked {u a b c d : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (hab : a ≠ b)
    (h : 0 < ((u * c).arg - (u * a).arg) * ((u * c).arg - (u * b).arg) *
      (((u * d).arg - (u * a).arg) * ((u * d).arg - (u * b).arg))) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  have he : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp ((u * z).arg * Complex.I) = u * z := fun z hz => by
    have := Complex.norm_mul_exp_arg_mul_I (u * z)
    simpa [norm_mul, hu, hz] using this
  have hlt : ∀ z w : ℂ, |(u * z).arg - (u * w).arg| < 2 * π := fun z w => by
    rw [abs_lt]
    constructor <;> linarith [Complex.neg_pi_lt_arg (u * z), Complex.arg_le_pi (u * z),
      Complex.neg_pi_lt_arg (u * w), Complex.arg_le_pi (u * w)]
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero
  have := disjoint_segment_exp_of_unlinked (hlt b a) (hlt c a) (hlt c b) (hlt d a) (hlt d b)
    (fun h0 => hab (mul_left_cancel₀ hu0 (by rw [← he a ha, ← he b hb, h0]))) h
  rw [he a ha, he b hb, he c hc, he d hd] at this
  have himg : ∀ x y : ℂ, segment ℝ (u * x) (u * y) = (fun z => u * z) '' segment ℝ x y :=
    fun x y => (image_segment ℝ (LinearMap.mulLeft ℝ u).toAffineMap x y).symm
  rw [himg, himg, Set.disjoint_image_iff (mul_right_injective₀ hu0)] at this
  exact this

/-- Path connected subsets of the closed disc which join linked pairs of points of the circle
meet. -/
theorem inter_nonempty_of_linked {u a b c d : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : ((u * c).arg - (u * a).arg) * ((u * c).arg - (u * b).arg) *
      (((u * d).arg - (u * a).arg) * ((u * d).arg - (u * b).arg)) < 0)
    {K L : Set ℂ} (hK : IsPathConnected K) (hL : IsPathConnected L)
    (hKd : K ⊆ closedBall 0 1) (hLd : L ⊆ closedBall 0 1) (hKa : a ∈ K) (hKb : b ∈ K)
    (hLc : c ∈ L) (hLd' : d ∈ L) : (K ∩ L).Nonempty := by
  wlog hab : (u * a).arg ≤ (u * b).arg generalizing a b
  · exact this hb ha (by linarith [h]) hKb hKa (le_of_not_ge hab)
  wlog hcd : ((u * c).arg - (u * a).arg) * ((u * c).arg - (u * b).arg) < 0 generalizing c d
  · refine this hd hc hLd' hLc (by linarith [h]) ?_
    rcases (not_lt.1 hcd).lt_or_eq with h0 | h0
    · by_contra h1
      nlinarith [not_lt.1 h1]
    · rw [← h0] at h
      simp at h
  have hd' : 0 < ((u * d).arg - (u * a).arg) * ((u * d).arg - (u * b).arg) := by nlinarith
  have he : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp ((u * z).arg * Complex.I) = u * z := fun z hz => by
    have := Complex.norm_mul_exp_arg_mul_I (u * z)
    simpa [norm_mul, hu, hz] using this
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero
  have hdisc : ∀ {M : Set ℂ}, M ⊆ closedBall 0 1 →
      (fun z => u * z) '' M ⊆ closedBall 0 1 := by
    rintro M hM _ ⟨z, hz, rfl⟩
    simpa [norm_mul, hu] using hM hz
  have hKu := hK.image (f := fun z => u * z) (by fun_prop)
  have hLu := hL.image (f := fun z => u * z) (by fun_prop)
  have hmemu : ∀ {M : Set ℂ} {z : ℂ}, ‖z‖ = 1 → z ∈ M →
      Complex.exp ((u * z).arg * Complex.I) ∈ (fun z => u * z) '' M :=
    fun {_ z} hz hzM => (he z hz).symm ▸ ⟨z, hzM, rfl⟩
  have hwin : ∀ z w : ℂ, (u * z).arg < (u * w).arg + 2 * π := fun z w => by
    linarith [Complex.arg_le_pi (u * z), Complex.neg_pi_lt_arg (u * w)]
  have h1 : (u * a).arg < (u * c).arg ∧ (u * c).arg < (u * b).arg := by
    constructor <;> by_contra h0 <;> nlinarith [not_lt.1 h0]
  obtain ⟨z, ⟨x, hx, rfl⟩, y, hy, hyx⟩ : ((fun z => u * z) '' K ∩
      (fun z => u * z) '' L).Nonempty := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hd' with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact inter_nonempty_of_interlaced h1.1 h1.2 (sub_pos.1 h3) (hwin d a) hKu hLu (hdisc hKd)
        (hdisc hLd) (hmemu ha hKa) (hmemu hb hKb) (hmemu hc hLc) (hmemu hd hLd')
    · rw [inter_comm]
      exact inter_nonempty_of_interlaced (sub_neg.1 h2) h1.1 h1.2 (hwin b d) hLu hKu (hdisc hLd)
        (hdisc hKd) (hmemu hd hLd') (hmemu hc hLc) (hmemu ha hKa) (hmemu hb hKb)
  exact ⟨x, hx, mul_left_cancel₀ hu0 hyx ▸ hy⟩

end Skein
