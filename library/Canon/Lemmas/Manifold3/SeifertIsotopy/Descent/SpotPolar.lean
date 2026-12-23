/-
Curves in polar coordinates about a spot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BankTurn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartPieces
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Turn

/-!
# Curves in polar coordinates about a spot

Near a spot a curve off the spots has a continuous angle, which stays within a quarter turn of a
multiple of `π` while the curve is on one side. Two curves with the same ends and the same angles
there, that can both be shrunk towards the spot off the spots, are homotopic off the spots with
the ends fixed, and a periodic line may have one piece replaced by a homotopic one.

## Main results

* `Manifold3.SeifertIsotopy.exists_polar`, `Manifold3.SeifertIsotopy.abs_sub_le_of_sign`
* `Manifold3.SeifertIsotopy.exists_polar_homotopy`
* `Manifold3.SeifertIsotopy.exists_replace_piece`
-/

open Set Function Topology Complex
open Jordan (dir)
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The cosine beside a multiple of `π`. -/
theorem cos_sub_int_mul_pi' (θ : ℝ) (m : ℤ) :
    Real.cos (θ - m * π) = Real.cos θ * Real.cos (m * π) := by
  rw [Real.cos_sub, Real.sin_int_mul_pi, mul_zero, add_zero]

theorem cos_int_mul_pi_sq (m : ℤ) : Real.cos (m * π) * Real.cos (m * π) = 1 := by
  have := Real.sin_sq_add_cos_sq (m * π)
  rw [Real.sin_int_mul_pi] at this
  linear_combination this

theorem norm_turnPoint_one (Q : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖turnPoint Q 1 r θ - Q‖ = r := by
  rw [turnPoint_eq_exp Q (Or.inl rfl), add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr]

/-- The point at the distance of `z` in the direction of its argument is `z`. -/
theorem turnPoint_arg (Q z : ℂ) : turnPoint Q 1 ‖z - Q‖ (arg (z - Q)) = z := by
  apply Complex.ext <;> simp only [turnPoint_re, turnPoint_im, Int.cast_one, one_mul,
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, sub_re, sub_im, add_sub_cancel]

/-- A point beside the line of the spot has an angle next to `m π`. -/
theorem exists_angle_near {Q z : ℂ} {m : ℤ} (h : 0 < Real.cos (m * π) * (z.re - Q.re)) :
    ∃ θ, |θ - m * π| < π / 2 ∧ turnPoint Q 1 ‖z - Q‖ θ = z := by
  have hpi := Real.two_pi_pos
  set α := arg (z - Q) with hα
  set k := round ((α - m * π) / (2 * π)) with hk
  set θ := α - k * (2 * π) with hθ
  have hz : turnPoint Q 1 ‖z - Q‖ θ = z := by
    conv_rhs => rw [← turnPoint_arg Q z]
    apply Complex.ext <;>
      simp only [hθ, ← hα, turnPoint_re, turnPoint_im, Real.cos_sub_int_mul_two_pi,
        Real.sin_sub_int_mul_two_pi]
  refine ⟨θ, ?_, hz⟩
  have hle : |θ - m * π| ≤ π := by
    have := abs_sub_round ((α - m * π) / (2 * π))
    rw [← hk] at this
    rw [show θ - m * π = 2 * π * ((α - m * π) / (2 * π) - k) by rw [hθ]; field_simp; ring,
      abs_mul, abs_of_pos hpi]
    nlinarith
  have hre : ‖z - Q‖ * Real.cos θ = z.re - Q.re := by
    have := congrArg Complex.re hz
    simp at this
    linarith
  have hpos : 0 < Real.cos (θ - m * π) := by
    rw [← hre] at h
    rw [cos_sub_int_mul_pi']
    by_contra hle0
    nlinarith [norm_nonneg (z - Q)]
  by_contra hge
  have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hge)
    (by linarith [Real.pi_pos])
  rw [Real.cos_abs] at hcos
  linarith

/-- Angles of one direction less than a turn apart are equal. -/
theorem angle_eq_of_turnPoint_eq {Q : ℂ} {r θ θ' : ℝ} (hr : r ≠ 0)
    (h : turnPoint Q 1 r θ = turnPoint Q 1 r θ') (hlt : |θ - θ'| < 2 * π) : θ = θ' := by
  obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 h
  simp at e₁ e₂
  have hc : Real.cos θ = Real.cos θ' := e₁.resolve_right hr
  have hs : Real.sin θ = Real.sin θ' := e₂.resolve_right hr
  obtain ⟨g1, g2⟩ := abs_lt.1 hlt
  refine sub_eq_zero.1 ((Real.cos_eq_one_iff_of_lt_of_lt g1 g2).1 ?_)
  rw [Real.cos_sub, hc, hs]
  linear_combination Real.sin_sq_add_cos_sq θ'

/-- Two continuous angles of one direction that agree at the start agree. -/
theorem angle_eqOn {Q : ℂ} {r θ θ' : ℝ → ℝ} {u w : ℝ} (hθ : ContinuousOn θ (Icc u w))
    (hθ' : ContinuousOn θ' (Icc u w)) (hr : ∀ t ∈ Icc u w, r t ≠ 0)
    (h : ∀ t ∈ Icc u w, turnPoint Q 1 (r t) (θ t) = turnPoint Q 1 (r t) (θ' t))
    (hu : θ u = θ' u) : EqOn θ θ' (Icc u w) := by
  intro t ht
  by_contra hne
  have hpi := Real.pi_pos
  have hsub : Icc u t ⊆ Icc u w := Icc_subset_Icc_right ht.2
  have hpos : 0 < |θ t - θ' t| := abs_pos.2 (sub_ne_zero.2 hne)
  set y := min |θ t - θ' t| π
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc ht.1 ((hθ.mono hsub).sub (hθ'.mono hsub)).abs
    (show y ∈ Icc |θ u - θ' u| |θ t - θ' t| from
      ⟨by rw [hu, sub_self, abs_zero]; exact (lt_min hpos hpi).le, min_le_left _ _⟩)
  have hy : |θ x - θ' x| = y := hxy
  have := angle_eq_of_turnPoint_eq (hr x (hsub hx)) (h x (hsub hx))
    (by rw [hy]; linarith [min_le_right |θ t - θ' t| π])
  rw [this, sub_self, abs_zero] at hy
  exact (lt_min hpos hpi).ne hy

/-- **A curve off the centre has a continuous angle.** -/
theorem exists_polar {Q : ℂ} {z : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hz : ContinuousOn z (Icc a b))
    (hne : ∀ t ∈ Icc a b, z t ≠ Q) {θ₀ : ℝ} (h0 : turnPoint Q 1 ‖z a - Q‖ θ₀ = z a) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ θ a = θ₀ ∧
      ∀ t ∈ Icc a b, turnPoint Q 1 ‖z t - Q‖ (θ t) = z t := by
  obtain ⟨l, hl, he⟩ := exists_real_lift hab (f := fun t => dir (z t - Q))
    (Jordan.continuousOn_dir.comp (hz.sub continuousOn_const) fun t ht => sub_ne_zero.2 (hne t ht))
  have hval : ∀ t ∈ Icc a b, turnPoint Q 1 ‖z t - Q‖ (2 * π * l t) = z t := fun t ht => by
    rw [turnPoint_eq_exp Q (Or.inl rfl), show ((1 : ℤ) : ℝ) * (2 * π * l t) +
      (1 - ((1 : ℤ) : ℝ)) * (π / 2) = 2 * π * l t by push_cast; ring, ← he t ht,
      Jordan.norm_mul_dir (sub_ne_zero.2 (hne t ht))]
    ring
  have ha := left_mem_Icc.2 hab
  obtain ⟨k, hk⟩ : ∃ k : ℤ, θ₀ = 2 * π * l a + k * (2 * π) := by
    obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 (h0.trans (hval a ha).symm)
    simp at e₁ e₂
    have hone : Real.cos (θ₀ - 2 * π * l a) = 1 := by
      rw [Real.cos_sub, e₁.resolve_right (sub_ne_zero.2 (hne a ha)),
        e₂.resolve_right (sub_ne_zero.2 (hne a ha))]
      linear_combination Real.sin_sq_add_cos_sq (2 * π * l a)
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hone
    exact ⟨k, by linarith⟩
  refine ⟨fun t => 2 * π * l t + k * (2 * π), (continuousOn_const.mul hl).add continuousOn_const,
    hk.symm, fun t ht => ?_⟩
  conv_rhs => rw [← hval t ht]
  apply Complex.ext <;>
    simp only [turnPoint_re, turnPoint_im, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]

/-- **On one side the angle stays within a quarter turn.** -/
theorem abs_sub_le_of_sign {θ : ℝ → ℝ} {u w : ℝ} (hθ : ContinuousOn θ (Icc u w)) {m : ℤ}
    (hsign : ∀ t ∈ Ioo u w, 0 < Real.cos (m * π) * Real.cos (θ t))
    (hu : |θ u - m * π| ≤ π / 2) {t : ℝ} (ht : t ∈ Icc u w) : |θ t - m * π| ≤ π / 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hpi := Real.pi_pos
  set F : ℝ → ℝ := fun x => |θ x - m * π|
  set y := (π / 2 + min (F t) (3 * π / 2)) / 2
  have hmin : π / 2 < min (F t) (3 * π / 2) := lt_min hlt (by linarith)
  have hy : π / 2 < y ∧ y < F t ∧ y < 3 * π / 2 := by
    refine ⟨by simp only [y]; linarith, ?_, ?_⟩ <;> simp only [y] <;>
      linarith [min_le_left (F t) (3 * π / 2), min_le_right (F t) (3 * π / 2)]
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc ht.1
    ((hθ.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).abs
    (show y ∈ Icc (F u) (F t) from ⟨hu.trans hy.1.le, hy.2.1.le⟩)
  have hxy' : F x = y := hxy
  have hxu : u < x := lt_of_le_of_ne hx.1 fun e => by
    subst e
    simp only [F] at hxy'
    linarith [hy.1]
  have hxt : x < t := lt_of_le_of_ne hx.2 fun e => by
    subst e
    linarith [hy.2.1]
  have h1 : 0 < Real.cos (F x) := by
    rw [Real.cos_abs, cos_sub_int_mul_pi']
    linarith [hsign x ⟨hxu, hxt.trans_le ht.2⟩]
  rw [hxy'] at h1
  exact (Real.cos_neg_of_pi_div_two_lt_of_lt hy.1 (by linarith [hy.2.2])).not_gt h1

/-- On the line of the spot the angle is a quarter turn from `m π`, up or down. -/
theorem angle_eq_of_cos_eq_zero {θ ι : ℝ} {m : ℤ} (h : |θ - m * π| ≤ π / 2)
    (hc : Real.cos θ = 0) (hι : ι = 1 ∨ ι = -1) (hs : 0 < ι * Real.sin θ) :
    θ = m * π + ι * Real.cos (m * π) * (π / 2) := by
  have hcos : Real.cos (θ - m * π) = 0 := by rw [cos_sub_int_mul_pi', hc, zero_mul]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hd : θ - m * π = π / 2 ∨ θ - m * π = -(π / 2) := by
    rcases h2.eq_or_lt with e | e
    · exact Or.inl e
    rcases h1.eq_or_lt with e' | e'
    · exact Or.inr e'.symm
    · exact absurd hcos (Real.cos_pos_of_mem_Ioo ⟨e', e⟩).ne'
  have hC := cos_int_mul_pi_sq m
  rcases hd with e | e <;> rw [sub_eq_iff_eq_add] at e <;> subst e
  · rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, add_zero] at hs
    have : ι * Real.cos (m * π) = 1 := by
      rcases mul_self_eq_one_iff.1 hC with g | g <;> rcases hι with rfl | rfl <;>
        rw [g] at hs ⊢ <;> linarith
    linear_combination -(π / 2) * this
  · rw [Real.sin_add, Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two,
      zero_mul, add_zero] at hs
    have : ι * Real.cos (m * π) = -1 := by
      rcases mul_self_eq_one_iff.1 hC with g | g <;> rcases hι with rfl | rfl <;>
        rw [g] at hs ⊢ <;> linarith
    linear_combination -(π / 2) * this

/-- Shrunk towards a spot, a point off the spots of the double strip stays off them. -/
theorem shrunk_notMem_spots {Q z : ℂ} (hQ : Q ∈ spots) (hz : z ∉ spots)
    (h1 : |z.re - Q.re| ≤ 1 / 2) (h0 : z.re = Q.re → |z.im - Q.im| < 1) {θ l : ℝ}
    (hθ : turnPoint Q 1 ‖z - Q‖ θ = z) (hl : l ∈ Ioc (0 : ℝ) 1) :
    turnPoint Q 1 (l * ‖z - Q‖) θ ∉ spots := by
  rcases hl.2.eq_or_lt with rfl | hl1
  · rwa [one_mul, hθ]
  obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 hθ
  simp only [turnPoint_re, turnPoint_im, Int.cast_one, one_mul] at e₁ e₂
  obtain ⟨m, n, hm, hn⟩ := hQ
  rintro ⟨m', n', hm', hn'⟩
  simp only [turnPoint_re, turnPoint_im, Int.cast_one, one_mul, mul_assoc, hm, hn] at hm' hn'
  rw [hm] at e₁ h1
  rw [hn] at e₂
  have hre : l * (z.re - m / 2) = ((m' - m : ℤ) : ℝ) / 2 := by
    push_cast
    linear_combination hm' - l * e₁
  have hm0 : m' - m = 0 := Int.abs_lt_one_iff.1 (by
    have : |((m' - m : ℤ) : ℝ)| < 1 := by
      obtain ⟨g1, g2⟩ := abs_le.1 h1
      rw [abs_lt]
      constructor <;> nlinarith [hl.1]
    exact_mod_cast this)
  rw [hm0, Int.cast_zero, zero_div, mul_eq_zero] at hre
  have hzre : z.re = Q.re := by linarith [hre.resolve_left hl.1.ne']
  have hlt := h0 hzre
  rw [hn] at hlt
  have him : l * (z.im - n) = ((n' - n : ℤ) : ℝ) := by
    push_cast
    linear_combination hn' - l * e₂
  have hn0 : n' - n = 0 := Int.abs_lt_one_iff.1 (by
    have : |((n' - n : ℤ) : ℝ)| < 1 := by
      rw [← him, abs_mul, abs_of_pos hl.1]
      nlinarith [abs_nonneg (z.im - n), hl.1]
    exact_mod_cast this)
  rw [hn0, Int.cast_zero, mul_eq_zero] at him
  exact hz ⟨m, n, by linarith [hre.resolve_left hl.1.ne'], by linarith [him.resolve_left hl.1.ne']⟩

/-- **Equal turns give homotopic curves.** Two curves about a spot, given in polar coordinates,
with the same radii and angles at the ends, that shrink towards the spot off the spots, are
homotopic off the spots with the ends fixed. -/
theorem exists_polar_homotopy {Q : ℂ} (hQ : Q ∈ spots) {r r' θ θ' : ℝ → ℝ}
    (hr : Continuous r) (hr' : Continuous r') (hθ : Continuous θ) (hθ' : Continuous θ')
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r t) (hpos' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r' t)
    (hstar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l ∈ Ioc (0 : ℝ) 1, turnPoint Q 1 (l * r t) (θ t) ∉ spots)
    (hstar' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l ∈ Ioc (0 : ℝ) 1, turnPoint Q 1 (l * r' t) (θ' t) ∉ spots)
    (h0 : r 0 = r' 0 ∧ θ 0 = θ' 0) (h1 : r 1 = r' 1 ∧ θ 1 = θ' 1) :
    ∃ G : ℝ × ℝ → ℂ, Continuous G ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = turnPoint Q 1 (r t) (θ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (1, t) = turnPoint Q 1 (r' t) (θ' t)) ∧
      (∀ s, G (s, 0) = turnPoint Q 1 (r 0) (θ 0) ∧ G (s, 1) = turnPoint Q 1 (r 1) (θ 1)) ∧
      ∀ p, G p ∉ spots := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hr.prodMk hr').continuousOn)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 zero_le_one))
  set ε := 1 / (4 * (C + 1))
  have hε0 : 0 < ε := by positivity
  have hεC : ε * C < 1 / 4 := by
    simp only [ε]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hε1 : ε ≤ 1 := by
    simp only [ε]
    rw [div_le_one (by positivity)]
    linarith
  set c : ℝ → ℝ := fun x => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) with hcdef
  have hc : Continuous c := by fun_prop
  have hcI : ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun x => (projIcc (0 : ℝ) 1 zero_le_one x).2
  have hc0 : ∀ x ≤ 0, c x = 0 := fun x hx => by simp [c, projIcc_of_le_left _ hx]
  have hc1 : ∀ x, 1 ≤ x → c x = 1 := fun x hx => by simp [c, projIcc_of_right_le _ hx]
  set K : ℝ → ℝ := fun s => c (3 * s) - c (3 * s - 2)
  set m : ℝ → ℝ := fun s => c (3 * s - 1)
  have hK : ∀ s, K s ∈ Icc (0 : ℝ) 1 := fun s => by
    refine ⟨?_, by simp only [K]; linarith [(hcI (3 * s)).2, (hcI (3 * s - 2)).1]⟩
    rcases le_total (3 * s - 2) 0 with g | g
    · simp only [K, hc0 _ g]; linarith [(hcI (3 * s)).1]
    · simp only [K, hc1 (3 * s) (by linarith)]; linarith [(hcI (3 * s - 2)).2]
  set u : ℝ × ℝ → ℝ := fun p => c ((c p.2 - K p.1 / 3) / (1 - 2 * K p.1 / 3))
  set lam : ℝ × ℝ → ℝ := fun p => max (1 - K p.1 * (1 - ε))
    (max (1 - 3 * c p.2 * (1 - ε)) (1 - 3 * (1 - c p.2) * (1 - ε)))
  have hden : ∀ s, 0 < 1 - 2 * K s / 3 := fun s => by linarith [(hK s).2]
  have huc : Continuous u := hc.comp <| Continuous.div (by fun_prop) (by fun_prop)
    fun p => (hden p.1).ne'
  have hlam : ∀ p, lam p ∈ Ioc (0 : ℝ) 1 := fun p => by
    obtain ⟨g1, g2⟩ := hK p.1
    obtain ⟨t1, t2⟩ := hcI p.2
    refine ⟨lt_of_lt_of_le (by nlinarith) (le_max_left _ _), max_le (by nlinarith)
      (max_le (by nlinarith) (by nlinarith))⟩
  set G : ℝ × ℝ → ℂ := fun p =>
    turnPoint Q 1 (lam p * (r (u p) + m p.1 * (r' (u p) - r (u p))))
      (θ (u p) + m p.1 * (θ' (u p) - θ (u p)))
  have hG : Continuous G := by
    have hl : Continuous lam := by fun_prop
    have hm : Continuous fun p : ℝ × ℝ => m p.1 := by fun_prop
    exact (show Continuous fun x : ℝ × ℝ => turnPoint Q 1 x.1 x.2 from
      (show Continuous fun x : ℝ × ℝ => ((Q.re + (x.1 * Real.cos x.2) : ℝ) : ℂ) +
        ((Q.im + x.1 * Real.sin x.2 : ℝ) : ℂ) * I by fun_prop).congr fun x =>
          Complex.ext (by simp [-Complex.ofReal_cos, -Complex.ofReal_sin])
            (by simp [-Complex.ofReal_cos, -Complex.ofReal_sin])).comp
      (((hl).mul ((hr.comp huc).add (hm.mul ((hr'.comp huc).sub (hr.comp huc))))).prodMk
        ((hθ.comp huc).add (hm.mul ((hθ'.comp huc).sub (hθ.comp huc)))))
  have hend : ∀ t, t = (0 : ℝ) ∨ t = 1 → ∀ s, u (s, t) = t ∧ lam (s, t) = 1 := by
    rintro t (rfl | rfl) s <;> obtain ⟨g1, g2⟩ := hK s <;> constructor
    · exact hc0 _ (div_nonpos_of_nonpos_of_nonneg (by rw [hc0 0 le_rfl]; linarith) (hden s).le)
    · simp only [lam, hc0 0 le_rfl, mul_zero, zero_mul, sub_zero, mul_one]
      rw [max_eq_left (show 1 - 3 * (1 - ε) ≤ 1 by linarith), max_eq_right (by nlinarith)]
    · exact hc1 _ ((one_le_div (hden s)).2 (by rw [hc1 1 le_rfl]; linarith))
    · simp only [lam, hc1 1 le_rfl, sub_self, mul_zero, zero_mul, sub_zero, mul_one]
      rw [max_eq_right (show 1 - 3 * (1 - ε) ≤ 1 by linarith), max_eq_right (by nlinarith)]
  have huI : ∀ p, u p ∈ Icc (0 : ℝ) 1 := fun p => hcI _
  have hstill : ∀ s, K s = 0 → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) = t ∧ lam (s, t) = 1 := by
    intro s hs t ht
    have e : c t = t := by simp [c, projIcc_of_mem _ ht]
    refine ⟨by simp only [u, hs, e]; simpa using e, ?_⟩
    simp only [lam, hs, zero_mul, sub_zero, e]
    refine max_eq_left (max_le ?_ ?_) <;> nlinarith [ht.1, ht.2]
  refine ⟨G, hG, fun t ht => ?_, fun t ht => ?_, fun s => ?_, fun p => ?_⟩
  · obtain ⟨e₁, e₂⟩ := hstill 0 (by norm_num [K, hc0]) t ht
    simp [G, e₁, e₂, show m 0 = 0 by norm_num [m, hc0]]
  · obtain ⟨e₁, e₂⟩ := hstill 1 (by norm_num [K, hc1]) t ht
    simp [G, e₁, e₂, show m 1 = 1 by norm_num [m, hc1]]
  · obtain ⟨a₁, a₂⟩ := hend 0 (Or.inl rfl) s
    obtain ⟨b₁, b₂⟩ := hend 1 (Or.inr rfl) s
    constructor
    · simp [G, a₁, a₂, ← h0.1, ← h0.2]
    · simp [G, b₁, b₂, ← h1.1, ← h1.2]
  obtain ⟨s, t⟩ := p
  obtain ⟨hm0, hm1⟩ := hcI (3 * s - 1)
  rcases hm0.eq_or_lt with g | g
  · simp only [G, m, ← g, zero_mul, add_zero]
    exact hstar _ (huI _) _ (hlam _)
  rcases hm1.eq_or_lt with g' | g'
  · simp only [G, m, g', one_mul, add_sub_cancel]
    exact hstar' _ (huI _) _ (hlam _)
  -- while the angles change the curve is shrunk
  have hK1 : K s = 1 := by
    have l1 : 1 < 3 * s := by
      by_contra h
      rw [hc0 _ (by linarith)] at g
      exact g.false
    have l2 : 3 * s < 2 := by
      by_contra h
      rw [hc1 _ (by linarith)] at g'
      exact g'.false
    simp only [K, hc1 _ l1.le, hc0 (3 * s - 2) (by linarith), sub_zero]
  obtain ⟨hu0, hu1⟩ := huI (s, t)
  rcases hu0.eq_or_lt with e | e
  · simp only [G, ← e, ← h0.1, ← h0.2, sub_self, mul_zero, add_zero]
    exact hstar 0 (left_mem_Icc.2 zero_le_one) _ (hlam _)
  rcases hu1.eq_or_lt with e' | e'
  · simp only [G, e', ← h1.1, ← h1.2, sub_self, mul_zero, add_zero]
    exact hstar 1 (right_mem_Icc.2 zero_le_one) _ (hlam _)
  have hmid : c t ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
    have e₁ : 0 < (c t - K s / 3) / (1 - 2 * K s / 3) := by
      by_contra h
      simp only [u, hc0 _ (not_lt.1 h)] at e
      exact e.false
    have e₂ : (c t - K s / 3) / (1 - 2 * K s / 3) < 1 := by
      by_contra h
      simp only [u, hc1 _ (not_lt.1 h)] at e'
      exact e'.false
    rw [hK1] at e₁ e₂
    norm_num at e₁ e₂
    constructor <;> linarith
  have hlamε : lam (s, t) ≤ ε := by
    simp only [lam, hK1, one_mul]
    refine max_le (by linarith) (max_le ?_ ?_) <;> nlinarith [hmid.1, hmid.2]
  have hR : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ C ∧ r' x ≤ C := fun x hx =>
    ⟨(le_abs_self _).trans ((norm_fst_le (r x, r' x)).trans (hC x hx)),
      (le_abs_self _).trans ((norm_snd_le (r x, r' x)).trans (hC x hx))⟩
  obtain ⟨R1, R2⟩ := hR _ (huI (s, t))
  have r1 := hpos _ (huI (s, t))
  have r2 := hpos' _ (huI (s, t))
  set R := r (u (s, t)) + m s * (r' (u (s, t)) - r (u (s, t)))
  have hR0 : 0 < R := by simp only [R, m]; nlinarith
  have hRC : R ≤ C := by simp only [R, m]; nlinarith
  have hsmall : lam (s, t) * R < 1 / 4 := by nlinarith [(hlam (s, t)).1]
  intro hmem
  change turnPoint Q 1 (lam (s, t) * R) _ ∈ spots at hmem
  have hn := norm_turnPoint_one Q (mul_pos (hlam (s, t)).1 hR0).le
    (θ (u (s, t)) + m s * (θ' (u (s, t)) - θ (u (s, t))))
  rw [eq_of_mem_spots hQ hmem (by rw [hn]; linarith), sub_self, norm_zero] at hn
  exact (mul_pos (hlam (s, t)).1 hR0).ne hn

/-- Translates of the spots by the periods are spots. -/
theorem add_lattice_mem_spots_iff (z : ℂ) (p q : ℤ) : z + (p + q * I) ∈ spots ↔ z ∈ spots := by
  constructor <;> rintro ⟨m, n, e₁, e₂⟩
  · simp at e₁ e₂
    exact ⟨m - 2 * p, n - q, by push_cast; linarith, by push_cast; linarith⟩
  · exact ⟨m + 2 * p, n + q, by simp; linarith, by simp; linarith⟩

/-- **A piece of a periodic line replaced.** A homotopy off the spots of one piece with its ends
fixed gives one of the line. -/
theorem exists_replace_piece {p q : ℤ} {g : ℝ → ℂ} (hg : Continuous g)
    (hper : ∀ t, g (t + 1) = g t + (p + q * I)) (hoff : ∀ t, g t ∉ spots) {u w : ℝ} (huw : u < w)
    (hwu : w ≤ u + 1) {H : ℝ × ℝ → ℂ} (hH : Continuous H)
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, H (0, x) = g (u + x * (w - u)))
    (hends : ∀ s, H (s, 0) = g u ∧ H (s, 1) = g w) (hHoff : ∀ x, H x ∉ spots) :
    ∃ g' : ℝ → ℂ, Continuous g' ∧ (∀ t, g' (t + 1) = g' t + (p + q * I)) ∧
      (∀ t, g' t ∉ spots) ∧ IsPeriodicHomotopy spots (p + q * I) g g' ∧
      (∀ x ∈ Icc (0 : ℝ) 1, g' (u + x * (w - u)) = H (1, x)) ∧
      ∀ t : ℝ, (∀ j : ℤ, t + (j : ℝ) ∉ Ioo u w) → g' t = g t := by
  have hΔ : 0 < w - u := sub_pos.2 huw
  set f : ℝ → ℝ → ℂ := fun s y =>
    H (s, (projIcc (0 : ℝ) 1 zero_le_one (y / (w - u)) : ℝ)) - g (u + min y (w - u)) with hf
  have hfc : Continuous (uncurry f) := (hH.comp (by fun_prop)).sub (hg.comp (by fun_prop))
  have hzero : ∀ s y, 0 ≤ y → y = 0 ∨ w - u ≤ y → f s y = 0 := by
    rintro s y - (rfl | hy)
    · simp [f, (hends s).1, hΔ.le]
    · simp only [f, min_eq_right hy, projIcc_of_right_le zero_le_one ((one_le_div hΔ).2 hy)]
      simp [(hends s).2]
  set G : ℝ × ℝ → ℂ := fun x => g x.2 + f x.1 (Int.fract (x.2 - u))
  have hG : Continuous G := (hg.comp continuous_snd).add
    ((hfc.continuousOn.comp_fract' (f := f) fun s => by
      rw [hzero s 0 le_rfl (Or.inl rfl), hzero s 1 zero_le_one (Or.inr (by linarith))]).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)))
  have hpG : ∀ s t, G (s, t + 1) = G (s, t) + (p + q * I) := fun s t => by
    simp only [G, hper, show t + 1 - u = t - u + 1 by ring, Int.fract_add_one]
    ring
  -- in the piece the line is the homotopy, moved by whole periods
  have hval : ∀ s t, Int.fract (t - u) < w - u → G (s, t) =
      H (s, (projIcc (0 : ℝ) 1 zero_le_one (Int.fract (t - u) / (w - u)) : ℝ)) +
        (⌊t - u⌋ : ℂ) * (p + q * I) := fun s t ht => by
    simp only [G, f, min_eq_left ht.le]
    conv_lhs => rw [show t = u + Int.fract (t - u) + (⌊t - u⌋ : ℤ) by rw [Int.fract]; ring]
    rw [line_add_intCast hper]
    simp only [show u + Int.fract (t - u) + (⌊t - u⌋ : ℤ) - u =
      Int.fract (t - u) + (⌊t - u⌋ : ℤ) by ring, Int.fract_add_intCast, Int.fract_fract]
    ring
  have hout : ∀ s t, w - u ≤ Int.fract (t - u) → G (s, t) = g t := fun s t ht => by
    simp [G, hzero s _ (Int.fract_nonneg _) (Or.inr ht)]
  have hGoff : ∀ s t, G (s, t) ∉ spots := fun s t => by
    rcases lt_or_ge (Int.fract (t - u)) (w - u) with ht | ht
    · rw [hval s t ht, show (⌊t - u⌋ : ℂ) * (p + q * I) =
        ((⌊t - u⌋ * p : ℤ) : ℂ) + ((⌊t - u⌋ * q : ℤ) : ℂ) * I by push_cast; ring,
        add_lattice_mem_spots_iff]
      exact hHoff _
    · rw [hout s t ht]
      exact hoff t
  refine ⟨fun t => G (1, t), hG.comp (by fun_prop), fun t => hpG 1 t, fun t => hGoff 1 t,
    ⟨G, hG, fun t => ?_, fun t => rfl, hpG, hGoff⟩, fun x hx => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge (Int.fract (t - u)) (w - u) with ht | ht
    · have hI : Int.fract (t - u) / (w - u) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Int.fract_nonneg _) hΔ.le, (div_le_one hΔ).2 ht.le⟩
      simp only [G, f, projIcc_of_mem zero_le_one hI, min_eq_left ht.le, h0 _ hI,
        div_mul_cancel₀ _ hΔ.ne', sub_self, add_zero]
    · exact hout 0 t ht
  · rcases hx.2.eq_or_lt with rfl | hx1
    · rw [one_mul, add_sub_cancel, (hends 1).2]
      simp only [G]
      rcases hwu.eq_or_lt with e | e
      · rw [show w - u = 1 by linarith, Int.fract_one, hzero 1 0 le_rfl (Or.inl rfl), add_zero]
      · rw [Int.fract_eq_self.2 ⟨hΔ.le, by linarith⟩, hzero 1 _ hΔ.le (Or.inr le_rfl), add_zero]
    have hlt : x * (w - u) < w - u := by nlinarith
    have hfr : Int.fract (u + x * (w - u) - u) = x * (w - u) := by
      rw [add_sub_cancel_left, Int.fract_eq_self]
      exact ⟨mul_nonneg hx.1 hΔ.le, by linarith⟩
    simp only [G, f, hfr, mul_div_cancel_right₀ x hΔ.ne', projIcc_of_mem zero_le_one hx,
      min_eq_left hlt.le]
    ring
  · show G (1, t) = g t
    rcases lt_or_ge (Int.fract (t - u)) (w - u) with h | h
    · have hz : Int.fract (t - u) = 0 := by
        by_contra hne
        refine ht (-⌊t - u⌋) ?_
        have := lt_of_le_of_ne (Int.fract_nonneg (t - u)) (Ne.symm hne)
        have e : t + ((-⌊t - u⌋ : ℤ) : ℝ) = u + Int.fract (t - u) := by
          rw [Int.fract]; push_cast; ring
        rw [e]
        constructor <;> linarith
      simp [G, hz, hzero 1 0 le_rfl (Or.inl rfl)]
    · exact hout 1 t h

end Manifold3.SeifertIsotopy

end
