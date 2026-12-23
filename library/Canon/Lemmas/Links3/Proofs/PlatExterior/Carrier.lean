/-
The exterior of a plat in a box.
-/
import Canon.Lemmas.Braid.PlatExterior.Model
import Canon.Published3.Braid.PlatExterior

/-!
# The exterior of a plat in a box

The compact model of the exterior of a plat is cut out of a box that contains the closed strands.

## Main results

* `Published3.Links.PlatExterior.carrier_eq`: it is the part in this box of the exterior of the
  plat closure. Its words are read from bottom to top.
-/

open Braid.PlatExterior Braid.Straighten

namespace Published3.Links.PlatExterior

variable {m r : ℕ}

/-- The distance of two points of space. -/
theorem dist_sq (q p : ℂ × ℝ) : dist (WithLp.toLp 2 q) (WithLp.toLp 2 p) ^ 2 =
    (q.1.re - p.1.re) ^ 2 + (q.1.im - p.1.im) ^ 2 + (q.2 - p.2) ^ 2 := by
  rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
  change dist q.1 p.1 ^ 2 + dist q.2 p.2 ^ 2 = _
  rw [Complex.dist_eq, Real.dist_eq, sq_abs, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The point `m + 2 i + 1 / 2` is the middle of the pair `i`. -/
theorem loopRadius_sq (i : ℕ) (q : ℂ × ℝ) : loopRadius m i q ^ 2 =
    (q.1.re - (m + 2 * i + 1 / 2)) ^ 2 + max 0 (|q.2| - 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The points in the plane of the picture at distance `1 / 2` from the axis of the pair `i` form
the closed strand `i`. -/
theorem mem_closed_iff (i : ℕ) (p : ℂ × ℝ) :
    (p.1.re - (m + 2 * i + 1 / 2)) ^ 2 + max 0 (|p.2| - 1) ^ 2 = (1 / 2) ^ 2 ↔
      loopRadius m i p = 1 / 2 := by
  have h : 0 ≤ loopRadius m i p := Real.sqrt_nonneg _
  rw [← loopRadius_sq, sq_eq_sq₀ h (by norm_num)]

/-- A point of a closed strand is at least as far as the coordinates say. -/
theorem le_dist_sq (i : ℕ) (q : ℂ × ℝ) {p : ℂ × ℝ} (hi : p.1.im = 0)
    (hp : loopRadius m i p = 1 / 2) :
    (loopRadius m i q - 1 / 2) ^ 2 + q.1.im ^ 2 ≤
      dist (WithLp.toLp 2 q) (WithLp.toLp 2 p) ^ 2 := by
  let v : ℂ × ℝ → ℂ := fun q => ⟨q.1.re - pairCentre m i, max 0 (|q.2| - 1)⟩
  have hv : ∀ q, ‖v q‖ = loopRadius m i q := fun q => by
    rw [Complex.norm_def, Complex.normSq_apply, loopRadius, sq, sq]
  have h1 : (loopRadius m i q - 1 / 2) ^ 2 ≤ ‖v q - v p‖ ^ 2 := by
    rw [← hp, ← hv, ← hv, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  have h2 : |max 0 (|q.2| - 1) - max 0 (|p.2| - 1)| ≤ |q.2 - p.2| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_right]
    exact abs_abs_sub_abs_le _ _
  have h3 := sq_le_sq.2 h2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    sub_sub_sub_cancel_right] at h1
  rw [dist_sq, hi, sub_zero]
  linarith

/-- A closed strand has a point at the distance that the coordinates give, unless the given point
lies on the axis. -/
theorem exists_dist_sq_eq (i : ℕ) (q : ℂ × ℝ) (h0 : 0 < loopRadius m i q) :
    ∃ p : ℂ × ℝ, p.1.im = 0 ∧ loopRadius m i p = 1 / 2 ∧
      dist (WithLp.toLp 2 q) (WithLp.toLp 2 p) ^ 2 =
        (loopRadius m i q - 1 / 2) ^ 2 + q.1.im ^ 2 := by
  have hρ := loopRadius_sq (m := m) i q
  set ρ := loopRadius m i q
  set a := q.1.re - (m + 2 * i + 1 / 2) with ha
  set v := max 0 (|q.2| - 1) with hv
  have hv0 : 0 ≤ v := le_max_left _ _
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, max 0 (|y| - 1) = v / (2 * ρ) ∧
      (q.2 - y) ^ 2 = (v - v / (2 * ρ)) ^ 2 := by
    rcases le_or_gt |q.2| 1 with h | h
    · have h1 : v = 0 := max_eq_left (by linarith)
      exact ⟨q.2, by rw [← hv, h1, zero_div], by rw [h1]; simp⟩
    · have h1 : v = |q.2| - 1 := max_eq_right (by linarith)
      have h2 : 0 ≤ v / (2 * ρ) := by positivity
      rcases abs_cases q.2 with ⟨h3, -⟩ | ⟨h3, -⟩
      · refine ⟨1 + v / (2 * ρ), ?_, ?_⟩
        · rw [abs_of_nonneg (by linarith), add_sub_cancel_left, max_eq_right h2]
        · rw [show q.2 = v + 1 by linarith]
          ring
      · refine ⟨-(1 + v / (2 * ρ)), ?_, ?_⟩
        · rw [abs_neg, abs_of_nonneg (by linarith), add_sub_cancel_left, max_eq_right h2]
        · rw [show q.2 = -(v + 1) by linarith]
          ring
  refine ⟨(((m + 2 * i + 1 / 2 + a / (2 * ρ) : ℝ) : ℂ), y), Complex.ofReal_im _, ?_, ?_⟩
  · rw [← mem_closed_iff, Complex.ofReal_re, hy1, add_sub_cancel_left, div_pow, div_pow,
      ← add_div, ← hρ]
    field_simp
  · rw [dist_sq, hy2, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      show q.1.re - (m + 2 * i + 1 / 2 + a / (2 * ρ)) = a - a / (2 * ρ) by rw [ha]; ring]
    have h1 : (a - a / (2 * ρ)) ^ 2 + q.1.im ^ 2 + (v - v / (2 * ρ)) ^ 2 =
        (a ^ 2 + v ^ 2) * (1 - 1 / (2 * ρ)) ^ 2 + q.1.im ^ 2 := by ring
    rw [h1, ← hρ]
    field_simp

/-- The exterior of the straight plat in coordinates. -/
theorem mem_straightExterior_iff {q : ℂ × ℝ} : q ∈ straightExterior m r ↔
    (∀ k : Fin m, 1 / 8 ≤ ‖q.1 - (k.val : ℂ)‖) ∧ ∀ i : Fin r, 0 ≤ loopFun m i q := by
  have h8 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  constructor
  · refine fun h => ⟨fun k => ?_, fun i => le_of_not_gt fun hi => ?_⟩
    · have h1 := h ((k : ℕ), q.2) (Or.inl ⟨k, rfl⟩)
      rw [WithLp.prod_dist_eq_of_L2] at h1
      change _ ≤ Real.sqrt (dist q.1 (k : ℕ) ^ 2 + dist q.2 q.2 ^ 2) at h1
      rwa [dist_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq dist_nonneg,
        Complex.dist_eq] at h1
    · rw [loopFun] at hi
      have h0 : 0 < loopRadius m i q := by nlinarith [sq_nonneg q.1.im]
      obtain ⟨p, hp1, hp2, hp3⟩ := exists_dist_sq_eq i q h0
      have h1 := pow_le_pow_left₀ h8 (h p (Or.inr ⟨i, hp1, (mem_closed_iff i p).2 hp2⟩)) 2
      linarith
  · rintro ⟨h1, h2⟩ p (⟨k, hk⟩ | ⟨i, hi, hp⟩)
    · refine (h1 k).trans ?_
      rw [WithLp.prod_dist_eq_of_L2]
      refine Real.le_sqrt_of_sq_le ?_
      change _ ≤ dist q.1 p.1 ^ 2 + dist q.2 p.2 ^ 2
      rw [hk, Complex.dist_eq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have h3 := le_dist_sq i q hi ((mem_closed_iff i p).1 hp)
      have h4 := h2 i
      rw [loopFun] at h4
      exact (sq_le_sq₀ h8 dist_nonneg).1 (by linarith)

/-- The homeomorphism of a word that is read from the bottom is that of the reversed word. -/
theorem twistHomeo_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    twistHomeo w = braidHomeo w.reverse :=
  Homeomorph.ext fun _ => rfl

/-- **The compact model of the exterior of a plat** is the part of the exterior of the plat
closure over the rectangle `[-1, m + 2 r - 1 / 8] × [-3, 3]` between the levels `-2` and `2`. The
model reads its word from bottom to top. -/
theorem carrier_eq (w : List (Fin (m + 2 * r - 1) × Bool)) : carrier m r w =
    platExterior m r w.reverse ∩
      (Set.Icc (-1) ((m + 2 * r : ℕ) - 1 / 8) ×ℂ Set.Icc (-3) 3) ×ˢ Set.Icc (-2) 2 := by
  ext q
  have hbox : ∀ p, p ∈ box (m + 2 * r) ↔
      p ∈ Set.Icc (-1 : ℝ) ((m + 2 * r : ℕ) - 1 / 8) ×ℂ Set.Icc (-3 : ℝ) 3 := fun p => Iff.rfl
  have h1 : ∀ p, p ∈ straight m r ↔
      p ∈ straightExterior m r ∧ p.1 ∈ box (m + 2 * r) ∧ p.2 ∈ Set.Icc (-2 : ℝ) 2 := fun p => by
    rw [mem_straightExterior_iff, straight, Set.mem_ofPred_eq]
    tauto
  have h2 : (twistHomeo w).symm q.1 ∈ box (m + 2 * r) ↔ q.1 ∈ box (m + 2 * r) := by
    rw [← twistHomeo_mem_box_iff w, Homeomorph.apply_symm_apply]
  rw [carrier, platExterior, Set.mem_inter_iff, Set.mem_prod, ← hbox, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq, h1, h1, h2, twistHomeo_eq]
  rcases le_or_gt q.2 0 with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_ge]

end Published3.Links.PlatExterior
