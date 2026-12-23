import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord
import Canon.Other.Proofs.Lemmas.Topology.FibreKnots

/-!
# The standard handle and the model birth as heights over a plane

In the coordinates `(u, v, w)` of a birth of signs `1`, `-1`, write `t = v ^ 2`. The function of
the birth, and a function whose non-positive set is the lower half space with an upper half torus
added, both increase strictly in `t` over each point `(u, w)`. So each set is given by the
root of its function, and far out the two roots agree.

## Main definitions

* `flatHeight p t`, `bentHeight p t`: the functions of the birth;
* `handleHeight p t`: that of the standard handle.

## Main results

* `exists_bentRoot`, `exists_handleRoot`: the continuous roots;
* `max_root_eq_of_far`: the roots agree far out.
-/

noncomputable section

open Set Real

namespace Canon.CassonHeegaard

/-- The function without critical points over `p = (u, w)` at `t = v ^ 2`. -/
def flatHeight (p : ℝ × ℝ) (t : ℝ) : ℝ := p.1 ^ 3 / 3 + p.1 + t - p.2 ^ 2

/-- The function of the birth over `p = (u, w)` at `t = v ^ 2`, continued to negative `t`. -/
def bentHeight (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  flatHeight p t - 2 * smoothTransition (2 - (p.1 ^ 2 + max t 0 + p.2 ^ 2) / 1024) * p.1

/-- The torus about the handle, in the coordinates scaled by `√(8 / 27)`, `1` and `1 / 4`. -/
def torusHeight (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  (√(27 / 8 * p.2 ^ 2 + max (flatHeight p t) 0 ^ 2) - 2) ^ 2 + 16 * t - 1 / 4

/-- A function whose non-positive set is the lower side with the handle. -/
def handleHeight (p : ℝ × ℝ) (t : ℝ) : ℝ := min (flatHeight p t) (torusHeight p t)

theorem continuous_bentHeight : Continuous fun q : (ℝ × ℝ) × ℝ => bentHeight q.1 q.2 := by
  have := (smoothTransition.contDiff (n := 0)).continuous
  unfold bentHeight flatHeight
  fun_prop

/-- Continuity of the function of the birth at a fixed `t`. -/
theorem continuous_bentHeight_left (t : ℝ) : Continuous fun p => bentHeight p t := by
  simpa [Function.comp_def] using continuous_bentHeight.comp (continuous_id.prodMk
    (continuous_const (y := t)))

theorem continuous_handleHeight : Continuous fun q : (ℝ × ℝ) × ℝ => handleHeight q.1 q.2 := by
  unfold handleHeight torusHeight flatHeight
  fun_prop

/-- The transition is monotone and has slope at most two. -/
theorem smoothTransition_sub_le {x y : ℝ} (h : x ≤ y) :
    0 ≤ smoothTransition y - smoothTransition x ∧
      smoothTransition y - smoothTransition x ≤ 2 * (y - x) :=
  ⟨sub_nonneg.2 (smoothTransition.monotone h),
    image_sub_le_mul_sub_of_deriv_le (smoothTransition.contDiff (n := 1)).differentiable_one
      (fun z => deriv_smoothTransition_le_two z) h⟩

/-- Where the cut-off is gone the function of the birth is the one without critical points. -/
theorem bentHeight_eq_flat {p : ℝ × ℝ} {t : ℝ} (h : 2048 ≤ p.1 ^ 2 + max t 0 + p.2 ^ 2) :
    bentHeight p t = flatHeight p t := by
  rw [bentHeight, smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul, sub_zero]

/-- The function of the birth increases in `t`. -/
theorem strictMono_bentHeight (p : ℝ × ℝ) : StrictMono (bentHeight p) := by
  intro t t' htt
  set m := max t 0
  set m' := max t' 0
  have hm : m ≤ m' := max_le_max_right 0 htt.le
  have hm2 : m' - m ≤ t' - t := by
    simp only [m, m']
    rcases le_total t 0 with h | h <;> rcases le_total t' 0 with h' | h' <;> simp [h, h'] <;>
      linarith
  set x := 2 - (p.1 ^ 2 + m + p.2 ^ 2) / 1024
  set x' := 2 - (p.1 ^ 2 + m' + p.2 ^ 2) / 1024
  obtain ⟨h0, h1⟩ := smoothTransition_sub_le (show x' ≤ x by simp only [x, x']; linarith)
  show flatHeight p t - 2 * smoothTransition x * p.1 <
    flatHeight p t' - 2 * smoothTransition x' * p.1
  rcases le_or_gt |p.1| 46 with hu | hu
  · obtain ⟨hu₀, hu₁⟩ := abs_le.1 hu
    have : x - x' ≤ (t' - t) / 1024 := by simp only [x, x']; linarith
    simp only [flatHeight]
    nlinarith
  · have hsq : 2048 ≤ p.1 ^ 2 := by nlinarith [sq_abs p.1, abs_nonneg p.1]
    rw [smoothTransition.zero_of_nonpos (x := x) (by
        have : 0 ≤ m := le_max_right _ _
        simp only [x]; nlinarith [sq_nonneg p.2]),
      smoothTransition.zero_of_nonpos (x := x') (by
        have : 0 ≤ m' := le_max_right _ _
        simp only [x']; nlinarith [sq_nonneg p.2])]
    simp only [flatHeight]
    linarith

/-- The distance to the core of the half torus grows at most as fast as the height. -/
theorem sq_sqrt_sub_two_le {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
    (√(c + a ^ 2) - 2) ^ 2 - 4 * (b - a) ≤ (√(c + b ^ 2) - 2) ^ 2 := by
  have hsq : ∀ z : ℝ, √(c + z ^ 2) ^ 2 = c + z ^ 2 := fun z =>
    sq_sqrt (add_nonneg hc (sq_nonneg z))
  have h1 : √(c + a ^ 2) ≤ √(c + b ^ 2) :=
    sqrt_le_sqrt (by nlinarith)
  have ha' : a ≤ √(c + a ^ 2) := le_sqrt_of_sq_le (by linarith)
  have h2 : √(c + b ^ 2) ≤ √(c + a ^ 2) + (b - a) :=
    sqrt_le_iff.2 ⟨by linarith [sqrt_nonneg (c + a ^ 2)], by nlinarith [hsq a, ha', hab]⟩
  nlinarith [sqrt_nonneg (c + a ^ 2), sqrt_nonneg (c + b ^ 2)]

/-- The torus function increases in `t`. -/
theorem strictMono_torusHeight (p : ℝ × ℝ) : StrictMono (torusHeight p) := by
  intro t t' htt
  have hle : max (flatHeight p t) 0 ≤ max (flatHeight p t') 0 :=
    max_le_max_right 0 (by simp only [flatHeight]; linarith)
  have hd : max (flatHeight p t') 0 - max (flatHeight p t) 0 ≤ t' - t := by
    rcases le_total (flatHeight p t) 0 with h | h <;>
      rcases le_total (flatHeight p t') 0 with h' | h' <;> simp [h, h'] <;>
      simp only [flatHeight] at * <;> linarith
  have := sq_sqrt_sub_two_le (show 0 ≤ 27 / 8 * p.2 ^ 2 by positivity) (le_max_right _ _) hle
  simp only [torusHeight]
  linarith

/-- The function of the handle increases in `t`. -/
theorem strictMono_handleHeight (p : ℝ × ℝ) : StrictMono (handleHeight p) := fun t t' h =>
  min_lt_min (by simp only [flatHeight]; linarith) (strictMono_torusHeight p h)

/-- A continuous root of the function of the birth. -/
theorem exists_bentRoot : ∃ r : ℝ × ℝ → ℝ, Continuous r ∧ ∀ p t,
    (bentHeight p t < 0 ↔ t < r p) ∧ (bentHeight p t = 0 ↔ t = r p) ∧
      (0 < bentHeight p t ↔ r p < t) := by
  refine exists_continuous_zero (F := bentHeight)
    continuous_bentHeight_left
    strictMono_bentHeight fun p => ?_
  set N := |p.1 ^ 3 / 3 + p.1 - p.2 ^ 2| + 2 * |p.1| + 1
  have hb : ∀ t, |bentHeight p t - t| ≤ N - 1 := fun t => by
    set x := 2 - (p.1 ^ 2 + max t 0 + p.2 ^ 2) / 1024
    have h0 := smoothTransition.nonneg x
    have h1 := smoothTransition.le_one x
    rw [show bentHeight p t - t = (p.1 ^ 3 / 3 + p.1 - p.2 ^ 2) -
      2 * smoothTransition x * p.1 by simp only [bentHeight, flatHeight, x]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * smoothTransition x by linarith)]
    simp only [N]
    nlinarith [abs_nonneg p.1]
  have hN : 0 < N := by positivity
  have := intermediate_value_Icc (show -N ≤ N by linarith)
    (continuous_bentHeight.comp (Continuous.prodMk_right p)).continuousOn
  obtain ⟨t, -, ht⟩ := this ⟨by
    have := abs_le.1 (hb (-N)); show bentHeight p (-N) ≤ 0; linarith, by
    have := abs_le.1 (hb N); show 0 ≤ bentHeight p N; linarith⟩
  exact ⟨t, ht⟩

/-- A continuous root of the function of the handle. -/
theorem exists_handleRoot : ∃ r : ℝ × ℝ → ℝ, Continuous r ∧ ∀ p t,
    (handleHeight p t < 0 ↔ t < r p) ∧ (handleHeight p t = 0 ↔ t = r p) ∧
      (0 < handleHeight p t ↔ r p < t) := by
  refine exists_continuous_zero (F := handleHeight)
    (fun t => continuous_handleHeight.comp (continuous_id.prodMk continuous_const))
    strictMono_handleHeight fun p => ?_
  set N := |p.1 ^ 3 / 3 + p.1 - p.2 ^ 2| + 1
  have hb := abs_le.1 (show |p.1 ^ 3 / 3 + p.1 - p.2 ^ 2| ≤ N - 1 by simp [N])
  have hN : 1 ≤ N := le_add_of_nonneg_left (abs_nonneg _)
  have := intermediate_value_Icc (show -N ≤ N by linarith)
    (continuous_handleHeight.comp (Continuous.prodMk_right p)).continuousOn
  have hlo : handleHeight p (-N) ≤ 0 :=
    (min_le_left _ _).trans (by simp only [flatHeight]; linarith)
  have hhi : 0 ≤ handleHeight p N := by
    refine le_min (by simp only [flatHeight]; linarith) ?_
    have := sq_nonneg (√(27 / 8 * p.2 ^ 2 + max (flatHeight p N) 0 ^ 2) - 2)
    simp only [torusHeight]
    linarith
  obtain ⟨t, -, ht⟩ := this ⟨hlo, hhi⟩
  exact ⟨t, ht⟩

/-- Outside a small ball the handle adds nothing. -/
theorem torusHeight_pos {p : ℝ × ℝ} {t : ℝ} (ht : 0 ≤ t) (hF : 0 ≤ flatHeight p t)
    (h : 16 < p.1 ^ 2 + t + p.2 ^ 2) : 0 < torusHeight p t := by
  by_contra! hQ
  simp only [torusHeight, max_eq_left hF] at hQ
  set R := √(27 / 8 * p.2 ^ 2 + flatHeight p t ^ 2)
  have hR : R ^ 2 = 27 / 8 * p.2 ^ 2 + flatHeight p t ^ 2 := sq_sqrt (by positivity)
  have hR' : R ≤ 5 / 2 := by nlinarith [sqrt_nonneg (27 / 8 * p.2 ^ 2 + flatHeight p t ^ 2)]
  have hR2 : R ^ 2 ≤ 25 / 4 := by nlinarith [sqrt_nonneg (27 / 8 * p.2 ^ 2 + flatHeight p t ^ 2)]
  have hw : p.2 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (flatHeight p t)]
  have ht' : t ≤ 1 := by nlinarith [sq_nonneg (R - 2)]
  have hF' : flatHeight p t ≤ 5 / 2 := by nlinarith [sq_nonneg p.2]
  simp only [flatHeight] at hF hF'
  have hu : p.1 ≤ 3 := by
    by_contra! hu
    nlinarith [mul_pos (sub_pos.2 hu) (sub_pos.2 hu)]
  have hu' : -3 ≤ p.1 := by
    by_contra! hu
    nlinarith [mul_pos (sub_pos.2 hu) (sub_pos.2 hu)]
  nlinarith

/-- Outside a small ball the handle is on the sides of the plane. -/
theorem handleHeight_nonpos_iff {p : ℝ × ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : 16 < p.1 ^ 2 + t + p.2 ^ 2) : handleHeight p t ≤ 0 ↔ flatHeight p t ≤ 0 := by
  refine ⟨fun h' => ?_, fun h' => (min_le_left _ _).trans h'⟩
  rcases min_le_iff.1 h' with h'' | h''
  · exact h''
  · by_contra! hF
    exact (torusHeight_pos ht hF.le h).not_ge h''

/-- The roots agree far out. -/
theorem max_root_eq_of_far {p : ℝ × ℝ} {rA rB : ℝ}
    (hA : ∀ t, (handleHeight p t = 0 ↔ t = rA) ∧ (0 < handleHeight p t ↔ rA < t))
    (hB : ∀ t, (bentHeight p t = 0 ↔ t = rB) ∧ (0 < bentHeight p t ↔ rB < t))
    (h : 2048 ≤ p.1 ^ 2 + max rA 0 + p.2 ^ 2 ∨ 2048 ≤ p.1 ^ 2 + max rB 0 + p.2 ^ 2) :
    max rA 0 = max rB 0 := by
  have key : ∀ t, 0 ≤ t → 2048 ≤ p.1 ^ 2 + t + p.2 ^ 2 →
      (handleHeight p t ≤ 0 ↔ bentHeight p t ≤ 0) := fun t ht h' => by
    rw [bentHeight_eq_flat (by rwa [max_eq_left ht]), handleHeight_nonpos_iff ht (by linarith)]
  have le_iff : ∀ t, (handleHeight p t ≤ 0 ↔ t ≤ rA) ∧ (bentHeight p t ≤ 0 ↔ t ≤ rB) := fun t =>
    ⟨by rw [← not_lt, (hA t).2, not_lt], by rw [← not_lt, (hB t).2, not_lt]⟩
  by_cases hp : 2048 ≤ p.1 ^ 2 + p.2 ^ 2
  · refine le_antisymm ?_ ?_ <;> refine max_le ?_ (le_max_right _ _)
    · rcases le_or_gt rA 0 with h0 | h0
      · exact h0.trans (le_max_right _ _)
      · exact le_max_of_le_left ((le_iff rA).2.1 ((key rA h0.le (by linarith)).1
          ((le_iff rA).1.2 le_rfl)))
    · rcases le_or_gt rB 0 with h0 | h0
      · exact h0.trans (le_max_right _ _)
      · exact le_max_of_le_left ((le_iff rB).1.1 ((key rB h0.le (by linarith)).2
          ((le_iff rB).2.2 le_rfl)))
  -- the larger root is positive, and both functions vanish there
  rcases h with h | h
  · have h0 : 0 < rA := by by_contra! h0; rw [max_eq_right h0] at h; linarith
    rw [max_eq_left h0.le] at h
    have hz : flatHeight p rA = 0 := by
      rcases min_choice (flatHeight p rA) (torusHeight p rA) with e | e
      · exact e.symm.trans ((hA rA).1.2 rfl)
      · have hF : 0 ≤ flatHeight p rA := ((hA rA).1.2 rfl).symm.le.trans (min_le_left _ _)
        exact absurd (e.symm.trans ((hA rA).1.2 rfl))
          (torusHeight_pos h0.le hF (by linarith)).ne'
    have : rA = rB := (hB rA).1.1 (by rw [bentHeight_eq_flat (by rwa [max_eq_left h0.le]), hz])
    rw [this]
  · have h0 : 0 < rB := by by_contra! h0; rw [max_eq_right h0] at h; linarith
    rw [max_eq_left h0.le] at h
    have hz := (hB rB).1.2 rfl
    rw [bentHeight_eq_flat (by rwa [max_eq_left h0.le])] at hz
    have : rB = rA := (hA rB).1.1 (le_antisymm ((min_le_left _ _).trans hz.le)
      (le_min hz.ge (torusHeight_pos h0.le hz.ge (by linarith)).le))
    rw [this]

end Canon.CassonHeegaard
