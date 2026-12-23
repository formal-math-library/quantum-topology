/-
A singular string link on two strings whose double point joins the two strings: a vertical string
and a string that winds once around a vertical axis and passes through it; the family that pushes
the winding string through the vertical one, and the two string links that resolve the double
point.  Also the singular string link in which one string winds `k` times through a vertical
string: it has `k` double points, each joining the two strings.
-/
import Canon.Tangle.SingularStringLink
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.KinkCurves

open Set
open scoped ContDiff

namespace TangleB

/-! ### The winding strand -/

/-- The strand that descends from `(3/4, 0, h)` to `(3/4, 0, 0)` while winding once around the
vertical axis over the point `(1/2, 0)`, at distance `1/4`, pushed in the direction of `x` by
`u / (8 (1 + u²))` at mid-height. For `u = 0` it passes through the vertical line over the point
`(1/4, 0)` at mid-height. -/
noncomputable def passUnfold (h u t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + Real.cos (2 * Real.pi * t) / 4 + u / (1 + u ^ 2) / 8 * Real.sin (Real.pi * t) ^ 2,
    Real.sin (2 * Real.pi * t) / 4, h * (1 - t))

/-- The winding strands depend smoothly on the family parameter and the curve parameter. -/
theorem passUnfold_contDiff (h : ℝ) : ContDiff ℝ ∞ fun x : ℝ × ℝ => passUnfold h x.1 x.2 := by
  have hd : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.1 / (1 + x.1 ^ 2) :=
    contDiff_fst.div (contDiff_const.add (contDiff_fst.pow 2)) (fun x => by positivity)
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.2) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.sin (2 * Real.pi * x.2) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hs1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.sin (Real.pi * x.2) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hx : ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 / 2 + Real.cos (2 * Real.pi * x.2) / 4 +
      x.1 / (1 + x.1 ^ 2) / 8 * Real.sin (Real.pi * x.2) ^ 2 :=
    (contDiff_const.add (hc.div_const 4)).add ((hd.div_const 8).mul (hs1.pow 2))
  have hy : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.sin (2 * Real.pi * x.2) / 4 := hs.div_const 4
  have hz : ContDiff ℝ ∞ fun x : ℝ × ℝ => h * (1 - x.2) :=
    contDiff_const.mul (contDiff_const.sub contDiff_snd)
  exact hx.prodMk (hy.prodMk hz)

/-- Each winding strand is smooth. -/
theorem passUnfold_contDiff_right (h u : ℝ) : ContDiff ℝ ∞ (passUnfold h u) := by
  unfold passUnfold
  fun_prop

/-- The velocity of a winding strand. -/
theorem passUnfold_hasDerivAt (h u t : ℝ) :
    HasDerivAt (passUnfold h u)
      (-(Real.pi / 2) * Real.sin (2 * Real.pi * t) +
          u / (1 + u ^ 2) / 8 * (2 * Real.pi * Real.sin (Real.pi * t) * Real.cos (Real.pi * t)),
        Real.pi / 2 * Real.cos (2 * Real.pi * t), -h) t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hx : HasDerivAt (fun t : ℝ => 1 / 2 + Real.cos (2 * Real.pi * t) / 4 +
      u / (1 + u ^ 2) / 8 * Real.sin (Real.pi * t) ^ 2)
      (-(Real.pi / 2) * Real.sin (2 * Real.pi * t) +
        u / (1 + u ^ 2) / 8 * (2 * Real.pi * Real.sin (Real.pi * t) * Real.cos (Real.pi * t))) t :=
    (((h2.cos.div_const 4).const_add (1 / 2)).add ((h1.sin.fun_pow 2).const_mul _)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hy : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t) / 4)
      (Real.pi / 2 * Real.cos (2 * Real.pi * t)) t :=
    (h2.sin.div_const 4).congr_deriv (by ring)
  have hz : HasDerivAt (fun t : ℝ => h * (1 - t)) (-h) t :=
    (((hasDerivAt_id' t).const_sub 1).const_mul h).congr_deriv (by ring)
  exact hx.prodMk (hy.prodMk hz)

/-- The velocity of a winding strand. -/
theorem deriv_passUnfold (h u t : ℝ) :
    deriv (passUnfold h u) t =
      (-(Real.pi / 2) * Real.sin (2 * Real.pi * t) +
          u / (1 + u ^ 2) / 8 * (2 * Real.pi * Real.sin (Real.pi * t) * Real.cos (Real.pi * t)),
        Real.pi / 2 * Real.cos (2 * Real.pi * t), -h) :=
  (passUnfold_hasDerivAt h u t).deriv

/-- A winding strand of non-zero height is nowhere stationary. -/
theorem deriv_passUnfold_ne_zero (u t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    deriv (passUnfold h u) t ≠ 0 := by
  rw [deriv_passUnfold]
  intro h0
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [Prod.snd_zero] at hz
  apply hh
  linarith

/-- The velocity at which a point of the winding strand moves when the family parameter leaves
`0`. -/
theorem deriv_passUnfold_param (h t : ℝ) :
    deriv (fun u => passUnfold h u t) 0 = (Real.sin (Real.pi * t) ^ 2 / 8, 0, 0) := by
  have hg : HasDerivAt (fun u : ℝ => u / (1 + u ^ 2)) 1 0 := by
    have hden : HasDerivAt (fun u : ℝ => 1 + u ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1
    have := (hasDerivAt_id' (0 : ℝ)).fun_div hden (by norm_num)
    simpa using this
  have hx : HasDerivAt (fun u : ℝ => 1 / 2 + Real.cos (2 * Real.pi * t) / 4 +
      u / (1 + u ^ 2) / 8 * Real.sin (Real.pi * t) ^ 2) (Real.sin (Real.pi * t) ^ 2 / 8) 0 :=
    (((hg.div_const 8).mul_const _).const_add _).congr_deriv (by ring)
  exact (hx.prodMk ((hasDerivAt_const (0 : ℝ) _).prodMk (hasDerivAt_const (0 : ℝ) _))).deriv

/-- The initial point of a winding strand. -/
theorem passUnfold_zero_right (h u : ℝ) : passUnfold h u 0 = (3 / 4, 0, h) := by
  simp only [passUnfold, mul_zero, Real.cos_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero, mul_one, add_zero]
  norm_num

/-- The final point of a winding strand. -/
theorem passUnfold_one_right (h u : ℝ) : passUnfold h u 1 = (3 / 4, 0, 0) := by
  simp only [passUnfold, mul_one, Real.cos_two_pi, Real.sin_two_pi, Real.sin_pi, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, add_zero, sub_self]
  norm_num

/-- Between its end points a winding strand stays in the open box `(0, 1) × (-1, 1) × (0, h)`. -/
theorem passUnfold_mem_box {h u t : ℝ} (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1) :
    passUnfold h u t ∈ openBox 1 h := by
  obtain ⟨ht0, ht1⟩ := ht
  have hc := Real.neg_one_le_cos (2 * Real.pi * t)
  have hc' := Real.cos_le_one (2 * Real.pi * t)
  have hs := Real.neg_one_le_sin (2 * Real.pi * t)
  have hs' := Real.sin_le_one (2 * Real.pi * t)
  have hg := abs_le.mp (abs_div_one_add_sq_le u)
  have hq0 : 0 ≤ Real.sin (Real.pi * t) ^ 2 := sq_nonneg _
  have hq1 : Real.sin (Real.pi * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hprod : |u / (1 + u ^ 2) / 8 * Real.sin (Real.pi * t) ^ 2| ≤ 1 / 16 := by
    rw [abs_mul, abs_div, abs_of_nonneg hq0, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h1 : |u / (1 + u ^ 2)| / 8 ≤ 1 / 16 := by
      have := abs_div_one_add_sq_le u
      linarith
    calc |u / (1 + u ^ 2)| / 8 * Real.sin (Real.pi * t) ^ 2 ≤ 1 / 16 * 1 :=
          mul_le_mul h1 hq1 hq0 (by norm_num)
      _ = 1 / 16 := by norm_num
  have hp := abs_le.mp hprod
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < 1 / 2 + Real.cos (2 * Real.pi * t) / 4 +
      u / (1 + u ^ 2) / 8 * Real.sin (Real.pi * t) ^ 2
    linarith [hp.1]
  · show 1 / 2 + Real.cos (2 * Real.pi * t) / 4 +
      u / (1 + u ^ 2) / 8 * Real.sin (Real.pi * t) ^ 2 < 1
    linarith [hp.2]
  · show -1 < Real.sin (2 * Real.pi * t) / 4
    linarith
  · show Real.sin (2 * Real.pi * t) / 4 < 1
    linarith
  · show 0 < h * (1 - t)
    exact mul_pos hh (by linarith)
  · show h * (1 - t) < h
    nlinarith

/-- Two points of winding strands of one non-zero height that coincide have the same
parameter. -/
theorem passUnfold_eq_param {h u u' t t' : ℝ} (hh : h ≠ 0)
    (heq : passUnfold h u t = passUnfold h u' t') : t = t' := by
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
  simp only [passUnfold] at hz
  have := mul_left_cancel₀ hh hz
  linarith

/-- A winding strand meets the vertical strand over the point `1/4`, run at the same speed,
exactly when its family parameter vanishes, and then exactly at mid-height. -/
theorem passUnfold_eq_vertical_iff {h : ℝ} (hh : h ≠ 0) (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (t' : ℝ) :
    passUnfold h u t = bowStrand (1 / 4) 0 h t' ↔ u = 0 ∧ t = 1 / 2 ∧ t' = 1 / 2 := by
  have hpi := Real.pi_pos
  constructor
  · intro heq
    have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
    have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
    have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) heq
    simp only [passUnfold, bowStrand] at hx hy hz
    have htt : t = t' := by
      have := mul_left_cancel₀ hh hz
      linarith
    have hsin : Real.sin (2 * Real.pi * t) = 0 := by linarith
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have htm : t = m / 2 := by
      have h2 : 2 * Real.pi * t = 2 * Real.pi * (m / 2) := by rw [← hm]; ring
      exact mul_left_cancel₀ (by positivity) h2
    have hm0 : (0 : ℝ) ≤ m := by linarith [ht.1]
    have hm2 : (m : ℝ) ≤ 2 := by linarith [ht.2]
    have hm0' : 0 ≤ m := by exact_mod_cast hm0
    have hm2' : m ≤ 2 := by exact_mod_cast hm2
    have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm012 with rfl | rfl | rfl
    · exfalso
      rw [htm] at hx
      norm_num at hx
    · have ht12 : t = 1 / 2 := by rw [htm]; norm_num
      rw [ht12, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi,
        show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hx
      have hu : u / (1 + u ^ 2) = 0 := by linarith
      have hu0 : u = 0 := by
        rcases div_eq_zero_iff.mp hu with h0 | h0
        · exact h0
        · exact absurd h0 (by positivity)
      exact ⟨hu0, ht12, htt ▸ ht12⟩
    · exfalso
      rw [htm] at hx
      norm_num at hx
  · rintro ⟨rfl, rfl, rfl⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show 1 / 2 + Real.cos (2 * Real.pi * (1 / 2)) / 4 +
        0 / (1 + 0 ^ 2) / 8 * Real.sin (Real.pi * (1 / 2)) ^ 2 = 1 / 4 + 0 * (2 * (1 / 2) - 1) ^ 2
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      norm_num
    · show Real.sin (2 * Real.pi * (1 / 2)) / 4 = 0
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
      norm_num

/-! ### The two strings -/

/-- The two strings: the vertical strand over the point `1/4` and the winding strand with family
parameter `u`. -/
noncomputable def passStrands (h u : ℝ) : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![bowStrand (1 / 4) 0 h, passUnfold h u]

/-- The two parameter points at mid-height: for the index true the one on the winding strand,
for the index false the one on the vertical strand. -/
noncomputable def passBranch {k : ℕ} (_ : Fin k) (b : Bool) : Fin 2 × ℝ :=
  if b then (1, 1 / 2) else (0, 1 / 2)

/-- The first string is the vertical strand. -/
theorem passStrands_zero (h u : ℝ) : passStrands h u 0 = bowStrand (1 / 4) 0 h := rfl

/-- The second string is the winding strand. -/
theorem passStrands_one (h u : ℝ) : passStrands h u 1 = passUnfold h u := rfl

/-- The two strings are smooth. -/
theorem passStrands_contDiff (h u : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (passStrands h u i) := by
  fin_cases i
  · exact bowStrand_contDiff _ _ _
  · exact passUnfold_contDiff_right h u

/-- The two strings depend smoothly on the family parameter and the curve parameter. -/
theorem passStrands_contDiff_family (h : ℝ) (i : Fin 2) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => passStrands h x.1 i x.2 := by
  fin_cases i
  · exact (bowStrand_contDiff _ _ _).comp contDiff_snd
  · exact passUnfold_contDiff h

/-- The two strings of non-zero height are nowhere stationary. -/
theorem deriv_passStrands_ne_zero {h : ℝ} (hh : h ≠ 0) (u : ℝ) (i : Fin 2) (t : ℝ) :
    deriv (passStrands h u i) t ≠ 0 := by
  fin_cases i
  · exact deriv_bowStrand_ne_zero _ _ t hh
  · exact deriv_passUnfold_ne_zero u t hh

/-- The initial points of the two strings lie over the points `1/4` and `3/4`. -/
theorem passStrands_apply_zero (h u : ℝ) (i : Fin 2) :
    passStrands h u i 0 = ((![1 / 4, 3 / 4] : Fin 2 → ℝ) i, 0, h) := by
  fin_cases i
  · show bowStrand (1 / 4) 0 h 0 = _
    rw [bowStrand_zero]
    simp
  · exact passUnfold_zero_right h u

/-- The final points of the two strings lie over the points `1/4` and `3/4`. -/
theorem passStrands_apply_one (h u : ℝ) (i : Fin 2) :
    passStrands h u i 1 = ((![1 / 4, 3 / 4] : Fin 2 → ℝ) i, 0, 0) := by
  fin_cases i
  · show bowStrand (1 / 4) 0 h 1 = _
    rw [bowStrand_one]
    simp
  · exact passUnfold_one_right h u

/-- Between their end points the two strings stay in the open box. -/
theorem passStrands_mem_box {h u t : ℝ} (hh : 0 < h) (i : Fin 2) (ht : t ∈ Ioo (0 : ℝ) 1) :
    passStrands h u i t ∈ openBox 1 h := by
  fin_cases i
  · exact bowStrand_mem_box hh (by norm_num) le_rfl (by norm_num) ht
  · exact passUnfold_mem_box hh ht

/-- The two parameter points at mid-height lie inside the intervals. -/
theorem passBranch_mem {k : ℕ} (j : Fin k) (b : Bool) : (passBranch j b).2 ∈ Ioo (0 : ℝ) 1 := by
  cases b <;> simp [passBranch] <;> norm_num

/-- The two parameter points at mid-height are distinct. -/
theorem passBranch_injective (j : Fin 1) (b : Bool) (j' : Fin 1) (b' : Bool)
    (h : passBranch j b = passBranch j' b') : j = j' ∧ b = b' := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  cases b <;> cases b' <;> simp [passBranch] at h ⊢

/-- Two parameter points of the two strings have the same image exactly when they are equal, or
the family parameter vanishes and they are the two points at mid-height. -/
theorem passStrands_eq_iff {h : ℝ} (hh : h ≠ 0) (u : ℝ) (q q' : Fin 2 × ℝ)
    (hq : q.2 ∈ Icc (0 : ℝ) 1) (hq' : q'.2 ∈ Icc (0 : ℝ) 1) :
    passStrands h u q.1 q.2 = passStrands h u q'.1 q'.2 ↔
      q = q' ∨ (u = 0 ∧ ∃ b, q = passBranch (0 : Fin 1) b ∧ q' = passBranch (0 : Fin 1) !b) := by
  obtain ⟨i, t⟩ := q
  obtain ⟨i', t'⟩ := q'
  simp only at hq hq'
  fin_cases i <;> fin_cases i'
  · show bowStrand (1 / 4) 0 h t = bowStrand (1 / 4) 0 h t' ↔ _
    constructor
    · intro he
      exact Or.inl (by rw [bowStrand_eq_param hh he])
    · rintro (he | ⟨-, b, h1, h2⟩)
      · rw [(Prod.mk.inj he).2]
      · cases b <;> simp [passBranch] at h1 h2
  · show bowStrand (1 / 4) 0 h t = passUnfold h u t' ↔ _
    rw [eq_comm, passUnfold_eq_vertical_iff hh u hq' t]
    constructor
    · rintro ⟨hu, rfl, rfl⟩
      exact Or.inr ⟨hu, false, by simp [passBranch], by simp [passBranch]⟩
    · rintro (he | ⟨hu, b, h1, h2⟩)
      · simp at he
      · cases b <;> simp [passBranch] at h1 h2
        exact ⟨hu, by rw [h2]; norm_num, by rw [h1]; norm_num⟩
  · show passUnfold h u t = bowStrand (1 / 4) 0 h t' ↔ _
    rw [passUnfold_eq_vertical_iff hh u hq t']
    constructor
    · rintro ⟨hu, rfl, rfl⟩
      exact Or.inr ⟨hu, true, by simp [passBranch], by simp [passBranch]⟩
    · rintro (he | ⟨hu, b, h1, h2⟩)
      · simp at he
      · cases b <;> simp [passBranch] at h1 h2
        exact ⟨hu, by rw [h1]; norm_num, by rw [h2]; norm_num⟩
  · show passUnfold h u t = passUnfold h u t' ↔ _
    constructor
    · intro he
      exact Or.inl (by rw [passUnfold_eq_param hh he])
    · rintro (he | ⟨-, b, h1, h2⟩)
      · rw [(Prod.mk.inj he).2]
      · cases b <;> simp [passBranch] at h1 h2

/-! ### The double point -/

/-- The velocity of the winding strand with family parameter `0` at mid-height. -/
theorem deriv_passUnfold_half (h : ℝ) :
    deriv (passUnfold h 0) (1 / 2) = (0, -(Real.pi / 2), -h) := by
  rw [deriv_passUnfold, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi]
  simp

/-- The velocity of the vertical strand. -/
theorem deriv_bowStrand_vertical (x h t : ℝ) : deriv (bowStrand x 0 h) t = (0, 0, -h) := by
  rw [deriv_bowStrand]
  simp

/-- The two strings cross transversally at mid-height when the family parameter vanishes. -/
theorem passStrands_transversal {h : ℝ} (hh : h ≠ 0) :
    LinearIndependent ℝ
      ![deriv (passStrands h 0 1) (1 / 2), deriv (passStrands h 0 0) (1 / 2)] := by
  rw [passStrands_one, passStrands_zero, deriv_passUnfold_half, deriv_bowStrand_vertical,
    LinearIndependent.pair_iff]
  intro a b hab
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hab
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero,
    mul_zero, add_zero] at h2 h3
  have hpi := Real.pi_pos
  have ha : a = 0 := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact h4
    · exfalso
      linarith
  subst ha
  refine ⟨rfl, ?_⟩
  rcases mul_eq_zero.mp (by linarith : b * -h = 0) with h4 | h4
  · exact h4
  · exact absurd (neg_eq_zero.mp h4) hh

/-- The determinant of the velocities of the winding and of the vertical strand at their common
point and of the velocity at which the family separates them is positive for a positive
height. -/
theorem det_passStrands (h : ℝ) (a b w : ℝ × ℝ × ℝ) (ha : a = deriv (passUnfold h 0) (1 / 2))
    (hb : b = deriv (bowStrand (1 / 4) 0 h) (1 / 2))
    (hw : w = deriv (fun s => passUnfold h s (1 / 2)) 0 -
      deriv (fun _ : ℝ => bowStrand (1 / 4) 0 h (1 / 2)) 0) :
    Matrix.det !![a.1, a.2.1, a.2.2; b.1, b.2.1, b.2.2; w.1, w.2.1, w.2.2] =
      Real.pi * h / 16 := by
  rw [det_rows, ha, hb, hw, deriv_passUnfold_half, deriv_bowStrand_vertical,
    deriv_passUnfold_param, deriv_const, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
    Real.sin_pi_div_two]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  ring

/-! ### The singular string link and its resolutions -/

/-- The singular string link on two strings over the points `1/4` and `3/4` whose one double
point joins the two strings: the vertical strand over `1/4` and the strand over `3/4` that winds
once around the axis over `1/2` and passes through the vertical strand at mid-height. The branch
on the winding strand is listed first. -/
noncomputable def passSingular (h : ℝ) (hh : 0 < h) : SingularStringLink ![1 / 4, 3 / 4] 1 where
  height := h
  strand := passStrands h 0
  branch := passBranch
  height_pos := hh
  strand_zero := passStrands_apply_zero h 0
  strand_one := passStrands_apply_one h 0
  point_mem := fun i => by
    fin_cases i <;> constructor <;> norm_num
  strand_contDiff := passStrands_contDiff h 0
  strand_deriv_ne_zero := fun i t _ => deriv_passStrands_ne_zero hh.ne' 0 i t
  strand_mem_openBox := fun i _ ht => passStrands_mem_box hh i ht
  branch_mem := passBranch_mem
  strand_eq_iff := fun q q' hq hq' => by
    rw [passStrands_eq_iff hh.ne' 0 q q' hq hq']
    constructor
    · rintro (he | ⟨-, b, h1, h2⟩)
      · exact Or.inl he
      · exact Or.inr ⟨0, b, h1, h2⟩
    · rintro (he | ⟨j, b, h1, h2⟩)
      · exact Or.inl he
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact Or.inr ⟨rfl, b, h1, h2⟩
  branch_injective := passBranch_injective
  transversal := fun j => by
    simpa [passBranch] using passStrands_transversal hh.ne'

/-- The height of the singular string link with a double point between its two strings. -/
@[simp] theorem passSingular_height (h : ℝ) (hh : 0 < h) : (passSingular h hh).height = h := rfl

/-- The strings of the singular string link with a double point between its two strings. -/
@[simp] theorem passSingular_strand (h : ℝ) (hh : 0 < h) :
    (passSingular h hh).strand = passStrands h 0 := rfl

/-- The branches of the double point between the two strings. -/
@[simp] theorem passSingular_branch (h : ℝ) (hh : 0 < h) :
    (passSingular h hh).branch = passBranch := rfl

/-- The family that pushes the winding strand in the direction of positive `x` for positive
values of the family parameter unfolds the singular string link with a double point between its
two strings. -/
theorem isUnfolding_passSingular (h : ℝ) (hh : 0 < h) :
    (passSingular h hh).IsUnfolding fun u i t => passStrands h (u 0) i t := by
  refine ⟨fun i => ?_, fun i t _ => ?_, fun u i t _ => deriv_passStrands_ne_zero hh.ne' _ i t,
    fun u i => ⟨passStrands_apply_zero h _ i, passStrands_apply_one h _ i⟩,
    fun u i t ht => passStrands_mem_box hh i ht, fun u q q' hq hq' => ?_, ?_⟩
  · exact (passStrands_contDiff_family h i).comp
      (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : (Fin 1 → ℝ) × ℝ => (x.1 0, x.2))
  · rfl
  · rw [passStrands_eq_iff hh.ne' (u 0) q q' hq hq']
    constructor
    · rintro (he | ⟨hu, b, h1, h2⟩)
      · exact Or.inl he
      · exact Or.inr ⟨0, b, hu, h1, h2⟩
    · rintro (he | ⟨j, b, hu, h1, h2⟩)
      · exact Or.inl he
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact Or.inr ⟨hu, b, h1, h2⟩
  · intro u j hu
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have e1 : (passSingular h hh).branch 0 true = (1, 1 / 2) := rfl
    have e2 : (passSingular h hh).branch 0 false = (0, 1 / 2) := rfl
    simp only [e1, e2, Function.update_self, hu, passStrands_one, passStrands_zero]
    rw [tripleProduct, det_passStrands h _ _ _ rfl rfl rfl]
    have := Real.pi_pos
    positivity

/-- The string link on two strings whose strings are the vertical strand over `1/4` and the
winding strand with family parameter `s ≠ 0`. -/
noncomputable def passResolution (h : ℝ) (hh : 0 < h) (s : ℝ) (hs : s ≠ 0) : TangleB 2 0 :=
  ofStrands 1 h one_pos hh (passStrands h s) (passStrands_contDiff h s)
    (fun i t _ => deriv_passStrands_ne_zero hh.ne' s i t)
    (fun i i' t ht t' ht' heq => by
      rcases (passStrands_eq_iff hh.ne' s (i, t) (i', t') ht ht').mp heq with he | ⟨h0, -⟩
      · exact ⟨(Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
      · exact absurd h0 hs)
    (fun i _ ht => passStrands_mem_box hh i ht)
    (fun i => by
      rw [passStrands_apply_zero]
      fin_cases i
      · exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩
      · exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)
    (fun i => by
      rw [passStrands_apply_one]
      fin_cases i
      · exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩
      · exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)

/-- The two string links that resolve the double point between the two strings: for the index
true the winding strand is pushed towards positive `x`, for the index false towards negative
`x`. -/
noncomputable def passResolutions (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) : TangleB 2 0 :=
  passResolution h hh (if ε 0 then 1 else -1) (by split_ifs <;> norm_num)

/-- The arcs of the two string links that resolve the double point between the two strings. -/
theorem passResolutions_arc (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) :
    (passResolutions h hh ε).arc = passStrands h (if ε 0 then 1 else -1) := rfl

/-- The string links that resolve the double point have the height of the singular one. -/
@[simp] theorem passResolutions_height (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) :
    (passResolutions h hh ε).height = h := rfl

/-- The two resolutions are string links over the points `1/4` and `3/4`. -/
theorem isStringLink_passResolutions (h : ℝ) (hh : 0 < h) (ε : Fin 1 → Bool) :
    (passResolutions h hh ε).IsStringLink ![1 / 4, 3 / 4] :=
  ⟨rfl, fun i => ⟨passStrands_apply_zero h _ i, passStrands_apply_one h _ i⟩⟩

/-- The two string links `TangleB.passResolutions` form a complete resolution of the singular
string link with a double point between its two strings. -/
theorem isResolution_passSingular (h : ℝ) (hh : 0 < h) :
    (passSingular h hh).IsResolution (passResolutions h hh) :=
  ⟨_, isUnfolding_passSingular h hh,
    fun ε => ⟨isStringLink_passResolutions h hh ε, rfl, fun _ _ _ => rfl⟩⟩

/-! ### A strand winding several times through a vertical strand -/

/-- The strand that descends from `(3/4, 0, h)` to `(3/4, 0, 0)` while winding `k` times around
the vertical axis over the point `(5/8, 0)`, along an ellipse through the point `(1/2, 0)`: it
passes through the vertical line over `(1/2, 0)` once in every turn. -/
noncomputable def coilStrand (k : ℕ) (h t : ℝ) : ℝ × ℝ × ℝ :=
  (5 / 8 + Real.cos (2 * Real.pi * k * t) / 8, Real.sin (2 * Real.pi * k * t) / 2, h * (1 - t))

/-- The winding strand is smooth. -/
theorem coilStrand_contDiff (k : ℕ) (h : ℝ) : ContDiff ℝ ∞ (coilStrand k h) := by
  unfold coilStrand
  fun_prop

/-- The velocity of the winding strand. -/
theorem coilStrand_hasDerivAt (k : ℕ) (h t : ℝ) :
    HasDerivAt (coilStrand k h)
      (-(Real.pi * k / 4) * Real.sin (2 * Real.pi * k * t),
        Real.pi * k * Real.cos (2 * Real.pi * k * t), -h) t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * k * t) (2 * Real.pi * k) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * k)
  have hx : HasDerivAt (fun t : ℝ => 5 / 8 + Real.cos (2 * Real.pi * k * t) / 8)
      (-(Real.pi * k / 4) * Real.sin (2 * Real.pi * k * t)) t :=
    ((h2.cos.div_const 8).const_add (5 / 8)).congr_deriv (by ring)
  have hy : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * k * t) / 2)
      (Real.pi * k * Real.cos (2 * Real.pi * k * t)) t :=
    (h2.sin.div_const 2).congr_deriv (by ring)
  have hz : HasDerivAt (fun t : ℝ => h * (1 - t)) (-h) t :=
    (((hasDerivAt_id' t).const_sub 1).const_mul h).congr_deriv (by ring)
  exact hx.prodMk (hy.prodMk hz)

/-- The velocity of the winding strand. -/
theorem deriv_coilStrand (k : ℕ) (h t : ℝ) :
    deriv (coilStrand k h) t =
      (-(Real.pi * k / 4) * Real.sin (2 * Real.pi * k * t),
        Real.pi * k * Real.cos (2 * Real.pi * k * t), -h) :=
  (coilStrand_hasDerivAt k h t).deriv

/-- The winding strand of non-zero height is nowhere stationary. -/
theorem deriv_coilStrand_ne_zero (k : ℕ) (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    deriv (coilStrand k h) t ≠ 0 := by
  rw [deriv_coilStrand]
  intro h0
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [Prod.snd_zero] at hz
  apply hh
  linarith

/-- The initial point of the winding strand. -/
theorem coilStrand_zero_right (k : ℕ) (h : ℝ) : coilStrand k h 0 = (3 / 4, 0, h) := by
  simp only [coilStrand, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero, mul_one, zero_div]
  norm_num

/-- The final point of the winding strand. -/
theorem coilStrand_one_right (k : ℕ) (h : ℝ) : coilStrand k h 1 = (3 / 4, 0, 0) := by
  have e : 2 * Real.pi * k * 1 = (2 * k : ℕ) * Real.pi := by push_cast; ring
  have e' : 2 * Real.pi * k * 1 = k * (2 * Real.pi) := by ring
  have hs : Real.sin (2 * Real.pi * k * 1) = 0 := by rw [e, Real.sin_nat_mul_pi]
  have hc : Real.cos (2 * Real.pi * k * 1) = 1 := by rw [e', Real.cos_nat_mul_two_pi]
  simp only [coilStrand, hs, hc, sub_self, mul_zero, zero_div]
  norm_num

/-- Between its end points the winding strand stays in the open box. -/
theorem coilStrand_mem_box (k : ℕ) {h t : ℝ} (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1) :
    coilStrand k h t ∈ openBox 1 h := by
  obtain ⟨ht0, ht1⟩ := ht
  have hc := Real.neg_one_le_cos (2 * Real.pi * k * t)
  have hc' := Real.cos_le_one (2 * Real.pi * k * t)
  have hs := Real.neg_one_le_sin (2 * Real.pi * k * t)
  have hs' := Real.sin_le_one (2 * Real.pi * k * t)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < 5 / 8 + Real.cos (2 * Real.pi * k * t) / 8
    linarith
  · show 5 / 8 + Real.cos (2 * Real.pi * k * t) / 8 < 1
    linarith
  · show -1 < Real.sin (2 * Real.pi * k * t) / 2
    linarith
  · show Real.sin (2 * Real.pi * k * t) / 2 < 1
    linarith
  · show 0 < h * (1 - t)
    exact mul_pos hh (by linarith)
  · show h * (1 - t) < h
    nlinarith

/-- Two points of winding strands of one non-zero height that coincide have the same
parameter. -/
theorem coilStrand_eq_param {k : ℕ} {h t t' : ℝ} (hh : h ≠ 0)
    (he : coilStrand k h t = coilStrand k h t') : t = t' := by
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
  simp only [coilStrand] at hz
  have := mul_left_cancel₀ hh hz
  linarith

/-- The winding strand with `k` turns meets the vertical strand over `1/2` exactly at the
parameters `(2 m + 1) / (2 k)` with `m < k`, at equal parameters on both strands. -/
theorem coilStrand_eq_vertical_iff {k : ℕ} {h : ℝ} (hh : h ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (t' : ℝ) :
    coilStrand k h t = bowStrand (1 / 2) 0 h t' ↔
      t' = t ∧ ∃ m : Fin k, t = (2 * (m : ℝ) + 1) / (2 * k) := by
  constructor
  · intro he
    have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
    have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) he
    simp only [coilStrand, bowStrand] at hz hx
    have htt : t' = t := by
      have := mul_left_cancel₀ hh hz
      linarith
    refine ⟨htt, ?_⟩
    have hcos : Real.cos (2 * Real.pi * k * t + Real.pi) = 1 := by
      rw [Real.cos_add_pi]
      linarith
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hcos
    have hpi := Real.pi_pos
    -- `2 k t + 1 = 2 m`
    have hm' : 2 * (k : ℝ) * t + 1 = 2 * m := by
      have : Real.pi * (2 * (k : ℝ) * t + 1) = Real.pi * (2 * m) := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hm1 : (1 : ℝ) ≤ 2 * m := by
      have : 0 ≤ 2 * (k : ℝ) * t := mul_nonneg (mul_nonneg (by norm_num) hk0) ht.1
      linarith
    have hm2 : 2 * (m : ℝ) ≤ 2 * k + 1 := by
      have : 2 * (k : ℝ) * t ≤ 2 * k := by
        have := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk0)
        linarith
      linarith
    have hm1' : (1 : ℤ) ≤ m := by
      by_contra hlt
      have : m ≤ 0 := by omega
      have : (m : ℝ) ≤ 0 := by exact_mod_cast this
      linarith
    have hm2' : m ≤ k := by
      by_contra hlt
      have : (k : ℤ) + 1 ≤ m := by omega
      have : (k : ℝ) + 1 ≤ m := by exact_mod_cast this
      linarith
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exfalso
        have : m ≤ 0 := by simpa using hm2'
        omega
      · exact hk
    refine ⟨⟨(m - 1).toNat, by omega⟩, ?_⟩
    have hcast : (((m - 1).toNat : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : (((m - 1).toNat : ℕ) : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
    rw [eq_div_iff (by positivity)]
    show t * (2 * (k : ℝ)) = 2 * (((m - 1).toNat : ℕ) : ℝ) + 1
    rw [hcast]
    linarith
  · rintro ⟨rfl, m, hm⟩
    have hk : (0 : ℝ) < k := by exact_mod_cast m.pos
    have harg : 2 * Real.pi * k * t' = Real.pi + (m : ℕ) * (2 * Real.pi) := by
      rw [hm]
      field_simp
      ring
    have hc : Real.cos (2 * Real.pi * k * t') = -1 := by
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have hs : Real.sin (2 * Real.pi * k * t') = 0 := by
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
    simp only [coilStrand, bowStrand, hc, hs]
    norm_num

/-- The vertical strand over `1/2` and the strand over `3/4` that winds `k` times through it. -/
noncomputable def coilStrands (k : ℕ) (h : ℝ) : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![bowStrand (1 / 2) 0 h, coilStrand k h]

/-- The two parameter points of the `m`-th common point of the vertical strand and the strand
winding `k` times through it: for the index true the one on the winding strand, for the index
false the one on the vertical strand. -/
noncomputable def coilBranch {k : ℕ} (m : Fin k) (b : Bool) : Fin 2 × ℝ :=
  (if b then 1 else 0, (2 * (m : ℝ) + 1) / (2 * k))

/-- The parameter points of the common points lie inside the intervals. -/
theorem coilBranch_mem {k : ℕ} (m : Fin k) (b : Bool) : (coilBranch m b).2 ∈ Ioo (0 : ℝ) 1 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast m.pos
  have hm : (m : ℝ) + 1 ≤ k := by exact_mod_cast m.isLt
  have hm0 : (0 : ℝ) ≤ (m : ℕ) := Nat.cast_nonneg _
  constructor
  · show 0 < (2 * (m : ℝ) + 1) / (2 * k)
    positivity
  · show (2 * (m : ℝ) + 1) / (2 * k) < 1
    rw [div_lt_one (by positivity)]
    linarith

/-- The parameter points of the common points are pairwise distinct. -/
theorem coilBranch_injective {k : ℕ} (m : Fin k) (b : Bool) (m' : Fin k) (b' : Bool)
    (h : coilBranch m b = coilBranch m' b') : m = m' ∧ b = b' := by
  have hk : (0 : ℝ) < k := by exact_mod_cast m.pos
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  constructor
  · have h3 : (2 * (m : ℝ) + 1) = 2 * (m' : ℝ) + 1 := by
      have := (div_left_inj' (by positivity : (2 * (k : ℝ)) ≠ 0)).1 h2
      exact this
    have h4 : ((m : ℕ) : ℝ) = ((m' : ℕ) : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h4)
  · cases b <;> cases b' <;> simp at h1 ⊢

/-- Two parameter points of the vertical strand and the strand winding `k` times through it have
the same image exactly when they are equal or are the two parameter points of one of the `k`
common points. -/
theorem coilStrands_eq_iff (k : ℕ) {h : ℝ} (hh : h ≠ 0) (q q' : Fin 2 × ℝ)
    (hq : q.2 ∈ Icc (0 : ℝ) 1) (hq' : q'.2 ∈ Icc (0 : ℝ) 1) :
    coilStrands k h q.1 q.2 = coilStrands k h q'.1 q'.2 ↔
      q = q' ∨ ∃ (m : Fin k) (b : Bool), q = coilBranch m b ∧ q' = coilBranch m !b := by
  obtain ⟨i, t⟩ := q
  obtain ⟨i', t'⟩ := q'
  simp only at hq hq'
  fin_cases i <;> fin_cases i'
  · show bowStrand (1 / 2) 0 h t = bowStrand (1 / 2) 0 h t' ↔ _
    constructor
    · intro he
      exact Or.inl (by rw [bowStrand_eq_param hh he])
    · rintro (he | ⟨m, b, h1, h2⟩)
      · rw [(Prod.mk.inj he).2]
      · cases b <;> simp [coilBranch] at h1 h2
  · show bowStrand (1 / 2) 0 h t = coilStrand k h t' ↔ _
    rw [eq_comm, coilStrand_eq_vertical_iff hh hq' t]
    constructor
    · rintro ⟨rfl, m, hm⟩
      exact Or.inr ⟨m, false, by simp [coilBranch, hm], by simp [coilBranch, hm]⟩
    · rintro (he | ⟨m, b, h1, h2⟩)
      · simp at he
      · cases b <;> simp [coilBranch] at h1 h2
        exact ⟨by rw [h1, h2], m, h2⟩
  · show coilStrand k h t = bowStrand (1 / 2) 0 h t' ↔ _
    rw [coilStrand_eq_vertical_iff hh hq t']
    constructor
    · rintro ⟨rfl, m, hm⟩
      exact Or.inr ⟨m, true, by simp [coilBranch, hm], by simp [coilBranch, hm]⟩
    · rintro (he | ⟨m, b, h1, h2⟩)
      · simp at he
      · cases b <;> simp [coilBranch] at h1 h2
        exact ⟨by rw [h1, h2], m, h1⟩
  · show coilStrand k h t = coilStrand k h t' ↔ _
    constructor
    · intro he
      exact Or.inl (by rw [coilStrand_eq_param hh he])
    · rintro (he | ⟨m, b, h1, h2⟩)
      · rw [(Prod.mk.inj he).2]
      · cases b <;> simp [coilBranch] at h1 h2

/-- The velocity of the winding strand at its common points with the vertical strand. -/
theorem deriv_coilStrand_branch {k : ℕ} (h : ℝ) (m : Fin k) :
    deriv (coilStrand k h) ((2 * (m : ℝ) + 1) / (2 * k)) = (0, -(Real.pi * k), -h) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast m.pos
  have harg : 2 * Real.pi * k * ((2 * (m : ℝ) + 1) / (2 * k)) =
      Real.pi + (m : ℕ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [deriv_coilStrand, harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    Real.cos_pi, Real.sin_pi]
  simp

/-- The winding strand passes through the vertical strand transversally. -/
theorem coilStrands_transversal {k : ℕ} {h : ℝ} (hh : h ≠ 0) (m : Fin k) :
    LinearIndependent ℝ ![deriv (coilStrands k h 1) ((2 * (m : ℝ) + 1) / (2 * k)),
      deriv (coilStrands k h 0) ((2 * (m : ℝ) + 1) / (2 * k))] := by
  have hk : (0 : ℝ) < k := by exact_mod_cast m.pos
  show LinearIndependent ℝ ![deriv (coilStrand k h) ((2 * (m : ℝ) + 1) / (2 * k)),
      deriv (bowStrand (1 / 2) 0 h) ((2 * (m : ℝ) + 1) / (2 * k))]
  rw [deriv_coilStrand_branch, deriv_bowStrand_vertical, LinearIndependent.pair_iff]
  intro a b hab
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hab
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero,
    mul_zero, add_zero] at h2 h3
  have hpi := Real.pi_pos
  have ha : a = 0 := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact h4
    · exfalso
      have : 0 < Real.pi * k := mul_pos hpi hk
      linarith
  subst ha
  refine ⟨rfl, ?_⟩
  rcases mul_eq_zero.mp (by linarith : b * -h = 0) with h4 | h4
  · exact h4
  · exact absurd (neg_eq_zero.mp h4) hh

/-- The singular string link on two strings over the points `1/2` and `3/4` with `k` double
points, each joining the two strings: the vertical strand over `1/2` and the strand over `3/4`
that winds `k` times around the axis over `5/8` and passes through the vertical strand once in
every turn. The branch on the winding strand is listed first. -/
noncomputable def coilSingular (k : ℕ) (h : ℝ) (hh : 0 < h) :
    SingularStringLink ![1 / 2, 3 / 4] k where
  height := h
  strand := coilStrands k h
  branch := coilBranch
  height_pos := hh
  strand_zero := fun i => by
    fin_cases i
    · show bowStrand (1 / 2) 0 h 0 = _
      rw [bowStrand_zero]
      simp
    · exact coilStrand_zero_right k h
  strand_one := fun i => by
    fin_cases i
    · show bowStrand (1 / 2) 0 h 1 = _
      rw [bowStrand_one]
      simp
    · exact coilStrand_one_right k h
  point_mem := fun i => by
    fin_cases i <;> constructor <;> norm_num
  strand_contDiff := fun i => by
    fin_cases i
    · exact bowStrand_contDiff _ _ _
    · exact coilStrand_contDiff k h
  strand_deriv_ne_zero := fun i t _ => by
    fin_cases i
    · exact deriv_bowStrand_ne_zero _ _ t hh.ne'
    · exact deriv_coilStrand_ne_zero k t hh.ne'
  strand_mem_openBox := fun i t ht => by
    fin_cases i
    · exact bowStrand_mem_box hh (by norm_num) le_rfl (by norm_num) ht
    · exact coilStrand_mem_box k hh ht
  branch_mem := coilBranch_mem
  strand_eq_iff := fun q q' hq hq' => coilStrands_eq_iff k hh.ne' q q' hq hq'
  branch_injective := coilBranch_injective
  transversal := fun m => by
    simpa [coilBranch] using coilStrands_transversal hh.ne' m

/-- The height of the singular string link with `k` double points between its two strings. -/
@[simp] theorem coilSingular_height (k : ℕ) (h : ℝ) (hh : 0 < h) :
    (coilSingular k h hh).height = h := rfl

/-- The branches of the double points of the singular string link with `k` double points
between its two strings: the first branch lies on the winding strand and the second one on the
vertical strand. -/
@[simp] theorem coilSingular_branch (k : ℕ) (h : ℝ) (hh : 0 < h) :
    (coilSingular k h hh).branch = coilBranch := rfl

end TangleB
