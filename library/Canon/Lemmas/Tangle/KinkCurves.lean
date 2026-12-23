/-
An explicit plane curve with one transversal self-intersection, a strand with a kink, and the
family of space curves that pushes its two branches apart: velocities, coincidences and position;
then the string links on one string obtained from the strand with a kink by pushing its two
branches apart.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Canon.Lemmas.Tangle.OfStrands

open Set
open scoped ContDiff

namespace TangleB

/-- The family of space curves unfolding the strand with a kink: for `u = 0` the plane curve
`TangleB.kinkStrand h`, a nodal cubic in the plane `y = 0` that descends from `(3/4, 0, h)` to
`(3/4, 0, 0)` and crosses itself at `(1/2, 0, h/2)` for the parameters `1/4` and `3/4`; for
`u ≠ 0` the branch through the parameter `1/4` is pushed to the side `y < 0` and the branch
through `3/4` to the side `y > 0` when `c * u > 0`, and the other way when `c * u < 0`. -/
noncomputable def kinkUnfold (h c u t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ((4 * t - 2) ^ 2 - 1) / 12,
    c * (u / (1 + u ^ 2)) * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2)),
    h / 2 - h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1)))

/-- The strand with a kink: a nodal cubic in the plane `y = 0` that descends from `(3/4, 0, h)`
to `(3/4, 0, 0)` and crosses itself once, at the point `(1/2, 0, h/2)`, for the parameters `1/4`
and `3/4`. -/
noncomputable def kinkStrand (h t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ((4 * t - 2) ^ 2 - 1) / 12, 0, h / 2 - h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1)))

/-- At `u = 0` the unfolding family is the strand with a kink. -/
theorem kinkUnfold_zero (h c t : ℝ) : kinkUnfold h c 0 t = kinkStrand h t := by
  simp [kinkUnfold, kinkStrand]

/-- The unfolding family is jointly smooth in the parameter of the family and the parameter of
the curve. -/
theorem kinkUnfold_contDiff (h c : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => kinkUnfold h c x.1 x.2 := by
  have hden : ∀ x : ℝ × ℝ, 1 + x.1 ^ 2 ≠ 0 := fun x => by positivity
  unfold kinkUnfold
  fun_prop (disch := assumption)

/-- Each curve of the unfolding family is smooth. -/
theorem kinkUnfold_contDiff_right (h c u : ℝ) : ContDiff ℝ ∞ (kinkUnfold h c u) := by
  unfold kinkUnfold
  fun_prop

/-- The strand with a kink is smooth. -/
theorem kinkStrand_contDiff (h : ℝ) : ContDiff ℝ ∞ (kinkStrand h) := by
  unfold kinkStrand
  fun_prop

/-- The velocity of a curve of the unfolding family. -/
theorem kinkUnfold_hasDerivAt (h c u t : ℝ) :
    HasDerivAt (kinkUnfold h c u)
      (2 / 3 * (4 * t - 2), c * (u / (1 + u ^ 2)) * (4 * (4 - 3 * (4 * t - 2) ^ 2)),
        -(h / 3) * (3 * (4 * t - 2) ^ 2 - 1)) t := by
  have hτ : HasDerivAt (fun t : ℝ => 4 * t - 2) 4 t := by
    simpa using ((hasDerivAt_id' t).const_mul (4 : ℝ)).sub_const 2
  have hx : HasDerivAt (fun t : ℝ => 1 / 2 + ((4 * t - 2) ^ 2 - 1) / 12)
      (2 / 3 * (4 * t - 2)) t :=
    ((((hτ.fun_pow 2).sub_const 1).div_const 12).const_add (1 / 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hy : HasDerivAt
      (fun t : ℝ => c * (u / (1 + u ^ 2)) * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2)))
      (c * (u / (1 + u ^ 2)) * (4 * (4 - 3 * (4 * t - 2) ^ 2))) t :=
    ((hτ.fun_mul ((hτ.fun_pow 2).const_sub 4)).const_mul (c * (u / (1 + u ^ 2)))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hz : HasDerivAt
      (fun t : ℝ => h / 2 - h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1)))
      (-(h / 3) * (3 * (4 * t - 2) ^ 2 - 1)) t :=
    (((hτ.fun_mul ((hτ.fun_pow 2).sub_const 1)).const_mul (h / 12)).const_sub (h / 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  exact hx.prodMk (hy.prodMk hz)

/-- The velocity of a curve of the unfolding family, as a derivative. -/
theorem deriv_kinkUnfold (h c u t : ℝ) :
    deriv (kinkUnfold h c u) t =
      (2 / 3 * (4 * t - 2), c * (u / (1 + u ^ 2)) * (4 * (4 - 3 * (4 * t - 2) ^ 2)),
        -(h / 3) * (3 * (4 * t - 2) ^ 2 - 1)) :=
  (kinkUnfold_hasDerivAt h c u t).deriv

/-- The velocity of the strand with a kink. -/
theorem deriv_kinkStrand (h t : ℝ) :
    deriv (kinkStrand h) t = (2 / 3 * (4 * t - 2), 0, -(h / 3) * (3 * (4 * t - 2) ^ 2 - 1)) := by
  have : kinkStrand h = kinkUnfold h 0 0 := by
    funext t
    simp [kinkUnfold, kinkStrand]
  rw [this, deriv_kinkUnfold]
  simp

/-- The curves of the unfolding family of positive height are nowhere stationary. -/
theorem deriv_kinkUnfold_ne_zero (c u t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    deriv (kinkUnfold h c u) t ≠ 0 := by
  rw [deriv_kinkUnfold]
  intro h0
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [Prod.fst_zero, Prod.snd_zero] at hx hz
  have hτ : 4 * t - 2 = 0 := by linarith
  rw [hτ] at hz
  apply hh
  linarith

/-- The velocity at which a point of the unfolding family moves as the family parameter leaves
`0`: it is parallel to the `y`-axis. -/
theorem kinkUnfold_hasDerivAt_param (h c t : ℝ) :
    HasDerivAt (fun s => kinkUnfold h c s t)
      (0, c * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2)), 0) 0 := by
  have hg : HasDerivAt (fun s : ℝ => s / (1 + s ^ 2)) 1 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_add 1
    exact ((hasDerivAt_id' (0 : ℝ)).fun_div h1 (by norm_num)).congr_deriv (by norm_num)
  have hy : HasDerivAt
      (fun s : ℝ => c * (s / (1 + s ^ 2)) * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2)))
      (c * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2))) 0 := by
    have := (hg.const_mul c).mul_const ((4 * t - 2) * (4 - (4 * t - 2) ^ 2))
    simpa using this
  exact (hasDerivAt_const (0 : ℝ) _).prodMk (hy.prodMk (hasDerivAt_const (0 : ℝ) _))

/-- The velocity at which a point of the unfolding family moves as the family parameter leaves
`0`, as a derivative. -/
theorem deriv_kinkUnfold_param (h c t : ℝ) :
    deriv (fun s => kinkUnfold h c s t) 0 = (0, c * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2)), 0) :=
  (kinkUnfold_hasDerivAt_param h c t).deriv

/-- The curves of the unfolding family start at the point `(3/4, 0, h)`. -/
theorem kinkUnfold_zero_right (h c u : ℝ) : kinkUnfold h c u 0 = (3 / 4, 0, h) := by
  simp only [kinkUnfold, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by ring⟩

/-- The curves of the unfolding family end at the point `(3/4, 0, 0)`. -/
theorem kinkUnfold_one_right (h c u : ℝ) : kinkUnfold h c u 1 = (3 / 4, 0, 0) := by
  simp only [kinkUnfold, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by ring⟩

/-- The bounded function through which the family parameter enters. -/
theorem abs_div_one_add_sq_le (u : ℝ) : |u / (1 + u ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2), div_le_iff₀ (by positivity)]
  rcases abs_cases u with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rw [hu] <;> nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]

/-- Between their end points the curves of the unfolding family with `|c| ≤ 1/8` stay in the open
box `(0, 1) × (-1, 1) × (0, h)`. -/
theorem kinkUnfold_mem_box {h c u t : ℝ} (hh : 0 < h) (hc : |c| ≤ 1 / 8) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (kinkUnfold h c u t).1 ∧ (kinkUnfold h c u t).1 < 1 ∧
      -1 < (kinkUnfold h c u t).2.1 ∧ (kinkUnfold h c u t).2.1 < 1 ∧
      0 < (kinkUnfold h c u t).2.2 ∧ (kinkUnfold h c u t).2.2 < h := by
  obtain ⟨ht0, ht1⟩ := ht
  have hτ1 : -2 < 4 * t - 2 := by linarith
  have hτ2 : 4 * t - 2 < 2 := by linarith
  have hy : |c * (u / (1 + u ^ 2)) * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2))| ≤ 1 / 2 := by
    have h1 := abs_div_one_add_sq_le u
    have h2 : |(4 * t - 2) * (4 - (4 * t - 2) ^ 2)| ≤ 8 := by
      have hpos : 0 ≤ 4 - (4 * t - 2) ^ 2 := by nlinarith
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg hpos (by linarith : (0 : ℝ) ≤ 4 * t - 2 + 2), sq_nonneg (4 * t - 2)]
      · nlinarith [mul_nonneg hpos (by linarith : (0 : ℝ) ≤ 2 - (4 * t - 2)), sq_nonneg (4 * t - 2)]
    calc |c * (u / (1 + u ^ 2)) * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2))|
        = |c| * |u / (1 + u ^ 2)| * |(4 * t - 2) * (4 - (4 * t - 2) ^ 2)| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 / 8 * (1 / 2) * 8 := by
          apply mul_le_mul (mul_le_mul hc h1 (abs_nonneg _) (by norm_num)) h2 (abs_nonneg _)
            (by norm_num)
      _ = 1 / 2 := by norm_num
  have hy' := abs_le.mp hy
  simp only [kinkUnfold]
  refine ⟨by nlinarith [sq_nonneg (4 * t - 2)], by nlinarith, by linarith, by linarith, ?_, ?_⟩
  · have : (4 * t - 2) * ((4 * t - 2) ^ 2 - 1) < 6 := by
      nlinarith [sq_nonneg (4 * t - 2 + 1), mul_pos (by linarith : (0 : ℝ) < 2 - (4 * t - 2))
        (by nlinarith [sq_nonneg (4 * t - 2 + 1)] : (0 : ℝ) < (4 * t - 2) ^ 2 + 2 * (4 * t - 2) + 3)]
    nlinarith
  · have : -6 < (4 * t - 2) * ((4 * t - 2) ^ 2 - 1) := by
      nlinarith [sq_nonneg (4 * t - 2 - 1), mul_pos (by linarith : (0 : ℝ) < (4 * t - 2) + 2)
        (by nlinarith [sq_nonneg (4 * t - 2 - 1)] : (0 : ℝ) < (4 * t - 2) ^ 2 - 2 * (4 * t - 2) + 3)]
    nlinarith

/-- Two parameters give the same point of a curve of the unfolding family exactly when they are
equal or, for `u = 0` only, are the two parameters `1/4` and `3/4` of the double point. -/
theorem kinkUnfold_eq_iff {h c : ℝ} (hh : h ≠ 0) (hc : c ≠ 0) (u t t' : ℝ) :
    kinkUnfold h c u t = kinkUnfold h c u t' ↔
      t = t' ∨ (u = 0 ∧ ((t = 1 / 4 ∧ t' = 3 / 4) ∨ (t = 3 / 4 ∧ t' = 1 / 4))) := by
  constructor
  · intro heq
    have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) heq
    have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
    have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
    simp only [kinkUnfold] at hx hy hz
    have hsq : (4 * t - 2) ^ 2 = (4 * t' - 2) ^ 2 := by linarith
    have hfac : (4 * t - 2 - (4 * t' - 2)) * (4 * t - 2 + (4 * t' - 2)) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      linarith
    · by_cases htt : t = t'
      · exact Or.inl htt
      right
      have hτ' : 4 * t' - 2 = -(4 * t - 2) := by linarith
      have hz' : (4 * t - 2) * ((4 * t - 2) ^ 2 - 1) = 0 := by
        have h3 : h / 12 * ((4 * t - 2) * ((4 * t - 2) ^ 2 - 1)) =
            h / 12 * ((4 * t' - 2) * ((4 * t' - 2) ^ 2 - 1)) := by linarith
        have h4 := mul_left_cancel₀ (by positivity : h / 12 ≠ 0) h3
        rw [hτ'] at h4
        nlinarith
      have hτne : 4 * t - 2 ≠ 0 := by
        intro h0
        apply htt
        linarith
      have hτsq : (4 * t - 2) ^ 2 = 1 := by
        rcases mul_eq_zero.mp hz' with h5 | h5
        · exact absurd h5 hτne
        · linarith
      have hu : u = 0 := by
        have h6 : c * (u / (1 + u ^ 2)) * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2)) = 0 := by
          rw [hτ'] at hy
          have : c * (u / (1 + u ^ 2)) * (-(4 * t - 2) * (4 - (-(4 * t - 2)) ^ 2)) =
              -(c * (u / (1 + u ^ 2)) * ((4 * t - 2) * (4 - (4 * t - 2) ^ 2))) := by ring
          rw [this] at hy
          linarith
        rw [hτsq] at h6
        have h7 : u / (1 + u ^ 2) = 0 := by
          rcases mul_eq_zero.mp h6 with h8 | h8
          · rcases mul_eq_zero.mp h8 with h9 | h9
            · exact absurd h9 hc
            · exact h9
          · exfalso
            rcases mul_eq_zero.mp h8 with h9 | h9
            · exact hτne h9
            · norm_num at h9
        rcases div_eq_zero_iff.mp h7 with h8 | h8
        · exact h8
        · exfalso
          have : (0 : ℝ) < 1 + u ^ 2 := by positivity
          linarith
      refine ⟨hu, ?_⟩
      have hcases : 4 * t - 2 = 1 ∨ 4 * t - 2 = -1 := by
        have : (4 * t - 2 - 1) * (4 * t - 2 + 1) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.mp this with h8 | h8
        · left; linarith
        · right; linarith
      rcases hcases with h8 | h8
      · right
        constructor <;> linarith
      · left
        constructor <;> linarith
  · rintro (rfl | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · simp only [kinkUnfold, Prod.mk.injEq]
      refine ⟨by norm_num, by norm_num, by ring⟩
    · simp only [kinkUnfold, Prod.mk.injEq]
      refine ⟨by norm_num, by norm_num, by ring⟩

/-- The strand with a kink is the member `u = 0` of each unfolding family. -/
theorem kinkStrand_eq_kinkUnfold (h c : ℝ) : kinkStrand h = kinkUnfold h c 0 := by
  funext t
  rw [kinkUnfold_zero]

/-- The strand with a kink starts at the point `(3/4, 0, h)`. -/
theorem kinkStrand_zero (h : ℝ) : kinkStrand h 0 = (3 / 4, 0, h) := by
  rw [kinkStrand_eq_kinkUnfold h 0, kinkUnfold_zero_right]

/-- The strand with a kink ends at the point `(3/4, 0, 0)`. -/
theorem kinkStrand_one (h : ℝ) : kinkStrand h 1 = (3 / 4, 0, 0) := by
  rw [kinkStrand_eq_kinkUnfold h 0, kinkUnfold_one_right]

/-- The strand with a kink of non-zero height is nowhere stationary. -/
theorem deriv_kinkStrand_ne_zero (t : ℝ) {h : ℝ} (hh : h ≠ 0) : deriv (kinkStrand h) t ≠ 0 := by
  rw [kinkStrand_eq_kinkUnfold h 0]
  exact deriv_kinkUnfold_ne_zero 0 0 t hh

/-- Between its end points the strand with a kink stays in the open box
`(0, 1) × (-1, 1) × (0, h)`. -/
theorem kinkStrand_mem_box {h t : ℝ} (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (kinkStrand h t).1 ∧ (kinkStrand h t).1 < 1 ∧
      -1 < (kinkStrand h t).2.1 ∧ (kinkStrand h t).2.1 < 1 ∧
      0 < (kinkStrand h t).2.2 ∧ (kinkStrand h t).2.2 < h := by
  rw [kinkStrand_eq_kinkUnfold h 0]
  exact kinkUnfold_mem_box hh (by norm_num) ht

/-- Two parameters give the same point of the strand with a kink exactly when they are equal or
are the two parameters `1/4` and `3/4` of its double point. -/
theorem kinkStrand_eq_iff {h : ℝ} (hh : h ≠ 0) (t t' : ℝ) :
    kinkStrand h t = kinkStrand h t' ↔
      t = t' ∨ (t = 1 / 4 ∧ t' = 3 / 4) ∨ (t = 3 / 4 ∧ t' = 1 / 4) := by
  rw [kinkStrand_eq_kinkUnfold h 1, kinkUnfold_eq_iff hh one_ne_zero]
  simp

/-- The velocities of the two branches of the strand with a kink at its double point. -/
theorem deriv_kinkStrand_branch (h : ℝ) :
    deriv (kinkStrand h) (1 / 4) = (-(2 / 3), 0, -(2 * h / 3)) ∧
      deriv (kinkStrand h) (3 / 4) = (2 / 3, 0, -(2 * h / 3)) := by
  rw [deriv_kinkStrand, deriv_kinkStrand]
  constructor
  · refine Prod.ext (by norm_num) (Prod.ext rfl (by norm_num; ring))
  · refine Prod.ext (by norm_num) (Prod.ext rfl (by norm_num; ring))

/-- The two branches of the strand with a kink of non-zero height cross transversally at its
double point. -/
theorem kinkStrand_transversal {h : ℝ} (hh : h ≠ 0) :
    LinearIndependent ℝ ![deriv (kinkStrand h) (1 / 4), deriv (kinkStrand h) (3 / 4)] := by
  rw [(deriv_kinkStrand_branch h).1, (deriv_kinkStrand_branch h).2, LinearIndependent.pair_iff]
  intro a b hab
  have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hab
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero] at h1 h3
  have hab' : a = b := by linarith
  subst hab'
  have : a * (2 * h / 3) = 0 := by linarith
  rcases mul_eq_zero.mp this with h4 | h4
  · exact ⟨h4, h4⟩
  · exfalso
    apply hh
    linarith

/-! ### The double point in the form of a list of branches -/

/-- The two parameter points of the double point of the strand with a kink, listed once for each
of `k` labels: `(0, 1/4)` for the first branch and `(0, 3/4)` for the second. -/
noncomputable def kinkBranch {k : ℕ} (_ : Fin k) (b : Bool) : Fin 1 × ℝ :=
  (0, if b then 1 / 4 else 3 / 4)

/-- The first branch of the double point of the strand with a kink. -/
theorem kinkBranch_true {k : ℕ} (j : Fin k) : kinkBranch j true = (0, 1 / 4) := by
  simp [kinkBranch]

/-- The second branch of the double point of the strand with a kink. -/
theorem kinkBranch_false {k : ℕ} (j : Fin k) : kinkBranch j false = (0, 3 / 4) := by
  simp [kinkBranch]

/-- The parameters of the double point of the strand with a kink lie strictly between `0` and
`1`. -/
theorem kinkBranch_mem {k : ℕ} (j : Fin k) (b : Bool) : (kinkBranch j b).2 ∈ Ioo (0 : ℝ) 1 := by
  cases b <;> simp only [kinkBranch] <;> constructor <;> norm_num

/-- With a single label the two branches of the double point are listed without repetition. -/
theorem kinkBranch_injective (j : Fin 1) (b : Bool) (j' : Fin 1) (b' : Bool)
    (h : kinkBranch j b = kinkBranch j' b') : j = j' ∧ b = b' := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  have e : (if b = true then (1 / 4 : ℝ) else 3 / 4) = if b' = true then 1 / 4 else 3 / 4 :=
    (Prod.mk.inj h).2
  cases b <;> cases b' <;> first | rfl | (exfalso; norm_num at e)

/-- Two parameter points give the same point of a curve of the unfolding family exactly when they
are equal or, for a vanishing family parameter only, are the two branches of the double point. -/
theorem kinkUnfold_eq_iff_branch {h c : ℝ} (hh : h ≠ 0) (hc : c ≠ 0) (u : Fin 1 → ℝ)
    (q q' : Fin 1 × ℝ) :
    kinkUnfold h c (u 0) q.2 = kinkUnfold h c (u 0) q'.2 ↔
      q = q' ∨ ∃ (j : Fin 1) (b : Bool), u j = 0 ∧ q = kinkBranch j b ∧ q' = kinkBranch j !b := by
  obtain ⟨i, t⟩ := q
  obtain ⟨i', t'⟩ := q'
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : i' = 0 := Subsingleton.elim _ _
  rw [kinkUnfold_eq_iff hh hc]
  constructor
  · rintro (rfl | ⟨hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨0, true, hu, by simp [kinkBranch], by simp [kinkBranch]⟩
    · exact Or.inr ⟨0, false, hu, by simp [kinkBranch], by simp [kinkBranch]⟩
  · rintro (heq | ⟨j, b, hu, e1, e2⟩)
    · exact Or.inl (Prod.mk.inj heq).2
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      have e1' := (Prod.mk.inj e1).2
      have e2' := (Prod.mk.inj e2).2
      cases b
      · exact Or.inr ⟨hu, Or.inr ⟨by simpa using e1', by simpa using e2'⟩⟩
      · exact Or.inr ⟨hu, Or.inl ⟨by simpa using e1', by simpa using e2'⟩⟩

/-- Two parameter points give the same point of the strand with a kink exactly when they are
equal or are the two branches of its double point, under any of `k ≥ 1` labels. -/
theorem kinkStrand_eq_iff_branch {h : ℝ} (hh : h ≠ 0) {k : ℕ} (hk : 0 < k) (q q' : Fin 1 × ℝ) :
    kinkStrand h q.2 = kinkStrand h q'.2 ↔
      q = q' ∨ ∃ (j : Fin k) (b : Bool), q = kinkBranch j b ∧ q' = kinkBranch j !b := by
  obtain ⟨i, t⟩ := q
  obtain ⟨i', t'⟩ := q'
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : i' = 0 := Subsingleton.elim _ _
  rw [kinkStrand_eq_iff hh]
  constructor
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, hk⟩, true, by simp [kinkBranch], by simp [kinkBranch]⟩
    · exact Or.inr ⟨⟨0, hk⟩, false, by simp [kinkBranch], by simp [kinkBranch]⟩
  · rintro (heq | ⟨j, b, e1, e2⟩)
    · exact Or.inl (Prod.mk.inj heq).2
    · have e1' := (Prod.mk.inj e1).2
      have e2' := (Prod.mk.inj e2).2
      cases b
      · exact Or.inr (Or.inr ⟨by simpa [kinkBranch] using e1', by simpa [kinkBranch] using e2'⟩)
      · exact Or.inr (Or.inl ⟨by simpa [kinkBranch] using e1', by simpa [kinkBranch] using e2'⟩)

/-- The two branches of the strand with a kink cross transversally, in the form of the list of
branches. -/
theorem kinkBranch_transversal {h : ℝ} (hh : h ≠ 0) {k : ℕ} (j : Fin k) :
    LinearIndependent ℝ ![deriv (kinkStrand h) (kinkBranch j true).2,
      deriv (kinkStrand h) (kinkBranch j false).2] := by
  simpa [kinkBranch] using kinkStrand_transversal hh

/-! ### The orientation of the unfolding -/

/-- The determinant of the matrix with rows `a`, `b`, `c`, expanded along its first row. -/
theorem det_rows (a b c : ℝ × ℝ × ℝ) :
    Matrix.det !![a.1, a.2.1, a.2.2; b.1, b.2.1, b.2.2; c.1, c.2.1, c.2.2] =
      a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
        a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1) := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- The determinant of the velocities of the two branches of the strand with a kink and of the
velocity at which the unfolding family with constant `c` separates them: it has the sign of
`c` when the height `h` is positive. -/
theorem det_kinkUnfold (h c : ℝ) (a b w : ℝ × ℝ × ℝ) (ha : a = deriv (kinkUnfold h c 0) (1 / 4))
    (hb : b = deriv (kinkUnfold h c 0) (3 / 4))
    (hw : w = deriv (fun s => kinkUnfold h c s (1 / 4)) 0 -
      deriv (fun s => kinkUnfold h c s (3 / 4)) 0) :
    Matrix.det !![a.1, a.2.1, a.2.2; b.1, b.2.1, b.2.2; w.1, w.2.1, w.2.2] = 16 * h * c / 3 := by
  rw [det_rows, ha, hb, hw, deriv_kinkUnfold, deriv_kinkUnfold, deriv_kinkUnfold_param,
    deriv_kinkUnfold_param]
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

/-! ### A strand touching a vertical line -/

/-- The strand in the plane `y = 0` that descends from `(x + a, 0, h)` to `(x + a, 0, 0)` along a
parabola touching the vertical line over the point `x` at mid-height. -/
def bowStrand (x a h t : ℝ) : ℝ × ℝ × ℝ :=
  (x + a * (2 * t - 1) ^ 2, 0, h * (1 - t))

/-- A bow strand is smooth. -/
theorem bowStrand_contDiff (x a h : ℝ) : ContDiff ℝ ∞ (bowStrand x a h) := by
  unfold bowStrand
  fun_prop

/-- The velocity of a bow strand. -/
theorem deriv_bowStrand (x a h t : ℝ) :
    deriv (bowStrand x a h) t = (4 * a * (2 * t - 1), 0, -h) := by
  have hτ : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1
  have hx : HasDerivAt (fun t : ℝ => x + a * (2 * t - 1) ^ 2) (4 * a * (2 * t - 1)) t :=
    (((hτ.fun_pow 2).const_mul a).const_add x).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hz : HasDerivAt (fun t : ℝ => h * (1 - t)) (-h) t :=
    (((hasDerivAt_id' t).const_sub 1).const_mul h).congr_deriv (by ring)
  exact (hx.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk hz)).deriv

/-- A bow strand of non-zero height is nowhere stationary. -/
theorem deriv_bowStrand_ne_zero (x a t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    deriv (bowStrand x a h) t ≠ 0 := by
  rw [deriv_bowStrand]
  intro h0
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [Prod.snd_zero] at hz
  apply hh
  linarith

/-- The initial point of a bow strand. -/
theorem bowStrand_zero (x a h : ℝ) : bowStrand x a h 0 = (x + a, 0, h) := by
  simp [bowStrand]

/-- The final point of a bow strand. -/
theorem bowStrand_one (x a h : ℝ) : bowStrand x a h 1 = (x + a, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [bowStrand]
    ring
  · simp only [bowStrand]
    ring

/-- Two points of bow strands of one non-zero height that coincide have the same parameter. -/
theorem bowStrand_eq_param {x a x' a' h t t' : ℝ} (hh : h ≠ 0)
    (heq : bowStrand x a h t = bowStrand x' a' h t') : t = t' := by
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
  simp only [bowStrand] at hz
  have := mul_left_cancel₀ hh hz
  linarith

/-- Between its end points a bow strand with `0 < x` and `0 ≤ a`, `x + a < 1` stays in the open
box `(0, 1) × (-1, 1) × (0, h)`. -/
theorem bowStrand_mem_box {x a h t : ℝ} (hh : 0 < h) (hx : 0 < x) (ha : 0 ≤ a) (hxa : x + a < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (bowStrand x a h t).1 ∧ (bowStrand x a h t).1 < 1 ∧
      -1 < (bowStrand x a h t).2.1 ∧ (bowStrand x a h t).2.1 < 1 ∧
      0 < (bowStrand x a h t).2.2 ∧ (bowStrand x a h t).2.2 < h := by
  obtain ⟨ht0, ht1⟩ := ht
  have hsq : (2 * t - 1) ^ 2 ≤ 1 := by nlinarith
  simp only [bowStrand]
  refine ⟨by nlinarith [sq_nonneg (2 * t - 1)], by nlinarith, by norm_num, by norm_num,
    by nlinarith, by nlinarith⟩

/-- A bow strand with `a ≠ 0` meets the vertical line over the point `x`, run at the same speed,
exactly at mid-height. -/
theorem bowStrand_eq_vertical_iff {x a h : ℝ} (hh : h ≠ 0) (ha : a ≠ 0) (t t' : ℝ) :
    bowStrand x a h t = bowStrand x 0 h t' ↔ t = 1 / 2 ∧ t' = 1 / 2 := by
  constructor
  · intro heq
    have htt : t = t' := bowStrand_eq_param hh heq
    have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) heq
    simp only [bowStrand] at hx
    have hsq : (2 * t - 1) ^ 2 = 0 := by
      have : a * (2 * t - 1) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left ha
    have ht : t = 1 / 2 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.mp hsq
      linarith
    exact ⟨ht, htt ▸ ht⟩
  · rintro ⟨rfl, rfl⟩
    simp [bowStrand]

/-! ### The string links with a kink -/

/-- The tangle with one arc, in the box of unit width and height `h`, obtained from the strand
with a kink by pushing its two branches apart: its arc is the member `u = s`, with `s ≠ 0`, of
the unfolding family `TangleB.kinkUnfold h c`. The arc runs from `(3/4, 0, h)` to `(3/4, 0, 0)`
and the two branches cross, seen along the `y`-axis, over the point `(1/2, h/2)`. -/
noncomputable def kinkResolution (h : ℝ) (hh : 0 < h) (c : ℝ) (hc0 : c ≠ 0) (hc : |c| ≤ 1 / 8)
    (s : ℝ) (hs : s ≠ 0) : TangleB 1 0 :=
  ofStrands 1 h one_pos hh (fun _ => kinkUnfold h c s)
    (fun _ => kinkUnfold_contDiff_right h c s)
    (fun _ t _ => deriv_kinkUnfold_ne_zero c s t hh.ne')
    (fun i i' t _ t' _ heq => ⟨Subsingleton.elim _ _, by
      rcases (kinkUnfold_eq_iff hh.ne' hc0 s t t').mp heq with h' | ⟨h', -⟩
      · exact h'
      · exact absurd h' hs⟩)
    (fun _ t ht => kinkUnfold_mem_box hh hc ht)
    (fun _ => by
      rw [kinkUnfold_zero_right]
      exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)
    (fun _ => by
      rw [kinkUnfold_one_right]
      exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)

/-- The box of `TangleB.kinkResolution` has unit width. -/
@[simp] theorem kinkResolution_width (h : ℝ) (hh : 0 < h) (c : ℝ) (hc0 : c ≠ 0) (hc : |c| ≤ 1 / 8)
    (s : ℝ) (hs : s ≠ 0) : (kinkResolution h hh c hc0 hc s hs).width = 1 := rfl

/-- The box of `TangleB.kinkResolution` has the given height. -/
@[simp] theorem kinkResolution_height (h : ℝ) (hh : 0 < h) (c : ℝ) (hc0 : c ≠ 0)
    (hc : |c| ≤ 1 / 8) (s : ℝ) (hs : s ≠ 0) : (kinkResolution h hh c hc0 hc s hs).height = h := rfl

end TangleB
