import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Canon.Other.Proofs.Lemmas.Knot.PlaneDiagram
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Diagrams made of polar graphs

Curves `t ↦ R i t • (cos 2πt, sin 2πt)` with positive periodic `R i` form a diagram when their
graphs cross transversally two at a time; we let the lower index pass over. Such a diagram meets
a round disc about the origin in the arcs on which `R i` is at most the radius.
-/

noncomputable section

open Real

namespace Canon

/-- The hypotheses under which periodic radii give a diagram of polar graphs. -/
structure PolarGraphs {n : ℕ} (R : Fin n → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (R i)
  periodic : ∀ i, Function.Periodic (R i) 1
  pos : ∀ i t, 0 < R i t
  no_triple : ∀ i j k t, R i t = R j t → R i t = R k t → i = j ∨ i = k ∨ j = k
  transverse : ∀ i j t, i ≠ j → R i t = R j t → deriv (R i) t ≠ deriv (R j) t

/-- The point with polar radius `a` and angle `2πt`. -/
def polarPoint (a t : ℝ) : ℝ × ℝ := (a * Real.cos (2 * π * t), a * Real.sin (2 * π * t))

namespace PolarGraphs

variable {n : ℕ} {R : Fin n → ℝ → ℝ} (hR : PolarGraphs R)

lemma polarPoint_eq_iff {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    polarPoint a s = polarPoint b t ↔ a = b ∧ ∃ k : ℤ, t = s + k := by
  constructor
  · intro h
    simp only [polarPoint, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hab : a = b := by
      have : a ^ 2 = b ^ 2 := by
        linear_combination (a * Real.cos (2 * π * s) + b * Real.cos (2 * π * t)) * h1 +
          (a * Real.sin (2 * π * s) + b * Real.sin (2 * π * t)) * h2 -
          a ^ 2 * Real.sin_sq_add_cos_sq (2 * π * s) + b ^ 2 * Real.sin_sq_add_cos_sq (2 * π * t)
      exact (pow_left_inj₀ ha.le hb.le two_ne_zero).1 this
    subst hab
    refine ⟨rfl, ?_⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ ha.ne' h1) (mul_left_cancel₀ ha.ne' h2) :
        ((2 * π * s : ℝ) : Real.Angle) = ((2 * π * t : ℝ) : Real.Angle))
    refine ⟨-k, ?_⟩
    push_cast
    apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
    linear_combination -hk
  · rintro ⟨rfl, k, rfl⟩
    simp only [polarPoint, show 2 * π * (s + k) = 2 * π * s + k * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma radius_add_int (hR : PolarGraphs R) (i : Fin n) (t : ℝ) (k : ℤ) :
    R i (t + k) = R i t := by
  simpa using (hR.periodic i).int_mul k t

lemma meet (hR : PolarGraphs R) {p q : Fin n × ℝ}
    (h : polarPoint (R p.1 p.2) p.2 = polarPoint (R q.1 q.2) q.2) :
    R p.1 p.2 = R q.1 p.2 ∧ ∃ k : ℤ, q.2 = p.2 + k := by
  obtain ⟨h₁, k, hk⟩ := (polarPoint_eq_iff (hR.pos _ _) (hR.pos _ _)).1 h
  exact ⟨by rw [h₁, hk, hR.radius_add_int], k, hk⟩

lemma hasDerivAt_polar (hR : PolarGraphs R) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun u => polarPoint (R i u) u)
      (deriv (R i) t * Real.cos (2 * π * t) - R i t * (2 * π * Real.sin (2 * π * t)),
        deriv (R i) t * Real.sin (2 * π * t) + R i t * (2 * π * Real.cos (2 * π * t))) t := by
  have hr := ((hR.smooth i).differentiable (by simp) t).hasDerivAt
  have hu : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ((hr.mul hu.cos).congr_deriv (by ring)).prodMk ((hr.mul hu.sin).congr_deriv (by ring))

lemma cross_deriv (hR : PolarGraphs R) {i j : Fin n} {t : ℝ} (h : R i t = R j t) (k : ℤ) :
    Link.planeCross (deriv (fun u => polarPoint (R i u) u) t)
        (deriv (fun u => polarPoint (R j u) u) (t + k)) =
      2 * π * R i t * (deriv (R i) t - deriv (R j) t) := by
  have hper : deriv (R j) (t + k) = deriv (R j) t := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext fun u => hR.radius_add_int j u k)
  rw [(hR.hasDerivAt_polar i t).deriv, (hR.hasDerivAt_polar j _).deriv, hR.radius_add_int, ← h,
    hper, show 2 * π * (t + k) = 2 * π * t + k * (2 * π) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Link.planeCross]
  linear_combination (2 * π * R i t * (deriv (R i) t - deriv (R j) t)) *
    Real.sin_sq_add_cos_sq (2 * π * t)

/-- The diagram of polar graphs in which the lower index passes over. -/
def diagram : PlaneDiagram where
  numComponents := n
  curve i t := polarPoint (R i t) t
  IsOver i t := ∃ j, i < j ∧ R i t = R j t
  smooth i := by
    have := hR.smooth i
    unfold polarPoint
    fun_prop
  periodic i t := by
    have h := hR.periodic i t
    simp only [h]
    simp only [polarPoint, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  deriv_ne_zero i t h0 := by
    rw [(hR.hasDerivAt_polar i t).deriv, Prod.mk_eq_zero] at h0
    obtain ⟨e1, e2⟩ := h0
    have h2 : 2 * π * R i t = 0 := by
      linear_combination (-Real.sin (2 * π * t)) * e1 + Real.cos (2 * π * t) * e2 -
        (2 * π * R i t) * Real.sin_sq_add_cos_sq (2 * π * t)
    exact (mul_pos two_pi_pos (hR.pos i t)).ne' h2
  no_triple p q r h₁ h₂ := by
    obtain ⟨a, k, hk⟩ := hR.meet h₁
    obtain ⟨b, l, hl⟩ := hR.meet h₂
    rcases hR.no_triple _ _ _ _ a b with h | h | h
    · exact Or.inl ⟨h, k, hk⟩
    · exact Or.inr (Or.inl ⟨h, l, hl⟩)
    · exact Or.inr (Or.inr ⟨h, l - k, by push_cast; linarith⟩)
  transverse p q h hne := by
    obtain ⟨a, k, hk⟩ := hR.meet h
    have hij : p.1 ≠ q.1 := fun hij => hne ⟨hij, k, hk⟩
    rw [hk, hR.cross_deriv a]
    exact mul_ne_zero (mul_pos two_pi_pos (hR.pos _ _)).ne'
      (sub_ne_zero.2 (hR.transverse _ _ _ hij a))
  over_iff p q h hne := by
    obtain ⟨a, k, hk⟩ := hR.meet h
    have hij : p.1 ≠ q.1 := fun hij => hne ⟨hij, k, hk⟩
    constructor
    · rintro ⟨j, hj, hRj⟩ ⟨m, hm, hRm⟩
      have hj' : j = q.1 := by
        rcases hR.no_triple _ _ _ _ hRj a with h | h | h
        · exact absurd h hj.ne
        · exact absurd h hij
        · exact h
      have hm' : m = p.1 := by
        rw [hk, hR.radius_add_int, hR.radius_add_int, ← a] at hRm
        rcases hR.no_triple _ _ _ _ hRm a with h | h | h
        · exact h.symm
        · exact absurd h hij
        · exact absurd h hm.ne'
      subst hj' hm'
      exact lt_asymm hj hm
    · intro hq
      rcases hij.lt_or_gt with hlt | hgt
      · exact ⟨q.1, hlt, a⟩
      · exact absurd ⟨p.1, hgt, by rw [hk, hR.radius_add_int, hR.radius_add_int]; exact a.symm⟩ hq
  over_double p hp := by
    obtain ⟨j, hj, hRj⟩ := hp
    exact ⟨(j, p.2), congrArg (polarPoint · p.2) hRj, fun h => hj.ne h.1⟩

lemma sign_diagram {i j : Fin n} {t : ℝ} (h : R i t = R j t) :
    (diagram hR).IsPositiveCrossing (i, t) (j, t) ↔ deriv (R j) t < deriv (R i) t := by
  have := hR.cross_deriv h 0
  simp only [Int.cast_zero, add_zero] at this
  show 0 < Link.planeCross _ _ ↔ _
  rw [show (diagram hR).curve i = fun u => polarPoint (R i u) u from rfl,
    show (diagram hR).curve j = fun u => polarPoint (R j u) u from rfl, this,
    mul_pos_iff_of_pos_left (mul_pos two_pi_pos (hR.pos i t)), sub_pos]

lemma polarPoint_mem_roundDisc {a ρ t : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    polarPoint a t ∈ roundDisc (0, 0) ρ ↔ a ≤ ρ := by
  simp only [roundDisc, polarPoint, sub_zero, Set.mem_ofPred_eq]
  rw [show (a * Real.cos (2 * π * t)) ^ 2 + (a * Real.sin (2 * π * t)) ^ 2 = a ^ 2 by
    linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (2 * π * t)]
  exact pow_le_pow_iff_left₀ ha.le hρ.le two_ne_zero

lemma polarPoint_mem_openRoundDisc {a ρ t : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    polarPoint a t ∈ openRoundDisc (0, 0) ρ ↔ a < ρ := by
  simp only [openRoundDisc, polarPoint, sub_zero, Set.mem_ofPred_eq]
  rw [show (a * Real.cos (2 * π * t)) ^ 2 + (a * Real.sin (2 * π * t)) ^ 2 = a ^ 2 by
    linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (2 * π * t)]
  exact pow_lt_pow_iff_left₀ ha.le hρ.le two_ne_zero

/-- The graphs meet the disc of radius `ρ` in one arc each. -/
lemma meetsDiscIn (ρ : ℝ) (hρ : 0 < ρ) (lo hi : Fin n → ℝ) (hlh : ∀ i, lo i < hi i)
    (hh : ∀ i, hi i < lo i + 1)
    (hmem : ∀ i t, R i t ≤ ρ ↔ ∃ k : ℤ, t + k ∈ Set.Icc (lo i) (hi i))
    (hin : ∀ i, ∀ t ∈ Set.Ioo (lo i) (hi i), R i t < ρ)
    (hend : ∀ i, ∀ t ∈ ({lo i, hi i} : Set ℝ), R i t = ρ ∧ ∀ j, j ≠ i → R j t ≠ ρ) :
    (diagram hR).MeetsDiscIn (0, 0) ρ fun i => ⟨i, lo i, hi i, hlh i, hh i⟩ := by
  refine ⟨hρ, fun p => ?_, fun a b p ha hb => ha.1.symm.trans hb.1, fun a => ⟨fun t ht => ?_,
    fun t ht => ⟨?_, fun q hq => ?_⟩⟩⟩
  · show polarPoint (R p.1 p.2) p.2 ∈ _ ↔ _
    exact ((polarPoint_mem_roundDisc (hR.pos _ _) hρ).trans (hmem p.1 p.2)).trans
      ⟨fun h => ⟨p.1, rfl, h⟩, fun ⟨a, ha, h⟩ => by
        dsimp only at ha
        rw [ha]; exact h⟩
  · show polarPoint (R a t) t ∈ _
    exact (polarPoint_mem_openRoundDisc (hR.pos _ _) hρ).2 (hin a t ht)
  · show ¬ polarPoint (R a t) t ∈ _
    exact fun h =>
      ((polarPoint_mem_openRoundDisc (hR.pos _ _) hρ).1 h).ne (hend a t ht).1
  · obtain ⟨h, k, hk⟩ := hR.meet (p := (a, t)) (q := q) hq
    refine ⟨?_, k, hk⟩
    by_contra hne
    exact (hend a t ht).2 q.1 (Ne.symm hne) (h.symm.trans (hend a t ht).1)

/-- Changing the radii inside the open arcs, and keeping them below `ρ` there, keeps the arcs in
which the graphs meet the disc. -/
lemma meetsDiscIn_of_agree {R' : Fin n → ℝ → ℝ} (hR' : PolarGraphs R') {ρ : ℝ} (hρ : 0 < ρ)
    {lo hi : Fin n → ℝ} (hlh : ∀ i, lo i < hi i) (hh : ∀ i, hi i < lo i + 1)
    (hM : (diagram hR).MeetsDiscIn (0, 0) ρ fun i => ⟨i, lo i, hi i, hlh i, hh i⟩)
    (hagree : ∀ i (t : ℝ), (∀ k : ℤ, t + k ∉ Set.Ioo (lo i) (hi i)) → R' i t = R i t)
    (hin : ∀ i, ∀ t ∈ Set.Ioo (lo i) (hi i), R' i t < ρ) :
    (diagram hR').MeetsDiscIn (0, 0) ρ fun i => ⟨i, lo i, hi i, hlh i, hh i⟩ := by
  obtain ⟨-, hmem, -, hends⟩ := hM
  have hmem' : ∀ i t, R i t ≤ ρ ↔ ∃ k : ℤ, t + k ∈ Set.Icc (lo i) (hi i) := fun i t => by
    refine ((polarPoint_mem_roundDisc (hR.pos i t) hρ).symm.trans (hmem (i, t))).trans
      ⟨?_, fun h => ⟨i, rfl, h⟩⟩
    rintro ⟨a, rfl, h⟩
    exact h
  have hinside : ∀ i (t : ℝ) (k : ℤ), t + k ∈ Set.Ioo (lo i) (hi i) → R' i t < ρ ∧ R i t < ρ :=
    fun i t k hk => ⟨by rw [← hR'.radius_add_int i t k]; exact hin i _ hk, by
      rw [← hR.radius_add_int i t k]
      exact (polarPoint_mem_openRoundDisc (hR.pos _ _) hρ).1 ((hends i).1 _ hk)⟩
  have hown : ∀ i, ∀ t ∈ ({lo i, hi i} : Set ℝ), ∀ k : ℤ, t + k ∉ Set.Ioo (lo i) (hi i) := by
    intro i t ht k hk
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      rcases ht with rfl | rfl <;> linarith [hk.1, hlh i, hh i]
    · rcases ht with rfl | rfl <;> simp at hk
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hpos
      rcases ht with rfl | rfl <;> linarith [hk.2, hlh i, hh i]
  have hbound : ∀ i, ∀ t ∈ ({lo i, hi i} : Set ℝ), R i t = ρ := fun i t ht => by
    refine le_antisymm ((hmem' i t).2 ⟨0, ?_⟩) (not_lt.1 fun h =>
      ((hends i).2 t ht).1 ((polarPoint_mem_openRoundDisc (hR.pos _ _) hρ).2 h))
    rcases ht with rfl | rfl
    · simpa using (hlh i).le
    · simpa using (hlh i).le
  refine meetsDiscIn hR' ρ hρ lo hi hlh hh (fun i t => ?_) hin fun i t ht => ⟨?_, fun j hj hjt => ?_⟩
  · by_cases hx : ∃ k : ℤ, t + k ∈ Set.Ioo (lo i) (hi i)
    · obtain ⟨k, hk⟩ := hx
      exact iff_of_true (hinside i t k hk).1.le ⟨k, Set.Ioo_subset_Icc_self hk⟩
    · push Not at hx
      rw [hagree i t hx]
      exact hmem' i t
  · rw [hagree i t (hown i t ht)]
    exact hbound i t ht
  · by_cases hx : ∃ k : ℤ, t + k ∈ Set.Ioo (lo j) (hi j)
    · obtain ⟨k, hk⟩ := hx
      exact (hinside j t k hk).1.ne hjt
    · push Not at hx
      rw [hagree j t hx] at hjt
      exact hj (((hends i).2 t ht).2 (j, t)
        (congrArg (polarPoint · t) ((hbound i t ht).trans hjt.symm))).1.symm

end PolarGraphs

/-- A smooth bump: `exp (1 - 1/x)` for positive `x` and `0` otherwise. -/
def glue (x : ℝ) : ℝ := Real.exp 1 * expNegInvGlue x

lemma glue_of_nonpos {x : ℝ} (hx : x ≤ 0) : glue x = 0 := by
  simp [glue, expNegInvGlue.zero_of_nonpos hx]

lemma glue_of_pos {x : ℝ} (hx : 0 < x) : glue x = Real.exp (1 - x⁻¹) := by
  rw [glue, expNegInvGlue, if_neg hx.not_ge, ← Real.exp_add]
  ring_nf

lemma glue_nonneg (x : ℝ) : 0 ≤ glue x := mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg x)

lemma monotone_glue : Monotone glue := expNegInvGlue.monotone.const_mul (Real.exp_pos 1).le

lemma glue_one : glue 1 = 1 := by simp [glue_of_pos]

lemma glue_le_self {x : ℝ} (hx : 0 < x) : glue x ≤ x := by
  rw [glue_of_pos hx, ← Real.le_log_iff_exp_le hx]
  have := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at this
  linarith

lemma glue_le_one {x : ℝ} (hx : x ≤ 1) : glue x ≤ 1 := glue_one ▸ monotone_glue hx

lemma one_sub_le_glue {x : ℝ} (hx : 0 < x) : 2 - x⁻¹ ≤ glue x := by
  rw [glue_of_pos hx]
  linarith [Real.add_one_le_exp (1 - x⁻¹)]

lemma contDiff_glue {m : ℕ∞} : ContDiff ℝ m glue := contDiff_const.mul expNegInvGlue.contDiff

lemma hasDerivAt_glue {x : ℝ} (hx : 0 < x) : HasDerivAt glue (glue x / x ^ 2) x := by
  have h := ((hasDerivAt_inv hx.ne').const_sub 1).exp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [glue_of_pos hx]; ring
  · filter_upwards [lt_mem_nhds hx] with y hy using glue_of_pos hy

lemma deriv_glue_nonneg (x : ℝ) : 0 ≤ deriv glue x := monotone_glue.deriv_nonneg

lemma glue_eq_iff {x a : ℝ} (ha : 0 < a) (hx : 0 < x) :
    glue x = a ↔ x = (1 - Real.log a)⁻¹ := by
  rw [glue_of_pos hx]
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp [Real.exp_log ha]

end Canon
