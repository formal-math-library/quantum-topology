/-
The height over a fold in polar coordinates.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.ImplicitSmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polar heights

Over a wall a fold is given by a function `g` of the point `u` of the wall and of the distance `r`
from it, with `g (u, 0) = 0`.  In the mapping cylinder, with coordinate `t`, the height over the
wall is `r √((g (u, r) / r)² + t²)`.  It is a smooth function, by Hadamard's lemma, and on each side
it grows with `r`, so that it has a smooth inverse.

## Main definitions

* `Topology.Fold.polarHeight`: the height.
* `Topology.Fold.polarRegion`: the domain of the inverse.

## Main results

* `Topology.Fold.contDiffAt_polarHeight`: the height is smooth.
* `Topology.Fold.exists_inverse_polarHeight`: the inverse.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Topology.Fold

variable {E : Type} {g : E × ℝ → ℝ} {δ : ℝ}

/-- For a function `g` with `g (u, 0) = 0`: the height `r √((g (u, r) / r)² + t²)`, whose square is
`g (u, r)² + r² t²` and which has the sign of `r`. -/
def polarHeight (g : E × ℝ → ℝ) (x : (E × ℝ) × ℝ) : ℝ :=
  x.1.2 * √(dslope (fun r => g (x.1.1, r)) 0 x.1.2 ^ 2 + x.2 ^ 2)

/-- The product of the slope with the variable. -/
theorem mul_dslope {z : E × ℝ} (h : g (z.1, 0) = 0) :
    z.2 * dslope (fun r => g (z.1, r)) 0 z.2 = g z := by
  have := sub_smul_dslope (fun r => g (z.1, r)) 0 z.2
  rwa [sub_zero, h, sub_zero] at this

/-- The square of the height. -/
theorem polarHeight_sq {x : (E × ℝ) × ℝ} (h : g (x.1.1, 0) = 0) :
    polarHeight g x ^ 2 = g x.1 ^ 2 + x.1.2 ^ 2 * x.2 ^ 2 := by
  rw [polarHeight, mul_pow, Real.sq_sqrt (by positivity), mul_add, ← mul_pow, mul_dslope h]

/-- The height has the sign of `r`. -/
theorem sign_polarHeight {x : (E × ℝ) × ℝ} (hx : x.2 = 0 → polarHeight g x ≠ 0) :
    SignType.sign (polarHeight g x) = SignType.sign x.1.2 := by
  have h : 0 < √(dslope (fun r => g (x.1.1, r)) 0 x.1.2 ^ 2 + x.2 ^ 2) := by
    rcases eq_or_ne x.2 0 with h0 | h0
    · exact (Real.sqrt_nonneg _).lt_of_ne' (right_ne_zero_of_mul (hx h0))
    · positivity
  rw [polarHeight, sign_mul, sign_pos h, mul_one]

/-- Numbers of one sign are equal if their squares are. -/
private theorem eq_of_sign_eq_of_sq_eq {a b : ℝ} (h : SignType.sign a = SignType.sign b)
    (h' : a ^ 2 = b ^ 2) : a = b := by
  rw [← sign_mul_abs a, ← sign_mul_abs b, h, (sq_eq_sq_iff_abs_eq_abs a b).1 h']

/-- The number of a sign. -/
private theorem abs_coe {σ : SignType} (hσ : σ ≠ 0) : |(σ : ℝ)| = 1 := by
  cases σ <;> simp at hσ ⊢

/-- The sign of a multiple of the number of a sign. -/
private theorem sign_coe_mul {σ : SignType} {a : ℝ} (ha : 0 < a) : SignType.sign (σ * a : ℝ) = σ := by
  cases σ <;> simp [ha]

variable [NormedAddCommGroup E]

/-- The domain of the functions is a ball. -/
theorem setOf_norm_lt_eq_ball (δ : ℝ) : {z : E × ℝ | ‖z.1‖ < δ ∧ |z.2| < δ} = ball 0 δ := by
  ext z
  simp [Prod.norm_def]

variable [NormedSpace ℝ E]

/-- The derivative in the second variable. -/
private theorem hasDerivAt_right (hg : ContDiffOn ℝ ∞ g (ball 0 δ)) {u : E} {r : ℝ}
    (hz : (u, r) ∈ ball (0 : E × ℝ) δ) :
    HasDerivAt (fun r => g (u, r)) (fderiv ℝ g (u, r) (0, 1)) r := by
  have h1 := ((hg.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact h1.comp_hasDerivAt r ((hasDerivAt_const r u).prodMk (hasDerivAt_id r))

/-- **Hadamard's lemma** with a parameter. -/
theorem contDiffOn_dslope (hg : ContDiffOn ℝ ∞ g (ball 0 δ)) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => dslope (fun r => g (z.1, r)) 0 z.2) (ball 0 δ) := by
  have hs (z : E × ℝ) (hz : z ∈ ball (0 : E × ℝ) δ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (z.1, s * z.2) ∈ ball (0 : E × ℝ) δ := by
    rw [← setOf_norm_lt_eq_ball] at hz ⊢
    refine ⟨hz.1, (abs_mul s z.2).trans_lt (lt_of_le_of_lt ?_ hz.2)⟩
    rw [abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2
  have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z (0, 1)) (ball 0 δ) :=
    (hg.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const
  refine (contDiffOn_intervalIntegral_of_convex (convex_ball 0 δ) isOpen_ball.uniqueDiffOn
    (ψ := fun z s => fderiv ℝ g (z.1, s * z.2) (0, 1)) ?_).congr fun z hz => ?_
  · exact h1.comp (f := fun q : (E × ℝ) × ℝ => (q.1.1, q.2 * q.1.2)) (by fun_prop)
      fun q hq => hs q.1 hq.1 q.2 hq.2
  · rcases eq_or_ne z.2 0 with h0 | h0
    · rw [h0, dslope_same]
      have h2 := hasDerivAt_right hg (u := z.1) (r := 0) (by simpa using hs z hz 0 (by simp))
      simpa using h2.deriv
    · have h2 (s) (hs' : s ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun s => g (z.1, s * z.2))
          (fderiv ℝ g (z.1, s * z.2) (0, 1) * z.2) s := by
        have h3 : HasDerivAt (fun s => s * z.2) z.2 s := by
          simpa using (hasDerivAt_id s).mul_const z.2
        exact (hasDerivAt_right hg (hs z hz s (by simpa using hs'))).comp s h3
      rw [dslope_of_ne _ h0, slope_def_field, sub_zero, eq_comm, eq_div_iff h0,
        ← intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt h2]
      · simp
      · exact ((h1.continuousOn.comp (f := fun s : ℝ => (z.1, s * z.2)) (by fun_prop) fun s hs' =>
          hs z hz s (by simpa using hs')).mul continuousOn_const).intervalIntegrable

/-- The domain of the inverse of the height: `P` is a set of signs (the sides) and `Q` the set of
the sides on which `g` is not zero. -/
def polarRegion (E : Type) [NormedAddCommGroup E] (P Q : Set SignType) (η δ : ℝ) :
    Set (E × ℝ × ℝ) :=
  {x | ‖x.1‖ < η ∧ 0 ≤ x.2.2 ∧ x.2.2 < η ∧ SignType.sign x.2.1 ∈ P ∧
    (SignType.sign x.2.1 ∈ Q → |x.2.1| < η) ∧ (SignType.sign x.2.1 ∉ Q → |x.2.1| < δ * x.2.2)}

omit [NormedSpace ℝ E] in
/-- Over `t = 0` there are only the sides on which `g` is not zero. -/
theorem sign_mem_of_mem_polarRegion {P Q : Set SignType} {η : ℝ} {x : E × ℝ × ℝ}
    (hx : x ∈ polarRegion E P Q η δ) (h0 : x.2.2 = 0) : SignType.sign x.2.1 ∈ Q :=
  by_contra fun hQ => absurd (hx.2.2.2.2.2 hQ) (by simp [h0])

variable (hg : ContDiffOn ℝ ∞ g {z | ‖z.1‖ < δ ∧ |z.2| < δ}) (h : ∀ u, ‖u‖ < δ → g (u, 0) = 0)

omit h in
include hg in
/-- The quotient of the height by `r` is smooth where it is not zero. -/
theorem contDiffAt_sqrt {x : (E × ℝ) × ℝ} (hx : ‖x.1.1‖ < δ) (hx' : |x.1.2| < δ)
    (h0 : x.2 = 0 → dslope (fun r => g (x.1.1, r)) 0 x.1.2 ≠ 0) : ContDiffAt ℝ ∞
      (fun x : (E × ℝ) × ℝ => √(dslope (fun r => g (x.1.1, r)) 0 x.1.2 ^ 2 + x.2 ^ 2)) x := by
  rw [setOf_norm_lt_eq_ball] at hg
  have h1 := (contDiffOn_dslope hg).contDiffAt
    (isOpen_ball.mem_nhds (setOf_norm_lt_eq_ball (E := E) δ ▸ ⟨hx, hx'⟩ : x.1 ∈ ball 0 δ))
  refine (((h1.comp x contDiffAt_fst).pow 2).add (contDiffAt_snd.pow 2)).sqrt fun h2 => ?_
  obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h2
  exact h0 (pow_eq_zero_iff two_ne_zero |>.1 h4) (pow_eq_zero_iff two_ne_zero |>.1 h3)

include hg h

/-- **The height is smooth** for `t ≠ 0`, and where `g` is not zero. -/
theorem contDiffAt_polarHeight {x : (E × ℝ) × ℝ} (hx : ‖x.1.1‖ < δ) (hx' : |x.1.2| < δ)
    (h0 : x.2 = 0 → g x.1 ≠ 0) : ContDiffAt ℝ ∞ (polarHeight g) x :=
  contDiffAt_fst.snd.mul (contDiffAt_sqrt hg hx hx' fun h1 h2 => h0 h1 (by
    rw [← mul_dslope (h _ hx), h2, mul_zero]))

variable {P Q : Set SignType}
  (h0 : ∀ z : E × ℝ, ‖z.1‖ < δ → |z.2| < δ → SignType.sign z.2 ∈ P \ Q → g z = 0)
  (h1 : ∀ z : E × ℝ, ‖z.1‖ < δ → |z.2| < δ → SignType.sign z.2 ∈ Q →
    0 < z.2 * g z * fderiv ℝ g z (0, 1))

omit hg h in
include h1 in
/-- There is no side at zero. -/
theorem zero_notMem (hδ : 0 < δ) : (0 : SignType) ∉ Q := fun hQ => by
  simpa using h1 0 (by simpa) (by simpa) (by simpa)

omit hg h in
include h0 h1 in
/-- The derivative of the square of the height has the sign of `r`. -/
theorem mul_pos_of_mem {z : E × ℝ} (hz : ‖z.1‖ < δ) (hz' : |z.2| < δ) (hP : SignType.sign z.2 ∈ P)
    {t : ℝ} (ht : t = 0 → SignType.sign z.2 ∈ Q) (hz0 : z.2 ≠ 0) :
    0 < z.2 * (g z * fderiv ℝ g z (0, 1) + z.2 * t ^ 2) := by
  by_cases hQ : SignType.sign z.2 ∈ Q
  · have h2 := h1 z hz hz' hQ
    have h3 : 0 ≤ (z.2 * t) ^ 2 := sq_nonneg _
    linarith
  · rw [h0 z hz hz' ⟨hP, hQ⟩]
    have ht : t ≠ 0 := fun h => hQ (ht h)
    have h3 : 0 < (z.2 * t) ^ 2 := by positivity
    linarith

include h0 h1

/-- The height has a derivative that is not zero. -/
theorem deriv_polarHeight_ne_zero {u : E} {r t : ℝ} (hu : ‖u‖ < δ) (hr : |r| < δ)
    (hP : SignType.sign r ∈ P) (ht : t = 0 → SignType.sign r ∈ Q) :
    deriv (fun r => polarHeight g ((u, r), t)) r ≠ 0 := by
  have hc : ContDiffAt ℝ ∞ (fun r => ((u, r), t)) r := by fun_prop
  have hδ : 0 < δ := (norm_nonneg u).trans_lt hu
  rcases eq_or_ne r 0 with rfl | hr0
  · have ht0 : t ≠ 0 := fun h2 => zero_notMem h1 hδ (by simpa using ht h2)
    have h2 := ((contDiffAt_sqrt hg (x := ((u, 0), t)) hu hr fun h2 => absurd h2 ht0).comp 0 hc
      |>.differentiableAt (by simp)).hasDerivAt
    have h3 := ((hasDerivAt_id (0 : ℝ)).mul h2).deriv
    refine ne_of_eq_of_ne h3 ?_
    simp only [id_eq, zero_mul, add_zero, one_mul, Function.comp_apply]
    positivity
  · intro h2
    have h3 := ((contDiffAt_polarHeight hg h (x := ((u, r), t)) hu hr fun ht0 h3 => by
      simpa [h3] using h1 (u, r) hu hr (ht ht0)).comp r hc |>.differentiableAt (by simp)).hasDerivAt
    have h4 : deriv (polarHeight g ∘ fun r => ((u, r), t)) r = 0 := h2
    rw [h4] at h3
    have h5 := h3.pow 2
    have h6 := ((hasDerivAt_right (setOf_norm_lt_eq_ball (E := E) δ ▸ hg) (u := u) (r := r)
      (setOf_norm_lt_eq_ball (E := E) δ ▸ ⟨hu, hr⟩)).pow 2).add
        ((hasDerivAt_pow 2 r).mul_const (t ^ 2))
    have h7 := h5.unique (h6.congr_of_eventuallyEq (.of_forall fun r =>
      polarHeight_sq (x := ((u, r), t)) (h u hu)))
    have h8 := mul_pos_of_mem h0 h1 (z := (u, r)) hu hr hP ht hr0
    refine h8.ne' ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero] at h7
    dsimp only
    linear_combination (-r / 2) * h7

omit h in
/-- The square of the height grows on each side. -/
theorem strictMonoOn_sq {u : E} (hu : ‖u‖ < δ) {σ : SignType} (hσ : σ ≠ 0) (hP : σ ∈ P) {t : ℝ}
    (ht : t = 0 → σ ∈ Q) :
    StrictMonoOn (fun a => g (u, σ * a) ^ 2 + a ^ 2 * t ^ 2) (Ico 0 δ) := by
  have hmem (a) (ha : a ∈ Ico 0 δ) : |σ * a| < δ := by
    rw [abs_mul, abs_coe hσ, one_mul, abs_of_nonneg ha.1]
    exact ha.2
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 δ) ?_ fun a ha => ?_
  · exact ((hg.continuousOn.comp (f := fun a : ℝ => (u, σ * a)) (by fun_prop)
      fun a ha => ⟨hu, hmem a ha⟩).pow 2).add (by fun_prop)
  · rw [interior_Ico] at ha
    have hs := sign_coe_mul (σ := σ) ha.1
    have h2 := hasDerivAt_right (setOf_norm_lt_eq_ball (E := E) δ ▸ hg) (u := u) (r := σ * a)
      (setOf_norm_lt_eq_ball (E := E) δ ▸ ⟨hu, hmem a (Ioo_subset_Ico_self ha)⟩)
    have h3 : HasDerivAt (fun a : ℝ => σ * a) σ a := by
      simpa using (hasDerivAt_id a).const_mul (σ : ℝ)
    have h4 := ((h2.comp a h3).pow 2).add ((hasDerivAt_pow 2 a).mul_const (t ^ 2))
    have h5 := mul_pos_of_mem h0 h1 (z := (u, σ * a)) hu (hmem a (Ioo_subset_Ico_self ha))
      (hs.symm ▸ hP) (hs.symm ▸ ht) (sign_ne_zero.1 (hs.symm ▸ hσ))
    have h6 : (σ : ℝ) ^ 2 = 1 := by rw [← sq_abs, abs_coe hσ, one_pow]
    have h7 : 0 < a * (g (u, σ * a) * (fderiv ℝ g (u, σ * a) (0, 1) * σ) + a * t ^ 2) := by
      refine lt_of_lt_of_eq h5 ?_
      linear_combination a ^ 2 * t ^ 2 * h6
    have h8 := pos_of_mul_pos_right h7 ha.1.le
    refine lt_of_lt_of_eq ?_ h4.deriv.symm
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp_apply]
    linarith

/-- The height determines the point of a side. -/
theorem eq_of_polarHeight_eq {u : E} (hu : ‖u‖ < δ) {r r' t : ℝ} (hr : |r| < δ) (hr' : |r'| < δ)
    (hs : SignType.sign r = SignType.sign r') (hP : SignType.sign r ∈ P)
    (ht : t = 0 → SignType.sign r ∈ Q)
    (he : polarHeight g ((u, r), t) = polarHeight g ((u, r'), t)) : r = r' := by
  rcases eq_or_ne (SignType.sign r) 0 with h2 | h2
  · rw [sign_eq_zero_iff.1 h2, sign_eq_zero_iff.1 (hs.symm.trans h2)]
  · refine eq_of_sign_eq_of_sq_eq hs ((sq_eq_sq_iff_abs_eq_abs r r').2 ?_)
    refine (strictMonoOn_sq hg h0 h1 hu h2 hP ht).injOn ⟨abs_nonneg r, hr⟩ ⟨abs_nonneg r', hr'⟩ ?_
    have h3 := congrArg (· ^ 2) he
    simp only [polarHeight_sq (x := ((u, _), t)) (h u hu)] at h3
    simp only [sq_abs, sign_mul_abs]
    rwa [hs, sign_mul_abs]

/-- Every height of the region is that of a point. -/
theorem exists_polarHeight_eq {η : ℝ} (hη : η ≤ δ / 2)
    (hm : ∀ u : E, ‖u‖ ≤ δ / 2 → ∀ σ ∈ Q, η ≤ |g (u, σ * (δ / 2))|) {x : E × ℝ × ℝ}
    (hx : x ∈ polarRegion E P Q η δ) : ∃ r, |r| < δ ∧ SignType.sign r = SignType.sign x.2.1 ∧
      polarHeight g ((x.1, r), x.2.2) = x.2.1 := by
  have hx0 := sign_mem_of_mem_polarRegion hx
  obtain ⟨u, G, t⟩ := x
  obtain ⟨hu, ht, htη, hP, hQ, hQ'⟩ := hx
  dsimp only at hu ht htη hP hQ hQ' hx0 ⊢
  have hδ : 0 < δ := by linarith [(norm_nonneg u).trans_lt hu]
  have hu' : ‖u‖ < δ := by linarith
  have h2 := zero_notMem h1 hδ
  suffices H : ∃ r, |r| < δ ∧ SignType.sign r = SignType.sign G ∧
      g (u, r) ^ 2 + r ^ 2 * t ^ 2 = G ^ 2 by
    obtain ⟨r, hr, hs, he⟩ := H
    have h3 := (polarHeight_sq (x := ((u, r), t)) (h u hu')).trans he
    refine ⟨r, hr, hs, eq_of_sign_eq_of_sq_eq ((sign_polarHeight fun ht0 h4 => h2 ?_).trans hs) h3⟩
    rw [h4, zero_pow two_ne_zero, eq_comm, pow_eq_zero_iff two_ne_zero] at h3
    simpa [h3] using hx0 ht0
  by_cases hG : SignType.sign G ∈ Q
  · have hG0 : SignType.sign G ≠ 0 := fun h3 => h2 (h3 ▸ hG)
    set σ := SignType.sign G
    have hc : ContinuousOn (fun a : ℝ => g (u, σ * a) ^ 2 + a ^ 2 * t ^ 2) (Icc 0 (δ / 2)) :=
      ((hg.continuousOn.comp (f := fun a : ℝ => (u, σ * a)) (by fun_prop) fun a ha => ⟨hu', by
        rw [abs_mul, abs_coe hG0, one_mul, abs_of_nonneg ha.1]
        linarith [ha.2]⟩).pow 2).add (by fun_prop)
    have h3 : G ^ 2 ≤ g (u, σ * (δ / 2)) ^ 2 :=
      sq_le_sq.2 ((hQ hG).le.trans (hm u (hu.le.trans hη) σ hG))
    obtain ⟨a, ha, he⟩ : G ^ 2 ∈ (fun a : ℝ => g (u, σ * a) ^ 2 + a ^ 2 * t ^ 2) '' Icc 0 (δ / 2) :=
      intermediate_value_Icc (by linarith) hc ⟨by simpa [h u hu'] using sq_nonneg G,
        h3.trans (le_add_of_nonneg_right (by positivity))⟩
    have ha0 : 0 < a := ha.1.lt_of_ne' fun ha0 => hG0 (by
      rw [ha0] at he
      simpa [h u hu', σ] using he.symm)
    refine ⟨σ * a, ?_, sign_coe_mul ha0, ?_⟩
    · rw [abs_mul, abs_coe hG0, one_mul, abs_of_pos ha0]
      linarith [ha.2]
    · rw [← he, mul_pow, ← sq_abs (σ : ℝ), abs_coe hG0, one_pow, one_mul]
  · have h3 := hQ' hG
    have ht0 : 0 < t := pos_of_mul_pos_right ((abs_nonneg G).trans_lt h3) hδ.le
    have h4 : SignType.sign (G / t) = SignType.sign G := by
      rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 ht0), mul_one]
    have h5 : |G / t| < δ := by rwa [abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
    refine ⟨G / t, h5, h4, ?_⟩
    rw [h0 (u, G / t) hu' h5 (h4.symm ▸ ⟨hP, hG⟩)]
    field_simp
    ring

/-- **The height has a smooth inverse** on each side, up to `t = 0` on the sides on which `g` is not
zero. -/
theorem exists_inverse_polarHeight [FiniteDimensional ℝ E] (hδ : 0 < δ) :
    ∃ (η : ℝ) (S : E × ℝ × ℝ → ℝ), 0 < η ∧ η < δ ∧
      (∀ x ∈ polarRegion E P Q η δ, |S x| < δ ∧ SignType.sign (S x) = SignType.sign x.2.1 ∧
        polarHeight g ((x.1, S x), x.2.2) = x.2.1) ∧
      (∀ u r t, ‖u‖ < δ → |r| < δ → SignType.sign r ∈ P →
        (u, polarHeight g ((u, r), t), t) ∈ polarRegion E P Q η δ →
          S (u, polarHeight g ((u, r), t), t) = r) ∧
      ContDiffOn ℝ ∞ S (polarRegion E P Q η δ) ∧
      ∀ u, ‖u‖ < η → Tendsto S (𝓝[{x ∈ polarRegion E P Q η δ | SignType.sign x.2.1 ∈ Q}] (u, 0, 0))
        (𝓝 0) := by
  have hQ := zero_notMem h1 hδ
  have hside (u : E) (hu : ‖u‖ < δ) (a : ℝ) (ha : 0 < a) (haδ : a < δ) (σ) (hσ : σ ∈ Q) :
      |(σ : ℝ) * a| < δ ∧ g (u, σ * a) ≠ 0 := by
    have h2 : |(σ : ℝ) * a| < δ := by
      rwa [abs_mul, abs_coe (ne_of_mem_of_not_mem hσ hQ), one_mul, abs_of_pos ha]
    refine ⟨h2, fun h3 => ?_⟩
    simpa [h3] using h1 (u, σ * a) hu h2 ((sign_coe_mul ha).symm ▸ hσ)
  have hc : ContinuousOn (fun q : E × SignType => |g (q.1, q.2 * (δ / 2))|)
      (closedBall 0 (δ / 2) ×ˢ Q) := by
    have h2 : Continuous fun σ : SignType => (σ : ℝ) := continuous_of_discreteTopology
    refine (hg.continuousOn.comp (f := fun q : E × SignType => (q.1, (q.2 : ℝ) * (δ / 2)))
      (by fun_prop) fun q hq => ?_).abs
    have h3 : ‖q.1‖ < δ := (mem_closedBall_zero_iff.1 hq.1).trans_lt (by linarith)
    exact ⟨h3, (hside _ h3 _ (by linarith) (by linarith) _ hq.2).1⟩
  obtain ⟨η, hη0, hηδ', hη⟩ : ∃ η > 0, η ≤ δ / 2 ∧ ∀ u : E, ‖u‖ ≤ δ / 2 → ∀ σ ∈ Q,
      η ≤ |g (u, σ * (δ / 2))| := by
    obtain ⟨m, hm0, hm⟩ := ((isCompact_closedBall (0 : E) (δ / 2)).prod Q.toFinite.isCompact)
      |>.exists_forall_le' hc (a := 0) fun q hq =>
        have h2 := (mem_closedBall_zero_iff.1 hq.1).trans_lt (half_lt_self hδ)
        abs_pos.2 (hside q.1 h2 _ (half_pos hδ) (half_lt_self hδ) _ hq.2).2
    exact ⟨min (δ / 2) m, lt_min (half_pos hδ) hm0, min_le_left _ _, fun u hu σ hσ =>
      (min_le_right _ m).trans (hm (u, σ) ⟨mem_closedBall_zero_iff.2 hu, hσ⟩)⟩
  have hηδ : η < δ := hηδ'.trans_lt (half_lt_self hδ)
  choose! S hS using fun x => exists_polarHeight_eq hg h h0 h1 hηδ' hη (x := x)
  have hsign {u r t} (hx : (u, polarHeight g ((u, r), t), t) ∈ polarRegion E P Q η δ) :
      SignType.sign (polarHeight g ((u, r), t)) = SignType.sign r :=
    sign_polarHeight fun ht0 h4 => hQ (by simpa [h4] using sign_mem_of_mem_polarRegion hx ht0)
  have hSr (u r t) (hu : ‖u‖ < δ) (hr : |r| < δ) (hP : SignType.sign r ∈ P)
      (hx : (u, polarHeight g ((u, r), t), t) ∈ polarRegion E P Q η δ) :
      S (u, polarHeight g ((u, r), t), t) = r := by
    obtain ⟨h2, h3, h4⟩ := hS _ hx
    have h5 := h3.trans (hsign hx)
    exact eq_of_polarHeight_eq hg h h0 h1 hu h2 hr h5 (h5 ▸ hP)
      (fun ht0 => h3 ▸ sign_mem_of_mem_polarRegion hx ht0) h4
  refine ⟨η, S, hη0, hηδ, hS, hSr, fun x hx => ?_, fun u hu => ?_⟩
  · obtain ⟨h2, h3, h4⟩ := hS x hx
    have hxQ := sign_mem_of_mem_polarRegion hx
    let F (q : (E × ℝ × ℝ) × ℝ) : ℝ := polarHeight g ((q.1.1, q.2), q.1.2.2) - q.1.2.1
    have hF : ContDiffAt ℝ ∞ F (x, S x) := by
      have h5 := contDiffAt_polarHeight hg h (x := ((x.1, S x), x.2.2)) (hx.1.trans hηδ) h2
        fun ht0 h5 => by simpa [h5] using h1 (x.1, S x) (hx.1.trans hηδ) h2 (h3 ▸ hxQ ht0)
      have h6 : ContDiffAt ℝ ∞ (fun q : (E × ℝ × ℝ) × ℝ => ((q.1.1, q.2), q.1.2.2)) (x, S x) := by
        fun_prop
      exact (h5.comp (x, S x) h6).sub contDiffAt_fst.snd.fst
    have hinv : (fderiv ℝ F (x, S x) ∘L .inr ℝ (E × ℝ × ℝ) ℝ).IsInvertible := by
      refine ParametricMorse.isInvertible_of_apply_one_ne_zero fun h5 => ?_
      have h6 := ((hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (S x)
        ((hasDerivAt_const (S x) x).prodMk (hasDerivAt_id (S x)))).add_const x.2.1
      refine deriv_polarHeight_ne_zero hg h h0 h1 (hx.1.trans hηδ) h2 (h3 ▸ hx.2.2.2.1)
        (fun ht0 => h3 ▸ hxQ ht0) (t := x.2.2) (Eq.trans ?_ (h6.deriv.trans h5))
      exact congrArg (deriv · (S x)) (funext fun r => (sub_add_cancel _ _).symm)
    set ψ := hF.implicitFunction (by simp) hinv
    have hψ : ContDiffAt ℝ ∞ ψ x := hF.contDiffAt_implicitFunction (by simp) hinv
    have hψx : ψ x = S x := hF.implicitFunction_apply_self (by simp) hinv
    refine hψ.contDiffWithinAt.congr_of_eventuallyEq ?_ hψx.symm
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (hF.eventually_apply_implicitFunction (by simp) hinv), nhdsWithin_le_nhds
      (hψ.continuousAt.abs.eventually_lt_const (hψx.symm ▸ h2))] with y hy hyF hyδ
    have h5 : polarHeight g ((y.1, ψ y), y.2.2) = y.2.1 :=
      sub_eq_zero.1 (hyF.trans (sub_eq_zero.2 h4))
    have h6 : (y.1, polarHeight g ((y.1, ψ y), y.2.2), y.2.2) ∈
        polarRegion E P Q η δ := h5.symm ▸ hy
    have h7 := hSr y.1 (ψ y) y.2.2 (hy.1.trans hηδ) hyδ (hsign h6 ▸ h6.2.2.2.1) h6
    rwa [h5] at h7
  · refine (nhds_basis_abs_sub_lt 0).tendsto_right_iff.2 fun ε hε => ?_
    have hu' := hu.trans hηδ
    obtain ⟨ρ, hρ, hρδ, hρε⟩ : ∃ ρ > 0, ρ < δ ∧ ρ ≤ ε := ⟨min ε (δ / 2), lt_min hε (half_pos hδ),
      (min_le_right _ _).trans_lt (half_lt_self hδ), min_le_left _ _⟩
    have h2 : ∀ᶠ x : E × ℝ × ℝ in 𝓝 (u, 0, 0), ∀ σ : SignType, σ ∈ Q →
        x.2.1 ^ 2 < g (x.1, σ * ρ) ^ 2 := by
      refine eventually_all.2 fun σ => eventually_imp_distrib_left.2 fun hσ => ?_
      obtain ⟨h3, h4⟩ := hside u hu' ρ hρ hρδ σ hσ
      have hO : IsOpen {z : E × ℝ | ‖z.1‖ < δ ∧ |z.2| < δ} :=
        setOf_norm_lt_eq_ball (E := E) δ ▸ isOpen_ball
      have h5 : ContinuousAt (fun x : E × ℝ × ℝ => g (x.1, σ * ρ)) (u, 0, 0) :=
        ContinuousAt.comp (f := fun x : E × ℝ × ℝ => (x.1, σ * ρ))
          (hg.continuousOn.continuousAt (hO.mem_nhds ⟨hu', h3⟩)) (by fun_prop)
      refine ContinuousAt.eventually_lt (by fun_prop) (h5.pow 2) ?_
      simpa using sq_pos_of_ne_zero h4
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with x hx hxg
    obtain ⟨h3, h4, h5⟩ := hS x hx.1
    have h6 := hxg _ hx.2
    rw [sub_zero]
    refine (lt_of_not_ge fun h7 => ?_).trans_le hρε
    have h8 := (strictMonoOn_sq hg h0 h1 (hx.1.1.trans hηδ) (ne_of_mem_of_not_mem hx.2 hQ)
      hx.1.2.2.2.1 (t := x.2.2) fun _ => hx.2).monotoneOn ⟨hρ.le, hρδ⟩ ⟨abs_nonneg _, h3⟩ h7
    have h9 := polarHeight_sq (x := ((x.1, S x), x.2.2)) (h _ (hx.1.1.trans hηδ))
    simp only [← h4, sign_mul_abs, sq_abs] at h8 h6
    rw [h5] at h9
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg x.2.2)]

end Topology.Fold
