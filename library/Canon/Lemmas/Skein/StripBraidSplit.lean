/-
Splitting a loop round two points of the plane into a loop round each of them.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Splitting a loop round two points

When three parallel strips are twisted, one strip runs once round the other two.  Seen in a
cross-section of the cylinder of the strips, its centre line is a path of the plane which runs
once round two points; it can be deformed, without touching the two points, into a path which
runs first round one of them and then round the other.  This file constructs the deformation
with explicit bounds: for the points `-e` and `e` of the real axis and the loops through the
point `h i` of the imaginary axis, the deformation stays at the distance
`min (h - e) (2 e - √(e² + h²))` from the two points and inside the disc of radius
`h + 2 √(e² + h²)`.

The circle about `0` through `h i` is first blown up to the circle about `-h i` through `h i`.
This circle is the diagonal `a = b` of the family of points
`-e + exp (a i) (h i + e) + (exp (b i) - 1) (h i - e)`, which for `b = 0` run through the circle
about `-e` and for `a = 2π` through the circle about `e`; the points of the family with
`0 ≤ b ≤ a ≤ 2π` keep the distance `2 e - √(e² + h²)` from `-e` and `e`.

## Main definitions

* `Skein.StripBraid.IsHomotopicIn K x₀ x₁ γ γ'`: the paths `γ` and `γ'` are joined by a smooth
  homotopy with values in `K` which is fixed outside the interval `(x₀, x₁)`.
* `Skein.StripBraid.clearSet e κ ρ`: the points of the plane at distance at least `κ` from `-e`
  and `e` and at most `ρ` from `0`.

## Main results

* `Skein.StripBraid.IsHomotopicIn.trans`, `Skein.StripBraid.isHomotopicIn_of_segment`: homotopies
  can be performed one after the other; moving the parameters of a smooth family along segments
  is a homotopy.
* `Skein.StripBraid.isHomotopicIn_loopSplit`: the loop round `-e` and `e` is homotopic, in
  `clearSet`, to the loop round `-e` followed by the loop round `e`.
-/

open Set Complex
open scoped ContDiff

noncomputable section

namespace Skein.StripBraid

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The paths `γ` and `γ'` are joined by a smooth homotopy `Γ (u, x)`, `Γ (0, ·) = γ`,
`Γ (1, ·) = γ'`, all of whose values lie in `K` and which does not move the points `γ x` with
`x` outside the interval `(x₀, x₁)`. -/
def IsHomotopicIn (K : Set V) (x₀ x₁ : ℝ) (γ γ' : ℝ → V) : Prop :=
  ∃ Γ : ℝ × ℝ → V, ContDiff ℝ ∞ Γ ∧ (∀ x, Γ (0, x) = γ x) ∧ (∀ x, Γ (1, x) = γ' x) ∧
    (∀ u x, x ∉ Ioo x₀ x₁ → Γ (u, x) = γ x) ∧ ∀ u x, Γ (u, x) ∈ K

/-- A homotopy with values in `K` is a homotopy with values in every larger set. -/
theorem IsHomotopicIn.mono {K K' : Set V} {x₀ x₁ : ℝ} {γ γ' : ℝ → V}
    (h : IsHomotopicIn K x₀ x₁ γ γ') (hK : K ⊆ K') : IsHomotopicIn K' x₀ x₁ γ γ' := by
  obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Γ, h1, h2, h3, h4, fun u x => hK (h5 u x)⟩

/-- Homotopies in `K` can be performed one after the other. -/
theorem IsHomotopicIn.trans {K : Set V} {x₀ x₁ : ℝ} {γ γ' γ'' : ℝ → V}
    (h : IsHomotopicIn K x₀ x₁ γ γ') (h' : IsHomotopicIn K x₀ x₁ γ' γ'') :
    IsHomotopicIn K x₀ x₁ γ γ'' := by
  obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨Γ', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨fun p => Γ (Real.smoothTransition (2 * p.1), p.2) +
    Γ' (Real.smoothTransition (2 * p.1 - 1), p.2) - Γ' (0, p.2), ?_, ?_, ?_, ?_, ?_⟩
  · have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have e1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition (2 * p.1), p.2) :=
      (hτ.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
    have e2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition (2 * p.1 - 1), p.2) :=
      (hτ.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
    have e3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((0 : ℝ), p.2) := contDiff_const.prodMk contDiff_snd
    exact ((h1.comp e1).add (h1'.comp e2)).sub (h1'.comp e3)
  · intro x
    have e1 : Real.smoothTransition (2 * 0 - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    show Γ (Real.smoothTransition (2 * 0), x) + Γ' (Real.smoothTransition (2 * 0 - 1), x) -
      Γ' (0, x) = γ x
    rw [e1, mul_zero, Real.smoothTransition.zero, h2, add_sub_cancel_right]
  · intro x
    have e1 : Real.smoothTransition (2 * 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have e2 : Real.smoothTransition (2 * 1 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    show Γ (Real.smoothTransition (2 * 1), x) + Γ' (Real.smoothTransition (2 * 1 - 1), x) -
      Γ' (0, x) = γ'' x
    rw [e1, e2, h3, h2', h3', add_sub_cancel_left]
  · intro u x hx
    simp only [h4 _ x hx, h4' _ x hx, add_sub_cancel_right]
  · intro u x
    rcases le_total u (1 / 2) with hu | hu
    · have e1 : Real.smoothTransition (2 * u - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [e1, add_sub_cancel_right]
      exact h5 _ x
    · have e1 : Real.smoothTransition (2 * u) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      simp only [e1, h3, h2', add_sub_cancel_left]
      exact h5' _ x

/-- Moving the parameters of a smooth family of points along straight segments is a homotopy. -/
theorem isHomotopicIn_of_segment {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set V}
    {x₀ x₁ : ℝ} {F : W → V} (hF : ContDiff ℝ ∞ F) {p q : ℝ → W} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q)
    (hout : ∀ x, x ∉ Ioo x₀ x₁ → ∀ t ∈ Icc (0 : ℝ) 1, F (p x + t • (q x - p x)) = F (p x))
    (hK : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, F (p x + t • (q x - p x)) ∈ K) :
    IsHomotopicIn K x₀ x₁ (fun x => F (p x)) fun x => F (q x) := by
  refine ⟨fun z => F (p z.2 + Real.smoothTransition z.1 • (q z.2 - p z.2)), ?_, ?_, ?_, ?_, ?_⟩
  · exact hF.comp ((hp.comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        ((hq.comp contDiff_snd).sub (hp.comp contDiff_snd))))
  · intro x
    simp [Real.smoothTransition.zero]
  · intro x
    simp [Real.smoothTransition.one]
  · intro u x hx
    exact hout x hx _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro u x
    exact hK x _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩


/-! ### Paths in the plane avoiding two points -/

/-- The points of the plane at distance at least `κ` from each of the points `-e` and `e` of the
real axis, and at most `ρ` from the origin. -/
def clearSet (e κ ρ : ℝ) : Set ℂ :=
  {z | κ ≤ ‖z + e‖ ∧ κ ≤ ‖z - e‖ ∧ ‖z‖ ≤ ρ}

/-- The set of the points away from `-e` and `e` grows when the distance `κ` decreases and the
radius `ρ` increases. -/
theorem clearSet_subset {e κ κ' ρ ρ' : ℝ} (hκ : κ' ≤ κ) (hρ : ρ ≤ ρ') :
    clearSet e κ ρ ⊆ clearSet e κ' ρ' :=
  fun _ hz => ⟨hκ.trans hz.1, hκ.trans hz.2.1, hz.2.2.trans hρ⟩

/-- The exponential of `2 π i` is `1`. -/
private lemma exp_two_pi_ofReal_mul_I : exp ((2 * Real.pi : ℝ) * I) = 1 := by
  push_cast
  exact exp_two_pi_mul_I

/-- The function `t ↦ exp (t i)` is smooth. -/
private lemma contDiff_exp_ofReal_mul_I : ContDiff ℝ ∞ fun t : ℝ => exp (t * I) :=
  (ofRealCLM.contDiff.mul contDiff_const).cexp

/-- The distance of the point `h i` from `-e` is `√(e² + h²)`. -/
private lemma norm_mul_I_add (e h : ℝ) : ‖(h : ℂ) * I + e‖ = √(e ^ 2 + h ^ 2) := by
  rw [add_comm, norm_add_mul_I]

/-- The distance of the point `h i` from `e` is `√(e² + h²)`. -/
private lemma norm_mul_I_sub (e h : ℝ) : ‖(h : ℂ) * I - e‖ = √(e ^ 2 + h ^ 2) := by
  have := norm_add_mul_I (-e) h
  rw [neg_sq] at this
  rw [← this]
  congr 1
  push_cast
  ring

/-- The square of the distance from `e` to the point
`-e + exp (2 α i) (h i + e) + (exp (B i) - 1) (h i - e)`. -/
private lemma sq_norm_aux (e h α B : ℝ) :
    ‖((h : ℂ) * I + e) * (exp ((2 * α : ℝ) * I) - 1) + ((h : ℂ) * I - e) * exp (B * I)‖ ^ 2 =
      (e ^ 2 + h ^ 2) * (1 + 4 * Real.sin α ^ 2) +
        4 * Real.sin α *
          (2 * e * h * Real.cos (α - B) + (e ^ 2 - h ^ 2) * Real.sin (α - B)) := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [add_re, mul_re, sub_re, add_im, mul_im, sub_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im]
  rw [Real.cos_two_mul, Real.sin_two_mul, Real.cos_sub, Real.sin_sub]
  linear_combination (4 * (e ^ 2 + h ^ 2) * (Real.cos α ^ 2 - 1) +
    4 * (h ^ 2 - e ^ 2) * Real.cos B - 8 * e * h * Real.sin B) * Real.sin_sq_add_cos_sq α +
    (e ^ 2 + h ^ 2) * Real.sin_sq_add_cos_sq B

/-- The points `-e + exp (a i) (h i + e) + (exp (b i) - 1) (h i - e)` with `0 ≤ b ≤ a ≤ 2π` keep
the distance `2 e - √(e² + h²)` from `e`.  For a fixed `a` they form an arc of a circle, from a
point of the circle about `-e` through `h i` to a point of the circle about `-h i` through
`h i`; the distance from `e` is smallest at one of the two ends, unless the arc is so short that
its whole circle is far from `e`. -/
private lemma le_norm_split_sub {e h : ℝ} (he : 0 < e) (heh : e ≤ h) {a b : ℝ} (hb : 0 ≤ b)
    (hba : b ≤ a) (ha : a ≤ 2 * Real.pi) :
    2 * e - √(e ^ 2 + h ^ 2) ≤
      ‖((h : ℂ) * I + e) * (exp (a * I) - 1) + ((h : ℂ) * I - e) * exp (b * I)‖ := by
  set ρ := √(e ^ 2 + h ^ 2) with hρdef
  have hρ2 : ρ ^ 2 = e ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  rcases le_or_gt (2 * e - ρ) 0 with hκ | hκ
  · exact hκ.trans (norm_nonneg _)
  have hh : 0 < h := he.trans_le heh
  set α := a / 2 with hα
  have hα0 : 0 ≤ α := div_nonneg (hb.trans hba) zero_le_two
  have hα1 : α ≤ Real.pi := by linarith
  have hs0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hα1
  have haα : ((2 * α : ℝ) : ℂ) = (a : ℂ) := by
    rw [hα]
    push_cast
    ring
  -- the angle `φ` of `(e + h * I) ^ 2`
  set c := (e ^ 2 - h ^ 2) / ρ ^ 2 with hc
  have hc0 : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have hc1 : -1 ≤ c := by
    rw [hc, le_div_iff₀ (by positivity)]
    nlinarith
  set φ := Real.arccos c with hφ
  have hφcos : Real.cos φ = c := Real.cos_arccos hc1 (hc0.trans zero_le_one)
  have hφsin : Real.sin φ = 2 * e * h / ρ ^ 2 := by
    rw [hφ, Real.sin_arccos]
    have h1 : 1 - c ^ 2 = (2 * e * h / ρ ^ 2) ^ 2 := by
      rw [hc, hρ2]
      field_simp
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have hφ1 : Real.pi / 2 ≤ φ :=
    not_lt.1 fun h => (Real.arccos_lt_pi_div_two.1 h).not_ge hc0
  have hφ2 : φ ≤ Real.pi := Real.arccos_le_pi c
  -- the squared distance as a function of `b`
  have key : ∀ b' : ℝ,
      ‖((h : ℂ) * I + e) * (exp (a * I) - 1) + ((h : ℂ) * I - e) * exp (b' * I)‖ ^ 2 =
        ρ ^ 2 * (1 + 4 * Real.sin α ^ 2) +
          4 * Real.sin α * (ρ ^ 2 * Real.sin (φ + (α - b'))) := by
    intro b'
    have h1 := sq_norm_aux e h α b'
    rw [haα] at h1
    rw [h1, Real.sin_add, hφcos, hφsin, hc, ← hρ2]
    field_simp
  -- the two ends of the arc
  have hend0 : (2 * e - ρ) ^ 2 ≤ ρ ^ 2 * (1 + 4 * Real.sin α ^ 2) +
      4 * Real.sin α * (ρ ^ 2 * Real.sin (φ + α)) := by
    have h1 := key 0
    have h2 : ((h : ℂ) * I + e) * (exp (a * I) - 1) + ((h : ℂ) * I - e) * exp ((0 : ℝ) * I) =
        ((h : ℂ) * I + e) * exp (a * I) - (2 * e : ℝ) := by
      simp
      ring
    rw [h2, sub_zero] at h1
    rw [← h1]
    refine pow_le_pow_left₀ hκ.le ?_ 2
    have h3 := norm_sub_norm_le (((2 * e : ℝ) : ℂ)) (((h : ℂ) * I + e) * exp (a * I))
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_mul_I_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← norm_neg, neg_sub] at h3
    exact h3
  have hend1 : (2 * e - ρ) ^ 2 ≤ ρ ^ 2 * (1 + 4 * Real.sin α ^ 2) +
      4 * Real.sin α * (ρ ^ 2 * Real.sin (φ - α)) := by
    have h1 := key a
    rw [show φ + (α - a) = φ - α by rw [hα]; ring] at h1
    rw [← h1]
    refine pow_le_pow_left₀ hκ.le ?_ 2
    have h2 : ((h : ℂ) * I + e) * (exp (a * I) - 1) + ((h : ℂ) * I - e) * exp (a * I) =
        ((2 * h : ℝ) : ℂ) * I * exp (a * I) - ((h : ℂ) * I + e) := by
      push_cast
      ring
    rw [h2]
    have h3 := norm_sub_norm_le (((2 * h : ℝ) : ℂ) * I * exp (a * I)) ((h : ℂ) * I + e)
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_mul_I_add, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
    linarith
  -- reduction to the squares
  suffices hsq : (2 * e - ρ) ^ 2 ≤ ρ ^ 2 * (1 + 4 * Real.sin α ^ 2) +
      4 * Real.sin α * (ρ ^ 2 * Real.sin (φ + (α - b))) by
    rw [← key b] at hsq
    exact (pow_le_pow_iff_left₀ hκ.le (norm_nonneg _) two_ne_zero).1 hsq
  set t := α - b with ht
  have ht0 : -α ≤ t := by rw [ht, hα]; linarith
  have ht1 : t ≤ α := by rw [ht]; linarith
  rcases le_or_gt (φ + α) (3 * Real.pi / 2) with hcase | hcase
  · -- the sine is at least its value at one of the two ends
    rcases le_total (φ + t) (Real.pi / 2) with hy | hy
    · have h1 : Real.sin (φ - α) ≤ Real.sin (φ + t) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hy (by linarith)
      have h2 : 4 * Real.sin α * (ρ ^ 2 * Real.sin (φ - α)) ≤
          4 * Real.sin α * (ρ ^ 2 * Real.sin (φ + t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      linarith
    · have h1 : Real.sin (φ + α) ≤ Real.sin (φ + t) := by
        rw [← Real.sin_pi_sub (φ + α), ← Real.sin_pi_sub (φ + t)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have h2 : 4 * Real.sin α * (ρ ^ 2 * Real.sin (φ + α)) ≤
          4 * Real.sin α * (ρ ^ 2 * Real.sin (φ + t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      linarith
  · -- the arc is short: its circle is far from the point
    have h1 : Real.sin α ≤ -c := by
      rw [← hφcos, ← Real.sin_sub_pi_div_two, ← Real.sin_pi_sub α]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h2 : ρ ^ 2 * Real.sin α ≤ h ^ 2 - e ^ 2 := by
      have h3 : ρ ^ 2 * Real.sin α ≤ ρ ^ 2 * -c := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : ρ ^ 2 * -c = h ^ 2 - e ^ 2 := by
        rw [hc]
        field_simp
        ring
      linarith
    have h5 : 2 * e - ρ ≤ ρ * (1 - 2 * Real.sin α) := by
      have h6 : ρ * (2 * e - ρ) ≤ ρ * (ρ * (1 - 2 * Real.sin α)) := by nlinarith
      exact le_of_mul_le_mul_left h6 hρ0
    have h7 : (2 * e - ρ) ^ 2 ≤ (ρ * (1 - 2 * Real.sin α)) ^ 2 := pow_le_pow_left₀ hκ.le h5 2
    have h8 : -1 ≤ Real.sin (φ + t) := Real.neg_one_le_sin _
    have h9 : 4 * Real.sin α * (ρ ^ 2 * -1) ≤ 4 * Real.sin α * (ρ ^ 2 * Real.sin (φ + t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (by positivity)) (by positivity)
    nlinarith

/-- The complex conjugate of `exp ((2 π - t) i)` is `exp (t i)`. -/
private lemma conj_exp_two_pi_sub (t : ℝ) :
    (starRingEnd ℂ) (exp ((2 * Real.pi - t : ℝ) * I)) = exp (t * I) := by
  rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
  have h1 : ((2 * Real.pi - t : ℝ) : ℂ) * -I = (t : ℂ) * I - 2 * Real.pi * I := by
    push_cast
    ring
  rw [h1, Complex.exp_periodic.sub_eq]

/-- The points `-e + exp (a i) (h i + e) + (exp (b i) - 1) (h i - e)` with `0 ≤ b ≤ a ≤ 2π` keep
the distance `2 e - √(e² + h²)` from `-e`: the reflection in the imaginary axis exchanges the
two distances and maps the point of `(a, b)` to the point of `(2π - b, 2π - a)`. -/
private lemma le_norm_split_add {e h : ℝ} (he : 0 < e) (heh : e ≤ h) {a b : ℝ} (hb : 0 ≤ b)
    (hba : b ≤ a) (ha : a ≤ 2 * Real.pi) :
    2 * e - √(e ^ 2 + h ^ 2) ≤
      ‖((h : ℂ) * I + e) * exp (a * I) + ((h : ℂ) * I - e) * (exp (b * I) - 1)‖ := by
  have h1 := le_norm_split_sub he heh (a := 2 * Real.pi - b) (b := 2 * Real.pi - a)
    (by linarith) (by linarith) (by linarith)
  have h2 : ((h : ℂ) * I + e) * exp (a * I) + ((h : ℂ) * I - e) * (exp (b * I) - 1) =
      -(starRingEnd ℂ) (((h : ℂ) * I + e) * (exp ((2 * Real.pi - b : ℝ) * I) - 1) +
        ((h : ℂ) * I - e) * exp ((2 * Real.pi - a : ℝ) * I)) := by
    simp only [map_add, map_mul, map_sub, map_one, conj_ofReal, conj_I, conj_exp_two_pi_sub]
    ring
  rwa [h2, norm_neg, Complex.norm_conj]

/-- The point `h i` turned by the angle `a` about `-e`, then displaced as `h i` is by the turn by
the angle `b ≤ a` about `e`, stays at the distance at least `2 e - √(e² + h²)` from `-e` and from
`e`, and within the radius `h + 2 √(e² + h²)` of the origin. -/
private lemma split_mem {e h : ℝ} (he : 0 < e) (heh : e ≤ h) {a b : ℝ} (hb : 0 ≤ b)
    (hba : b ≤ a) (ha : a ≤ 2 * Real.pi) :
    -(e : ℂ) + exp (a * I) * (h * I + e) + (exp (b * I) - 1) * (h * I - e) ∈
      clearSet e (2 * e - √(e ^ 2 + h ^ 2)) (h + 2 * √(e ^ 2 + h ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : -(e : ℂ) + exp (a * I) * (h * I + e) + (exp (b * I) - 1) * (h * I - e) + e =
        ((h : ℂ) * I + e) * exp (a * I) + ((h : ℂ) * I - e) * (exp (b * I) - 1) := by ring
    rw [h1]
    exact le_norm_split_add he heh hb hba ha
  · have h1 : -(e : ℂ) + exp (a * I) * (h * I + e) + (exp (b * I) - 1) * (h * I - e) - e =
        ((h : ℂ) * I + e) * (exp (a * I) - 1) + ((h : ℂ) * I - e) * exp (b * I) := by ring
    rw [h1]
    exact le_norm_split_sub he heh hb hba ha
  · have h1 : -(e : ℂ) + exp (a * I) * (h * I + e) + (exp (b * I) - 1) * (h * I - e) =
        exp (a * I) * (h * I + e) + exp (b * I) * (h * I - e) - h * I := by ring
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, one_mul, one_mul,
      norm_mul_I_add, norm_mul_I_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (he.le.trans heh)]
    linarith

/-- The points of the circle about `-e` through `h i`. -/
private lemma circle_left_mem {e h : ℝ} (he : 0 ≤ e) {E : ℂ} (hE : ‖E‖ = 1) :
    -(e : ℂ) + E * (h * I + e) ∈
      clearSet e (2 * e - √(e ^ 2 + h ^ 2)) (e + √(e ^ 2 + h ^ 2)) := by
  have hρ : e ≤ √(e ^ 2 + h ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg h])
  have hn : ‖E * ((h : ℂ) * I + e)‖ = √(e ^ 2 + h ^ 2) := by
    rw [norm_mul, hE, one_mul, norm_mul_I_add]
  have he' : ‖(e : ℂ)‖ = e := by rw [Complex.norm_real, Real.norm_of_nonneg he]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : -(e : ℂ) + E * (h * I + e) + e = E * (h * I + e) := by ring
    rw [h1, hn]
    linarith
  · have h1 : -(e : ℂ) + E * (h * I + e) - e = E * (h * I + e) - (2 * e : ℝ) := by
      push_cast
      ring
    have h2 := norm_sub_norm_le (((2 * e : ℝ) : ℂ)) (E * ((h : ℂ) * I + e))
    rw [hn, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← norm_neg, neg_sub] at h2
    rw [h1]
    exact h2
  · refine (norm_add_le _ _).trans ?_
    rw [norm_neg, he', hn]

/-- The points of the circle about `e` through `h i`. -/
private lemma circle_right_mem {e h : ℝ} (he : 0 ≤ e) {E : ℂ} (hE : ‖E‖ = 1) :
    (e : ℂ) + E * (h * I - e) ∈
      clearSet e (2 * e - √(e ^ 2 + h ^ 2)) (e + √(e ^ 2 + h ^ 2)) := by
  have hρ : e ≤ √(e ^ 2 + h ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg h])
  have hn : ‖E * ((h : ℂ) * I - e)‖ = √(e ^ 2 + h ^ 2) := by
    rw [norm_mul, hE, one_mul, norm_mul_I_sub]
  have he' : ‖(e : ℂ)‖ = e := by rw [Complex.norm_real, Real.norm_of_nonneg he]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (e : ℂ) + E * (h * I - e) + e = (2 * e : ℝ) - -(E * (h * I - e)) := by
      push_cast
      ring
    have h2 := norm_sub_norm_le (((2 * e : ℝ) : ℂ)) (-(E * ((h : ℂ) * I - e)))
    rw [norm_neg, hn, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    rw [h1]
    exact h2
  · rw [add_sub_cancel_left, hn]
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [he', hn]

/-- The points `h i ((1 + t) E - t)`, `0 ≤ t ≤ 1`, of the circles through `h i` about the points
`-t h i`. -/
private lemma inflate_mem {e h t : ℝ} (he : 0 ≤ e) (hh : 0 ≤ h) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {E : ℂ} (hE : ‖E‖ = 1) :
    (h : ℂ) * I * ((1 + (t : ℂ)) * E - t) ∈ clearSet e (h - e) (3 * h) := by
  have hn : ‖(h : ℂ) * I * ((1 + (t : ℂ)) * E)‖ = h * (1 + t) := by
    rw [show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_mul, norm_mul,
      hE, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hh,
      Real.norm_of_nonneg (by positivity), mul_one, mul_one]
  have hm : ‖(h : ℂ) * I * t‖ = h * t := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hh, Real.norm_of_nonneg ht0, mul_one]
  have he' : ‖(e : ℂ)‖ = e := by rw [Complex.norm_real, Real.norm_of_nonneg he]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (h : ℂ) * I * ((1 + (t : ℂ)) * E) =
        ((h : ℂ) * I * ((1 + (t : ℂ)) * E - t) + e) + ((h : ℂ) * I * t - e) := by ring
    have h2 := norm_add_le ((h : ℂ) * I * ((1 + (t : ℂ)) * E - t) + e) ((h : ℂ) * I * t - e)
    rw [← h1, hn] at h2
    have h3 : ‖(h : ℂ) * I * t - e‖ ≤ h * t + e := (norm_sub_le _ _).trans (by rw [hm, he'])
    linarith
  · have h1 : (h : ℂ) * I * ((1 + (t : ℂ)) * E) =
        ((h : ℂ) * I * ((1 + (t : ℂ)) * E - t) - e) + ((h : ℂ) * I * t + e) := by ring
    have h2 := norm_add_le ((h : ℂ) * I * ((1 + (t : ℂ)) * E - t) - e) ((h : ℂ) * I * t + e)
    rw [← h1, hn] at h2
    have h3 : ‖(h : ℂ) * I * t + e‖ ≤ h * t + e := (norm_add_le _ _).trans (by rw [hm, he'])
    linarith
  · have h1 : (h : ℂ) * I * ((1 + (t : ℂ)) * E - t) =
        (h : ℂ) * I * ((1 + (t : ℂ)) * E) - (h : ℂ) * I * t := by ring
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [hn, hm]
    nlinarith

/-- A point outside the open interval `(x₀, x₁)` is at most `x₀` or at least `x₁`. -/
private lemma le_or_le_of_notMem_Ioo {x₀ x₁ x : ℝ} (hx : x ∉ Ioo x₀ x₁) : x ≤ x₀ ∨ x₁ ≤ x := by
  rcases le_or_gt x x₀ with h | h
  · exact Or.inl h
  · exact Or.inr (not_lt.1 fun h' => hx ⟨h, h'⟩)

/-- The circle about `0` through `h i` is blown up to the circle about `-h i` through `h i`. -/
private lemma isHomotopicIn_inflate {e h : ℝ} (he : 0 ≤ e) (hh : 0 ≤ h) {x₀ x₁ : ℝ}
    {θ θ' : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ')
    (h0 : ∀ x ≤ x₀, θ x = 0 ∧ θ' x = 0)
    (h1 : ∀ x, x₁ ≤ x → θ x = 2 * Real.pi ∧ θ' x = 2 * Real.pi) :
    IsHomotopicIn (clearSet e (h - e) (3 * h)) x₀ x₁ (fun x => exp (θ x * I) * (h * I))
      fun x => h * I * (2 * exp (θ' x * I) - 1) := by
  have hF : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      (h : ℂ) * I * ((1 + (z.2 : ℂ)) * exp (z.1 * I) - z.2) := by
    have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.2 : ℂ) := ofRealCLM.contDiff.comp contDiff_snd
    exact contDiff_const.mul
      (((contDiff_const.add h2).mul (contDiff_exp_ofReal_mul_I.comp contDiff_fst)).sub h2)
  have key := isHomotopicIn_of_segment (K := clearSet e (h - e) (3 * h)) (x₀ := x₀) (x₁ := x₁) hF
    (p := fun x => (θ x, 0)) (q := fun x => (θ' x, 1)) (hθ.prodMk contDiff_const)
    (hθ'.prodMk contDiff_const) ?_ ?_
  · convert key using 2
    · simp only [ofReal_zero, add_zero, one_mul, sub_zero]
      ring
    · simp only [ofReal_one]
      ring
  · intro x hx t ht
    have hv : ∃ v : ℝ, θ x = v ∧ θ' x = v ∧ exp (v * I) = 1 := by
      rcases le_or_le_of_notMem_Ioo hx with hx | hx
      · exact ⟨0, (h0 x hx).1, (h0 x hx).2, by simp⟩
      · exact ⟨2 * Real.pi, (h1 x hx).1, (h1 x hx).2, exp_two_pi_ofReal_mul_I⟩
    obtain ⟨v, hv1, hv2, hv3⟩ := hv
    simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, hv1, hv2, sub_self, mul_zero,
      add_zero, hv3, sub_zero, smul_eq_mul, mul_one, zero_add, ofReal_zero]
    ring
  · intro x t ht
    simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, sub_zero, smul_eq_mul, mul_one,
      zero_add]
    exact inflate_mem he hh ht.1 ht.2 (norm_exp_ofReal_mul_I _)

/-- The position of the moving point is smooth in the two angles. -/
private lemma contDiff_split (e h : ℝ) : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
    -(e : ℂ) + exp (z.1 * I) * (h * I + e) + (exp (z.2 * I) - 1) * (h * I - e) :=
  (contDiff_const.add ((contDiff_exp_ofReal_mul_I.comp contDiff_fst).mul contDiff_const)).add
    (((contDiff_exp_ofReal_mul_I.comp contDiff_snd).sub contDiff_const).mul contDiff_const)

/-- The circle about `-h i` through `h i` is split into the circle about `-e` through `h i`
followed by the circle about `e` through `h i`. -/
private lemma isHomotopicIn_split {e h : ℝ} (he : 0 < e) (heh : e ≤ h) {x₀ x₁ : ℝ}
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x)
    (hba : ∀ x, b x ≤ a x) (ha1 : ∀ x, a x ≤ 2 * Real.pi)
    (hout : ∀ x, x ∉ Ioo x₀ x₁ → b x = a x) :
    IsHomotopicIn (clearSet e (2 * e - √(e ^ 2 + h ^ 2)) (h + 2 * √(e ^ 2 + h ^ 2))) x₀ x₁
      (fun x => h * I * (2 * exp (a x * I) - 1))
      fun x => -e + exp (a x * I) * (h * I + e) + (exp (b x * I) - 1) * (h * I - e) := by
  have key := isHomotopicIn_of_segment
    (K := clearSet e (2 * e - √(e ^ 2 + h ^ 2)) (h + 2 * √(e ^ 2 + h ^ 2))) (x₀ := x₀) (x₁ := x₁)
    (contDiff_split e h) (p := fun x => (a x, a x)) (q := fun x => (a x, b x)) (ha.prodMk ha)
    (ha.prodMk hb) ?_ ?_
  · convert key using 2
    ring
  · intro x hx t ht
    simp only [sub_self, hout x hx, smul_zero, add_zero]
  · intro x t ht
    simp only [Prod.mk_sub_mk, sub_self, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
      add_zero]
    have h1 : 0 ≤ a x + t * (b x - a x) := by
      nlinarith [mul_nonneg ht.1 (hb0 x), mul_nonneg (sub_nonneg.2 ht.2) ((hb0 x).trans (hba x))]
    have h2 : a x + t * (b x - a x) ≤ a x := by
      nlinarith [mul_nonneg ht.1 (sub_nonneg.2 (hba x))]
    exact split_mem he heh h1 h2 (ha1 x)

/-- On the circle about `-e` followed by the circle about `e`, the parametrisation is free. -/
private lemma isHomotopicIn_reparam {e h : ℝ} (he : 0 ≤ e) {x₀ xm x₁ : ℝ} (h₀ : x₀ ≤ xm)
    (h₁ : xm ≤ x₁) {a b a' b' : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha' : ContDiff ℝ ∞ a') (hb' : ContDiff ℝ ∞ b') (hb0 : ∀ x ≤ xm, b x = 0 ∧ b' x = 0)
    (ha1 : ∀ x, xm ≤ x → a x = 2 * Real.pi ∧ a' x = 2 * Real.pi) (ha0 : ∀ x ≤ x₀, a x = a' x)
    (hb1 : ∀ x, x₁ ≤ x → b x = b' x) :
    IsHomotopicIn (clearSet e (2 * e - √(e ^ 2 + h ^ 2)) (e + √(e ^ 2 + h ^ 2))) x₀ x₁
      (fun x => -e + exp (a x * I) * (h * I + e) + (exp (b x * I) - 1) * (h * I - e))
      fun x => -e + exp (a' x * I) * (h * I + e) + (exp (b' x * I) - 1) * (h * I - e) := by
  refine isHomotopicIn_of_segment (contDiff_split e h) (p := fun x => (a x, b x))
    (q := fun x => (a' x, b' x)) (ha.prodMk hb) (ha'.prodMk hb') ?_ ?_
  · intro x hx t ht
    have h2 : a x = a' x ∧ b x = b' x := by
      rcases le_or_le_of_notMem_Ioo hx with hx | hx
      · exact ⟨ha0 x hx, by rw [(hb0 x (hx.trans h₀)).1, (hb0 x (hx.trans h₀)).2]⟩
      · exact ⟨by rw [(ha1 x (h₁.trans hx)).1, (ha1 x (h₁.trans hx)).2], hb1 x hx⟩
    simp only [h2.1, h2.2, sub_self, smul_zero, add_zero]
  · intro x t ht
    simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rcases le_total x xm with hx | hx
    · simp only [(hb0 x hx).1, (hb0 x hx).2, sub_self, mul_zero, add_zero, ofReal_zero, zero_mul,
        Complex.exp_zero]
      exact circle_left_mem he (norm_exp_ofReal_mul_I _)
    · simp only [(ha1 x hx).1, (ha1 x hx).2, sub_self, mul_zero, add_zero,
        exp_two_pi_ofReal_mul_I]
      have h2 := circle_right_mem (h := h) he (norm_exp_ofReal_mul_I (b x + t * (b' x - b x)))
      convert h2 using 1
      ring

/-- **Splitting a loop round two points.**  Let `-e` and `e` be two points of the real axis and
`h i`, `e ≤ h`, a point of the imaginary axis.  The loop which runs once round the circle about
`0` through `h i`, and so once round the two points, is homotopic to the loop which runs first
once round the circle about `-e` through `h i` and then once round the circle about `e` through
`h i`: by a smooth homotopy which is fixed outside the interval `(x₀, x₁)` of the parameter,
keeps the distances `h - e` and `2 e - √(e² + h²)` from the two points — both are positive for
`e < h < √3 e` — and does not leave the disc of radius `h + 2 √(e² + h²)`.  The three loops may be
run through in any smooth way: with angles `θ x`, `θ₁ x` and `θ₂ x`, where `θ` goes from `0` to
`2π` on `[x₀, x₁]`, `θ₁` on `[x₀, xm]` and `θ₂` on `[xm, x₁]`. -/
theorem isHomotopicIn_loopSplit {e h : ℝ} (he : 0 < e) (heh : e ≤ h) {x₀ xm x₁ : ℝ}
    (h₀ : x₀ < xm) (h₁ : xm < x₁) {θ θ₁ θ₂ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ0 : ∀ x ≤ x₀, θ x = 0) (hθ1 : ∀ x, x₁ ≤ x → θ x = 2 * Real.pi) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (hθ₁0 : ∀ x ≤ x₀, θ₁ x = 0) (hθ₁1 : ∀ x, xm ≤ x → θ₁ x = 2 * Real.pi)
    (hθ₂ : ContDiff ℝ ∞ θ₂) (hθ₂0 : ∀ x ≤ xm, θ₂ x = 0)
    (hθ₂1 : ∀ x, x₁ ≤ x → θ₂ x = 2 * Real.pi) :
    IsHomotopicIn
      (clearSet e (min (h - e) (2 * e - √(e ^ 2 + h ^ 2))) (h + 2 * √(e ^ 2 + h ^ 2))) x₀ x₁
      (fun x => exp (θ x * I) * (h * I))
      fun x => -e + exp (θ₁ x * I) * (h * I + e) + (exp (θ₂ x * I) - 1) * (h * I - e) := by
  have hh : 0 ≤ h := he.le.trans heh
  have hhρ : h ≤ √(e ^ 2 + h ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg e])
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  -- standard parametrisations
  set a : ℝ → ℝ := fun x => 2 * Real.pi * Real.smoothTransition ((x - x₀) / (xm - x₀))
  set b : ℝ → ℝ := fun x => 2 * Real.pi * Real.smoothTransition ((x - xm) / (x₁ - xm))
  have hac : ContDiff ℝ ∞ a := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hbc : ContDiff ℝ ∞ b := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have ha0 : ∀ x ≤ x₀, a x = 0 := fun x hx =>
    mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have ha1 : ∀ x, xm ≤ x → a x = 2 * Real.pi := fun x hx => by
    have h2 : Real.smoothTransition ((x - x₀) / (xm - x₀)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
    simp only [a, h2, mul_one]
  have hb0 : ∀ x ≤ xm, b x = 0 := fun x hx =>
    mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hb1 : ∀ x, x₁ ≤ x → b x = 2 * Real.pi := fun x hx => by
    have h2 : Real.smoothTransition ((x - xm) / (x₁ - xm)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
    simp only [b, h2, mul_one]
  have ha_nonneg : ∀ x, 0 ≤ a x := fun x => mul_nonneg hπ (Real.smoothTransition.nonneg _)
  have hb_nonneg : ∀ x, 0 ≤ b x := fun x => mul_nonneg hπ (Real.smoothTransition.nonneg _)
  have ha_le : ∀ x, a x ≤ 2 * Real.pi := fun x =>
    mul_le_of_le_one_right hπ (Real.smoothTransition.le_one _)
  have hb_le : ∀ x, b x ≤ 2 * Real.pi := fun x =>
    mul_le_of_le_one_right hπ (Real.smoothTransition.le_one _)
  have hba : ∀ x, b x ≤ a x := by
    intro x
    rcases le_total x xm with hx | hx
    · rw [hb0 x hx]
      exact ha_nonneg x
    · rw [ha1 x hx]
      exact hb_le x
  have hout : ∀ x, x ∉ Ioo x₀ x₁ → b x = a x := by
    intro x hx
    rcases le_or_le_of_notMem_Ioo hx with hx | hx
    · rw [hb0 x (hx.trans h₀.le), ha0 x hx]
    · rw [hb1 x hx, ha1 x (h₁.le.trans hx)]
  have hK1 : clearSet e (h - e) (3 * h) ⊆
      clearSet e (min (h - e) (2 * e - √(e ^ 2 + h ^ 2))) (h + 2 * √(e ^ 2 + h ^ 2)) :=
    clearSet_subset (min_le_left _ _) (by linarith)
  have hK2 : clearSet e (2 * e - √(e ^ 2 + h ^ 2)) (h + 2 * √(e ^ 2 + h ^ 2)) ⊆
      clearSet e (min (h - e) (2 * e - √(e ^ 2 + h ^ 2))) (h + 2 * √(e ^ 2 + h ^ 2)) :=
    clearSet_subset (min_le_right _ _) le_rfl
  have hK3 : clearSet e (2 * e - √(e ^ 2 + h ^ 2)) (e + √(e ^ 2 + h ^ 2)) ⊆
      clearSet e (min (h - e) (2 * e - √(e ^ 2 + h ^ 2))) (h + 2 * √(e ^ 2 + h ^ 2)) :=
    clearSet_subset (min_le_right _ _) (by linarith)
  have step1 := (isHomotopicIn_inflate (e := e) he.le hh (x₀ := x₀) (x₁ := x₁) hθ hac
    (fun x hx => ⟨hθ0 x hx, ha0 x hx⟩) fun x hx => ⟨hθ1 x hx, ha1 x (h₁.le.trans hx)⟩).mono hK1
  have step2 := (isHomotopicIn_split he heh (x₀ := x₀) (x₁ := x₁) hac hbc hb_nonneg hba ha_le
    hout).mono hK2
  have step3 := (isHomotopicIn_reparam (h := h) he.le h₀.le h₁.le hac hbc hθ₁ hθ₂
    (fun x hx => ⟨hb0 x hx, hθ₂0 x hx⟩) (fun x hx => ⟨ha1 x hx, hθ₁1 x hx⟩)
    (fun x hx => by rw [ha0 x hx, hθ₁0 x hx]) fun x hx => by rw [hb1 x hx, hθ₂1 x hx]).mono hK3
  exact (step1.trans step2).trans step3

end Skein.StripBraid
